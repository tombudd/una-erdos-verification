/-
  Erdős Problem #301 — Lean 4.32.2 Kernel-Verified Farkas Dual Prefix Certificates (V11)
  Directly kernel-verifies 15 early prefixes of M = 1,441,440 (idx 0..13 and 16,
  carrying 93.89% of the reciprocal-difference weight measure) inside Lean 4.32.2 using
  `FastFarkas.checkCGChainInt_sound` + exact reciprocal-identity verification for every
  referenced hyperedge.

  Authorship: Externally assisted reference-prototype (Founder Rule 2026-12-16).
  Zero LLMs, zero Qwen, zero Mathlib (`Init`/`Std` only), zero `sorry`, zero `ofReduceBool`,
  zero `maxRecDepth` override, standard core axioms only.
-/

/-
High-Speed Proof-Carrying Farkas / Exact-Rational Dual & Chvátal–Gomory Cut Checker
in Standalone Lean 4.32.2 (`Init`/`Std` only — zero Mathlib, zero sorry, zero ofReduceBool,
zero maxRecDepth/maxHeartbeats overrides, standard core axioms only).

Attribution: Externally assisted reference-prototype. Zero LLMs, zero Qwen, zero Mathlib.

Architecture:
  - `BTree α`: complete binary trie with structural recursion on `depth : Nat`
    giving O(log n) kernel lookup/update without `WellFounded.fix` overhead.
  - Tail-recursive `Array`/`List` ingestion (`BTree.ofArray`) and certificate folding.
  - Denominator-cleared exact-rational arithmetic: a rational multiplier vector
    `u_r = w_r / D` (`w_r : Nat`, `D : Nat`, `D > 0`) is verified purely in `Int`/`Nat`
    without kernel GCD or division overhead:
      * Column check: `acc_j = (∑_r w_r * A_{r,j}) - D * c_j ≥ 0` for all `j`
      * Farkas LP dual bound: `boundDen * (∑_r w_r * b_r) ≤ D * boundNum`
      * Chvátal–Gomory rank-1 cut: `∑_r w_r * b_r < D * (b' + 1)`
  - Core soundness theorems:
      * `checkFarkasDual_sound` / `checkFarkasDualInt_sound`
      * `checkCGCut_sound`
      * `checkCGChain_sound` / `checkCGChainInt_sound`
-/

namespace FastFarkas

/-! ### 1. Complete Binary Trie (`BTree`) with O(log n) Kernel Operations -/

inductive BTree (α : Type) where
  | empty : BTree α
  | leaf (v : α) : BTree α
  | node (l r : BTree α) : BTree α
  deriving Repr, BEq

namespace BTree

def getD (default : α) : Nat → BTree α → Nat → α
  | 0, .leaf v, _ => v
  | 0, _, _ => default
  | d + 1, .node l r, idx =>
      if idx % 2 == 0 then l.getD default d (idx / 2)
      else r.getD default d (idx / 2)
  | _ + 1, .leaf v, _ => v
  | _ + 1, .empty, _ => default

def set : Nat → BTree α → Nat → α → BTree α
  | 0, _, _, v => .leaf v
  | d + 1, .node l r, idx, v =>
      if idx % 2 == 0 then .node (l.set d (idx / 2) v) r
      else .node l (r.set d (idx / 2) v)
  | d + 1, _, idx, v =>
      if idx % 2 == 0 then .node (BTree.empty.set d (idx / 2) v) .empty
      else .node .empty (BTree.empty.set d (idx / 2) v)

def ofListAux (d : Nat) (idx : Nat) (acc : BTree α) : List α → BTree α
  | [] => acc
  | v :: vs => ofListAux d (idx + 1) (acc.set d idx v) vs

def ofArray (d : Nat) (arr : Array α) : BTree α :=
  ofListAux d 0 .empty arr.toList

def addInt : Nat → BTree Int → Nat → Int → BTree Int
  | 0, .leaf v, _, delta => .leaf (v + delta)
  | 0, _, _, delta => .leaf delta
  | d + 1, .node l r, idx, delta =>
      if idx % 2 == 0 then .node (l.addInt d (idx / 2) delta) r
      else .node l (r.addInt d (idx / 2) delta)
  | d + 1, _, idx, delta =>
      if idx % 2 == 0 then .node (BTree.empty.addInt d (idx / 2) delta) .empty
      else .node .empty (BTree.empty.addInt d (idx / 2) delta)

def allNonNeg : BTree Int → Bool
  | .empty => true
  | .leaf v => decide (0 ≤ v)
  | .node l r => l.allNonNeg && r.allNonNeg

def All (P : α → Prop) : BTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P

def WF : BTree α → Nat → Prop
  | .empty, _ => True
  | .leaf _, d => d = 0
  | .node _ _, 0 => False
  | .node l r, d + 1 => l.WF d ∧ r.WF d

def evalAt (shift stride : Nat) : BTree Int → (Nat → Int) → Int
  | .empty, _ => 0
  | .leaf v, x => v * x shift
  | .node l r, x => l.evalAt shift (2 * stride) x + r.evalAt (shift + stride) (2 * stride) x

theorem getD_all {P : α → Prop} {default : α} (hdef : P default) :
    ∀ (d : Nat) (t : BTree α) (idx : Nat), t.All P → P (t.getD default d idx)
  | 0, .empty, _, _ => hdef
  | 0, .leaf _, _, h => h
  | 0, .node _ _, _, _ => hdef
  | _ + 1, .empty, _, _ => hdef
  | _ + 1, .leaf _, _, h => h
  | d + 1, .node l r, idx, ⟨hl, hr⟩ => by
      simp only [getD]
      split
      · exact getD_all hdef d l (idx / 2) hl
      · exact getD_all hdef d r (idx / 2) hr

theorem set_all {P : α → Prop} :
    ∀ (d : Nat) (t : BTree α) (idx : Nat) (v : α),
      t.All P → P v → (t.set d idx v).All P
  | 0, _, _, _, _, hv => hv
  | d + 1, .node l r, idx, v, ⟨hl, hr⟩, hv => by
      simp only [set]
      split
      · exact ⟨set_all d l (idx / 2) v hl hv, hr⟩
      · exact ⟨hl, set_all d r (idx / 2) v hr hv⟩
  | d + 1, .empty, idx, v, _, hv => by
      simp only [set]
      split
      · exact ⟨set_all d .empty (idx / 2) v trivial hv, trivial⟩
      · exact ⟨trivial, set_all d .empty (idx / 2) v trivial hv⟩
  | d + 1, .leaf _, idx, v, _, hv => by
      simp only [set]
      split
      · exact ⟨set_all d .empty (idx / 2) v trivial hv, trivial⟩
      · exact ⟨trivial, set_all d .empty (idx / 2) v trivial hv⟩

theorem ofListAux_all {P : α → Prop} (d : Nat) :
    ∀ (idx : Nat) (acc : BTree α) (vs : List α),
      acc.All P → (∀ v ∈ vs, P v) → (ofListAux d idx acc vs).All P
  | _, acc, [], hacc, _ => hacc
  | idx, acc, v :: vs, hacc, hvs => by
      simp only [ofListAux]
      apply ofListAux_all d (idx + 1) (acc.set d idx v) vs
      · exact set_all d acc idx v hacc (hvs v (List.mem_cons_self ..))
      · intro u hu
        exact hvs u (List.mem_cons_of_mem v hu)

theorem ofArray_all {P : α → Prop} (d : Nat) (arr : Array α)
    (harr : ∀ v ∈ arr.toList, P v) : (ofArray d arr).All P :=
  ofListAux_all d 0 .empty arr.toList trivial harr

theorem addInt_wf :
    ∀ (d : Nat) (t : BTree Int) (idx : Nat) (delta : Int),
      t.WF d → (t.addInt d idx delta).WF d
  | 0, .empty, _, _, _ => rfl
  | 0, .leaf _, _, _, _ => rfl
  | 0, .node _ _, _, _, h => False.elim h
  | d + 1, .empty, idx, delta, _ => by
      simp only [addInt]
      split
      · exact ⟨addInt_wf d .empty (idx / 2) delta trivial, trivial⟩
      · exact ⟨trivial, addInt_wf d .empty (idx / 2) delta trivial⟩
  | d + 1, .leaf _, _, _, h => by simp [WF] at h
  | d + 1, .node l r, idx, delta, ⟨hl, hr⟩ => by
      simp only [addInt]
      split
      · exact ⟨addInt_wf d l (idx / 2) delta hl, hr⟩
      · exact ⟨hl, addInt_wf d r (idx / 2) delta hr⟩

theorem evalAt_addInt :
    ∀ (d : Nat) (t : BTree Int) (idx : Nat) (delta : Int)
      (shift stride : Nat) (x : Nat → Int),
      t.WF d → idx < 2 ^ d →
      (t.addInt d idx delta).evalAt shift stride x =
        t.evalAt shift stride x + delta * x (shift + stride * idx)
  | 0, .empty, idx, delta, shift, stride, x, _, hidx => by
      have h0 : idx = 0 := by omega
      subst h0
      simp [addInt, evalAt]
  | 0, .leaf v, idx, delta, shift, stride, x, _, hidx => by
      have h0 : idx = 0 := by omega
      subst h0
      simp [addInt, evalAt, Int.add_mul]
  | 0, .node _ _, _, _, _, _, _, hwf, _ => False.elim hwf
  | _ + 1, .leaf _, _, _, _, _, _, hwf, _ => by simp [WF] at hwf
  | d + 1, .empty, idx, delta, shift, stride, x, _, hidx => by
      have hhalf : idx / 2 < 2 ^ d := by
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by
          rw [Nat.pow_succ, Nat.mul_comm]
        omega
      simp only [addInt]
      split
      · rename_i heven
        have hmod : idx % 2 = 0 := by simpa using heven
        have hidx_eq : shift + 2 * stride * (idx / 2) = shift + stride * idx := by
          have : 2 * (idx / 2) = idx := by omega
          calc
            shift + 2 * stride * (idx / 2) = shift + stride * (2 * (idx / 2)) := by
              rw [Nat.mul_comm 2 stride, Nat.mul_assoc]
            _ = shift + stride * idx := by rw [this]
        simp only [evalAt]
        rw [evalAt_addInt d .empty (idx / 2) delta shift (2 * stride) x trivial hhalf]
        rw [hidx_eq]
        simp [evalAt]
      · rename_i hodd
        have hmod : idx % 2 = 1 := by
          simp only [beq_iff_eq] at hodd
          omega
        have hidx_eq : shift + stride + 2 * stride * (idx / 2) = shift + stride * idx := by
          have : 2 * (idx / 2) + 1 = idx := by omega
          calc
            shift + stride + 2 * stride * (idx / 2)
                = shift + (stride * (2 * (idx / 2)) + stride * 1) := by
                  rw [Nat.mul_comm 2 stride, Nat.mul_assoc, Nat.mul_one]
                  omega
            _ = shift + stride * (2 * (idx / 2) + 1) := by
                  rw [← Nat.mul_add]
            _ = shift + stride * idx := by rw [this]
        simp only [evalAt]
        rw [evalAt_addInt d .empty (idx / 2) delta (shift + stride) (2 * stride) x trivial hhalf]
        rw [hidx_eq]
        simp [evalAt]
  | d + 1, .node l r, idx, delta, shift, stride, x, ⟨hl, hr⟩, hidx => by
      have hhalf : idx / 2 < 2 ^ d := by
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by
          rw [Nat.pow_succ, Nat.mul_comm]
        omega
      simp only [addInt]
      split
      · rename_i heven
        have hmod : idx % 2 = 0 := by simpa using heven
        have hidx_eq : shift + 2 * stride * (idx / 2) = shift + stride * idx := by
          have : 2 * (idx / 2) = idx := by omega
          calc
            shift + 2 * stride * (idx / 2) = shift + stride * (2 * (idx / 2)) := by
              rw [Nat.mul_comm 2 stride, Nat.mul_assoc]
            _ = shift + stride * idx := by rw [this]
        simp only [evalAt]
        rw [evalAt_addInt d l (idx / 2) delta shift (2 * stride) x hl hhalf]
        rw [hidx_eq]
        omega
      · rename_i hodd
        have hmod : idx % 2 = 1 := by
          simp only [beq_iff_eq] at hodd
          omega
        have hidx_eq : shift + stride + 2 * stride * (idx / 2) = shift + stride * idx := by
          have : 2 * (idx / 2) + 1 = idx := by omega
          calc
            shift + stride + 2 * stride * (idx / 2)
                = shift + (stride * (2 * (idx / 2)) + stride * 1) := by
                  rw [Nat.mul_comm 2 stride, Nat.mul_assoc, Nat.mul_one]
                  omega
            _ = shift + stride * (2 * (idx / 2) + 1) := by
                  rw [← Nat.mul_add]
            _ = shift + stride * idx := by rw [this]
        simp only [evalAt]
        rw [evalAt_addInt d r (idx / 2) delta (shift + stride) (2 * stride) x hr hhalf]
        rw [hidx_eq]
        omega

theorem evalAt_nonneg (x : Nat → Int) (hx : ∀ j, 0 ≤ x j) :
    ∀ (t : BTree Int) (shift stride : Nat),
      t.allNonNeg = true → 0 ≤ t.evalAt shift stride x
  | .empty, _, _, _ => by simp [evalAt]
  | .leaf v, shift, _, h => by
      simp only [allNonNeg, decide_eq_true_eq] at h
      simp only [evalAt]
      exact Int.mul_nonneg h (hx shift)
  | .node l r, shift, stride, h => by
      simp only [allNonNeg, Bool.and_eq_true] at h
      simp only [evalAt]
      have hl := evalAt_nonneg x hx l shift (2 * stride) h.1
      have hr := evalAt_nonneg x hx r (shift + stride) (2 * stride) h.2
      omega

def mergeAdd : BTree Int → BTree Int → BTree Int
  | .empty, t => t
  | t, .empty => t
  | .leaf a, .leaf b => .leaf (a + b)
  | .node l1 r1, .node l2 r2 => .node (mergeAdd l1 l2) (mergeAdd r1 r2)
  | t, _ => t

theorem mergeAdd_wf :
    ∀ (d : Nat) (t1 t2 : BTree Int),
      t1.WF d → t2.WF d → (t1.mergeAdd t2).WF d
  | _, .empty, _, _, h2 => h2
  | _, .leaf _, .empty, h1, _ => h1
  | _, .node _ _, .empty, h1, _ => h1
  | _, .leaf _, .leaf _, h1, _ => h1
  | 0, .node _ _, .node _ _, h1, _ => False.elim h1
  | d + 1, .node l1 r1, .node l2 r2, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ =>
      ⟨mergeAdd_wf d l1 l2 hl1 hl2, mergeAdd_wf d r1 r2 hr1 hr2⟩
  | 0, .leaf _, .node _ _, _, h2 => False.elim h2
  | _ + 1, .leaf _, .node _ _, h1, _ => by simp [WF] at h1
  | 0, .node _ _, .leaf _, h1, _ => False.elim h1
  | _ + 1, .node _ _, .leaf _, _, h2 => by simp [WF] at h2

theorem evalAt_mergeAdd :
    ∀ (d : Nat) (t1 t2 : BTree Int) (shift stride : Nat) (x : Nat → Int),
      t1.WF d → t2.WF d →
      (t1.mergeAdd t2).evalAt shift stride x =
        t1.evalAt shift stride x + t2.evalAt shift stride x
  | _, .empty, _, _, _, _, _, _ => by simp [mergeAdd, evalAt]
  | _, .leaf _, .empty, _, _, _, _, _ => by simp [mergeAdd, evalAt]
  | _, .node _ _, .empty, _, _, _, _, _ => by simp [mergeAdd, evalAt]
  | _, .leaf a, .leaf b, shift, _, x, _, _ => by
      simp [mergeAdd, evalAt, Int.add_mul]
  | 0, .node _ _, .node _ _, _, _, _, h1, _ => False.elim h1
  | d + 1, .node l1 r1, .node l2 r2, shift, stride, x, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ => by
      simp only [mergeAdd, evalAt]
      rw [evalAt_mergeAdd d l1 l2 shift (2 * stride) x hl1 hl2]
      rw [evalAt_mergeAdd d r1 r2 (shift + stride) (2 * stride) x hr1 hr2]
      omega
  | 0, .leaf _, .node _ _, _, _, _, _, h2 => False.elim h2
  | _ + 1, .leaf _, .node _ _, _, _, _, h1, _ => by simp [WF] at h1
  | 0, .node _ _, .leaf _, _, _, _, h1, _ => False.elim h1
  | _ + 1, .node _ _, .leaf _, _, _, _, _, h2 => by simp [WF] at h2

/-- Binary-counter (Merkle-stack) balanced push: keeps merge-tree depth O(log K). -/
def pushTree (t : BTree Int) : List (Option (BTree Int)) → List (Option (BTree Int))
  | [] => [some t]
  | none :: rest => some t :: rest
  | some t' :: rest => none :: pushTree (t'.mergeAdd t) rest

def flushStack (acc : BTree Int) : List (Option (BTree Int)) → BTree Int
  | [] => acc
  | none :: rest => flushStack acc rest
  | some t :: rest => flushStack (t.mergeAdd acc) rest

def StackWF (d : Nat) : List (Option (BTree Int)) → Prop
  | [] => True
  | none :: rest => StackWF d rest
  | some t :: rest => t.WF d ∧ StackWF d rest

def stackEval (x : Nat → Int) : List (Option (BTree Int)) → Int
  | [] => 0
  | none :: rest => stackEval x rest
  | some t :: rest => t.evalAt 0 1 x + stackEval x rest

theorem pushTree_wf (d : Nat) :
    ∀ (t : BTree Int) (s : List (Option (BTree Int))),
      t.WF d → StackWF d s → StackWF d (pushTree t s)
  | _, [], ht, _ => ⟨ht, trivial⟩
  | _, none :: _, ht, hs => ⟨ht, hs⟩
  | t, some t' :: rest, ht, ⟨ht', hrest⟩ =>
      pushTree_wf d (t'.mergeAdd t) rest (mergeAdd_wf d t' t ht' ht) hrest

theorem pushTree_eval (d : Nat) (x : Nat → Int) :
    ∀ (t : BTree Int) (s : List (Option (BTree Int))),
      t.WF d → StackWF d s →
      stackEval x (pushTree t s) = t.evalAt 0 1 x + stackEval x s
  | _, [], _, _ => by simp [pushTree, stackEval]
  | _, none :: rest, _, _ => by simp [pushTree, stackEval]
  | t, some t' :: rest, ht, ⟨ht', hrest⟩ => by
      simp only [pushTree, stackEval]
      rw [pushTree_eval d x (t'.mergeAdd t) rest (mergeAdd_wf d t' t ht' ht) hrest]
      rw [evalAt_mergeAdd d t' t 0 1 x ht' ht]
      omega

theorem flushStack_wf (d : Nat) :
    ∀ (acc : BTree Int) (s : List (Option (BTree Int))),
      acc.WF d → StackWF d s → (flushStack acc s).WF d
  | _, [], hacc, _ => hacc
  | acc, none :: rest, hacc, hs => flushStack_wf d acc rest hacc hs
  | acc, some t :: rest, hacc, ⟨ht, hrest⟩ =>
      flushStack_wf d (t.mergeAdd acc) rest (mergeAdd_wf d t acc ht hacc) hrest

theorem flushStack_eval (d : Nat) (x : Nat → Int) :
    ∀ (acc : BTree Int) (s : List (Option (BTree Int))),
      acc.WF d → StackWF d s →
      (flushStack acc s).evalAt 0 1 x = acc.evalAt 0 1 x + stackEval x s
  | _, [], _, _ => by simp [flushStack, stackEval]
  | acc, none :: rest, hacc, hs => by
      simp only [flushStack, stackEval]
      exact flushStack_eval d x acc rest hacc hs
  | acc, some t :: rest, hacc, ⟨ht, hrest⟩ => by
      simp only [flushStack, stackEval]
      rw [flushStack_eval d x (t.mergeAdd acc) rest (mergeAdd_wf d t acc ht hacc) hrest]
      rw [evalAt_mergeAdd d t acc 0 1 x ht hacc]
      omega

end BTree

/-! ### 2. Linear Constraints, Dual Certificates, and CG Cut Steps -/

structure Constraint where
  terms : List (Nat × Int)
  rhs   : Int
  deriving Repr, BEq

def defaultConstraint : Constraint :=
  { terms := [], rhs := 0 }

structure DualCert where
  denom   : Nat
  weights : List (Nat × Nat)   -- list of (constraint_id, nonnegative_numerator)
  deriving Repr, BEq

structure CGStep where
  cid  : Nat
  cut  : Constraint
  cert : DualCert
  deriving Repr, BEq

def evalTermsAux (x : Nat → Int) (acc : Int) : List (Nat × Int) → Int
  | [] => acc
  | (col, coeff) :: rest => evalTermsAux x (acc + coeff * x col) rest

def evalTerms (terms : List (Nat × Int)) (x : Nat → Int) : Int :=
  evalTermsAux x 0 terms

theorem evalTermsAux_eq (x : Nat → Int) :
    ∀ (acc : Int) (terms : List (Nat × Int)),
      evalTermsAux x acc terms = acc + evalTermsAux x 0 terms
  | acc, [] => by simp [evalTermsAux]
  | acc, (col, coeff) :: rest => by
      simp only [evalTermsAux]
      rw [evalTermsAux_eq x (acc + coeff * x col) rest]
      rw [evalTermsAux_eq x (0 + coeff * x col) rest]
      omega

theorem evalTerms_cons (col : Nat) (coeff : Int) (rest : List (Nat × Int)) (x : Nat → Int) :
    evalTerms ((col, coeff) :: rest) x = coeff * x col + evalTerms rest x := by
  simp only [evalTerms, evalTermsAux]
  rw [evalTermsAux_eq x (0 + coeff * x col) rest]
  omega

def Constraint.Valid (c : Constraint) (x : Nat → Int) : Prop :=
  evalTerms c.terms x ≤ c.rhs

theorem defaultConstraint_valid (x : Nat → Int) : defaultConstraint.Valid x := by
  simp [Constraint.Valid, defaultConstraint, evalTerms, evalTermsAux]

/-! ### 3. Tail-Recursive Column & RHS Accumulators -/

def addScaledTerms (dVar limitVar : Nat) (scale : Int) :
    BTree Int → List (Nat × Int) → Option (BTree Int)
  | acc, [] => some acc
  | acc, (col, coeff) :: rest =>
      if col < limitVar then
        addScaledTerms dVar limitVar scale (acc.addInt dVar col (scale * coeff)) rest
      else
        none

theorem addScaledTerms_sound (dVar : Nat) (scale : Int) (x : Nat → Int) :
    ∀ (acc : BTree Int) (terms : List (Nat × Int)) (res : BTree Int),
      acc.WF dVar →
      addScaledTerms dVar (2 ^ dVar) scale acc terms = some res →
      res.WF dVar ∧ res.evalAt 0 1 x = acc.evalAt 0 1 x + scale * evalTerms terms x
  | acc, [], res, hwf, h => by
      simp only [addScaledTerms, Option.some.injEq] at h
      subst h
      simp [evalTerms, evalTermsAux, hwf]
  | acc, (col, coeff) :: rest, res, hwf, h => by
      simp only [addScaledTerms] at h
      split at h
      · rename_i hcol
        have hwf' : (acc.addInt dVar col (scale * coeff)).WF dVar :=
          BTree.addInt_wf dVar acc col (scale * coeff) hwf
        have ⟨hwf_res, heval_res⟩ :=
          addScaledTerms_sound dVar scale x (acc.addInt dVar col (scale * coeff)) rest res hwf' h
        refine ⟨hwf_res, ?_⟩
        rw [heval_res]
        rw [BTree.evalAt_addInt dVar acc col (scale * coeff) 0 1 x hwf hcol]
        rw [evalTerms_cons]
        simp only [Nat.zero_add, Nat.one_mul]
        rw [Int.mul_add, Int.mul_assoc]
        omega
      · cases h

def accumTermsStack (dVar limitVar : Nat) (scale : Int) :
    List (Option (BTree Int)) → List (Nat × Int) → Option (List (Option (BTree Int)))
  | st, [] => some st
  | st, (col, coeff) :: rest =>
      if col < limitVar then
        let single := BTree.empty.addInt dVar col (scale * coeff)
        accumTermsStack dVar limitVar scale (BTree.pushTree single st) rest
      else
        none

theorem accumTermsStack_sound (dVar : Nat) (scale : Int) (x : Nat → Int) :
    ∀ (st : List (Option (BTree Int))) (terms : List (Nat × Int)) (res : List (Option (BTree Int))),
      BTree.StackWF dVar st →
      accumTermsStack dVar (2 ^ dVar) scale st terms = some res →
      BTree.StackWF dVar res ∧ BTree.stackEval x res = BTree.stackEval x st + scale * evalTerms terms x
  | st, [], res, hwf, h => by
      simp only [accumTermsStack, Option.some.injEq] at h
      subst h
      simp [evalTerms, evalTermsAux, hwf]
  | st, (col, coeff) :: rest, res, hwf, h => by
      simp only [accumTermsStack] at h
      split at h
      · rename_i hcol
        have hsingle_wf : (BTree.empty.addInt dVar col (scale * coeff)).WF dVar :=
          BTree.addInt_wf dVar .empty col (scale * coeff) trivial
        have hst' : BTree.StackWF dVar (BTree.pushTree (BTree.empty.addInt dVar col (scale * coeff)) st) :=
          BTree.pushTree_wf dVar _ st hsingle_wf hwf
        have ⟨hwf_res, heval_res⟩ :=
          accumTermsStack_sound dVar scale x _ rest res hst' h
        refine ⟨hwf_res, ?_⟩
        rw [heval_res]
        rw [BTree.pushTree_eval dVar x _ st hsingle_wf hwf]
        rw [BTree.evalAt_addInt dVar .empty col (scale * coeff) 0 1 x trivial hcol]
        rw [evalTerms_cons]
        simp only [BTree.evalAt, Nat.zero_add, Nat.one_mul]
        rw [Int.mul_add, Int.mul_assoc]
        omega
      · cases h

def accumWeights (dStore dVar limitVar : Nat) (store : BTree Constraint) :
    List (Option (BTree Int)) → Int → List (Nat × Nat) → Option (BTree Int × Int)
  | st, rhsSum, [] => some (BTree.flushStack .empty st, rhsSum)
  | st, rhsSum, (cid, w) :: rest =>
      let c := store.getD defaultConstraint dStore cid
      match addScaledTerms dVar limitVar (w : Int) .empty c.terms with
      | some rowTree =>
          accumWeights dStore dVar limitVar store (BTree.pushTree rowTree st)
            (rhsSum + (w : Int) * c.rhs) rest
      | none => none

theorem accumWeights_sound (dStore dVar : Nat) (store : BTree Constraint) (x : Nat → Int)
    (hstore : store.All (fun c => c.Valid x)) :
    ∀ (st : List (Option (BTree Int))) (rhsSum : Int) (weights : List (Nat × Nat))
      (resAcc : BTree Int) (resRhs : Int),
      BTree.StackWF dVar st →
      BTree.stackEval x st ≤ rhsSum →
      accumWeights dStore dVar (2 ^ dVar) store st rhsSum weights = some (resAcc, resRhs) →
      resAcc.WF dVar ∧ resAcc.evalAt 0 1 x ≤ resRhs
  | st, rhsSum, [], resAcc, resRhs, hwf, hle, h => by
      simp only [accumWeights, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨BTree.flushStack_wf dVar .empty st trivial hwf, ?_⟩
      rw [BTree.flushStack_eval dVar x .empty st trivial hwf]
      simp only [BTree.evalAt]
      omega
  | st, rhsSum, (cid, w) :: rest, resAcc, resRhs, hwf, hle, h => by
      simp only [accumWeights] at h
      cases hstep : addScaledTerms dVar (2 ^ dVar) (w : Int) .empty
          (store.getD defaultConstraint dStore cid).terms with
      | none =>
          rw [hstep] at h
          cases h
      | some rowTree =>
          rw [hstep] at h
          have ⟨hrow_wf, hrow_eval⟩ := addScaledTerms_sound dVar (w : Int) x .empty
            (store.getD defaultConstraint dStore cid).terms rowTree trivial hstep
          have hc_valid : (store.getD defaultConstraint dStore cid).Valid x :=
            BTree.getD_all (P := fun c => c.Valid x) (defaultConstraint_valid x) dStore store cid hstore
          have hw_nonneg : (0 : Int) ≤ (w : Int) := Int.natCast_nonneg w
          have hmul : (w : Int) * evalTerms (store.getD defaultConstraint dStore cid).terms x ≤
              (w : Int) * (store.getD defaultConstraint dStore cid).rhs :=
            Int.mul_le_mul_of_nonneg_left hc_valid hw_nonneg
          have hst_wf' : BTree.StackWF dVar (BTree.pushTree rowTree st) :=
            BTree.pushTree_wf dVar rowTree st hrow_wf hwf
          have hle' : BTree.stackEval x (BTree.pushTree rowTree st) ≤
              rhsSum + (w : Int) * (store.getD defaultConstraint dStore cid).rhs := by
            rw [BTree.pushTree_eval dVar x rowTree st hrow_wf hwf]
            rw [hrow_eval]
            simp only [BTree.evalAt]
            omega
          exact accumWeights_sound dStore dVar store x hstore (BTree.pushTree rowTree st)
            (rhsSum + (w : Int) * (store.getD defaultConstraint dStore cid).rhs)
            rest resAcc resRhs hst_wf' hle' h

/-! ### 4. Core Certificate Checkers & Soundness Theorems -/

/--
Check a Farkas / LP-dual certificate proving `boundDen * (obj · x) ≤ boundNum`
(i.e. `obj · x ≤ boundNum / boundDen`) for all `x ≥ 0` satisfying `store`.
-/
def checkFarkasDual (dStore dVar : Nat) (store : BTree Constraint)
    (obj : List (Nat × Int)) (cert : DualCert) (boundNum : Int) (boundDen : Nat) : Bool :=
  if cert.denom == 0 || boundDen == 0 then
    false
  else
    let limitVar := 2 ^ dVar
    match accumWeights dStore dVar limitVar store [] 0 cert.weights with
    | none => false
    | some (acc, rhsSum) =>
        match accumTermsStack dVar limitVar (-(cert.denom : Int)) [] obj with
        | none => false
        | some objStack =>
            let finalAcc := acc.mergeAdd (BTree.flushStack .empty objStack)
            finalAcc.allNonNeg && decide ((boundDen : Int) * rhsSum ≤ (cert.denom : Int) * boundNum)

theorem checkFarkasDual_sound (dStore dVar : Nat) (store : BTree Constraint)
    (obj : List (Nat × Int)) (cert : DualCert) (boundNum : Int) (boundDen : Nat)
    (x : Nat → Int)
    (hx : ∀ j, 0 ≤ x j)
    (hstore : store.All (fun c => c.Valid x))
    (hchk : checkFarkasDual dStore dVar store obj cert boundNum boundDen = true) :
    (boundDen : Int) * evalTerms obj x ≤ boundNum := by
  unfold checkFarkasDual at hchk
  split at hchk
  · cases hchk
  · rename_i hnz
    have hdenom_pos : (0 : Int) < (cert.denom : Int) := by
      have : cert.denom ≠ 0 := by
        intro h0
        simp [h0] at hnz
      omega
    have hden_pos : (0 : Int) < (boundDen : Int) := by
      have : boundDen ≠ 0 := by
        intro h0
        simp [h0] at hnz
      omega
    cases hacc : accumWeights dStore dVar (2 ^ dVar) store [] 0 cert.weights with
    | none =>
        simp [hacc] at hchk
    | some pair =>
        rcases pair with ⟨acc, rhsSum⟩
        simp only [hacc] at hchk
        cases hsub : accumTermsStack dVar (2 ^ dVar) (-(cert.denom : Int)) [] obj with
        | none =>
            simp [hsub] at hchk
        | some objStack =>
            simp only [hsub, Bool.and_eq_true, decide_eq_true_eq] at hchk
            rcases hchk with ⟨hnn, hrhs⟩
            have ⟨hwf_acc, hle_acc⟩ :=
              accumWeights_sound dStore dVar store x hstore [] 0 cert.weights acc rhsSum
                trivial (by simp [BTree.stackEval]) hacc
            have ⟨hwf_st, heval_st⟩ :=
              accumTermsStack_sound dVar (-(cert.denom : Int)) x [] obj objStack trivial hsub
            have hwf_obj : (BTree.flushStack .empty objStack).WF dVar :=
              BTree.flushStack_wf dVar .empty objStack trivial hwf_st
            have heval_obj : (BTree.flushStack .empty objStack).evalAt 0 1 x =
                (-(cert.denom : Int)) * evalTerms obj x := by
              rw [BTree.flushStack_eval dVar x .empty objStack trivial hwf_st]
              rw [heval_st]
              simp [BTree.evalAt, BTree.stackEval]
            have hfinal_nn : 0 ≤ (acc.mergeAdd (BTree.flushStack .empty objStack)).evalAt 0 1 x :=
              BTree.evalAt_nonneg x hx _ 0 1 hnn
            rw [BTree.evalAt_mergeAdd dVar acc (BTree.flushStack .empty objStack) 0 1 x hwf_acc hwf_obj] at hfinal_nn
            rw [heval_obj] at hfinal_nn
            have hobj_le : (cert.denom : Int) * evalTerms obj x ≤ rhsSum := by
              have hneg : (-(cert.denom : Int)) * evalTerms obj x =
                  -((cert.denom : Int) * evalTerms obj x) := Int.neg_mul ..
              omega
            have hscaled : (cert.denom : Int) * ((boundDen : Int) * evalTerms obj x) ≤
                (cert.denom : Int) * boundNum := by
              have h1 : (boundDen : Int) * ((cert.denom : Int) * evalTerms obj x) ≤
                  (boundDen : Int) * rhsSum :=
                Int.mul_le_mul_of_nonneg_left hobj_le (by omega)
              have hcomm : (cert.denom : Int) * ((boundDen : Int) * evalTerms obj x) =
                  (boundDen : Int) * ((cert.denom : Int) * evalTerms obj x) := by
                rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (cert.denom : Int) (boundDen : Int)]
              omega
            exact Int.le_of_mul_le_mul_left hscaled hdenom_pos

/--
Integer-rounded Farkas / LP-dual checker proving `obj · x ≤ bound` for integer `x ≥ 0`
whenever `rhsSum < denom * (bound + 1)` (i.e. `floor(rhsSum / denom) ≤ bound`).
-/
def checkFarkasDualInt (dStore dVar : Nat) (store : BTree Constraint)
    (obj : List (Nat × Int)) (cert : DualCert) (bound : Int) : Bool :=
  if cert.denom == 0 then
    false
  else
    let limitVar := 2 ^ dVar
    match accumWeights dStore dVar limitVar store [] 0 cert.weights with
    | none => false
    | some (acc, rhsSum) =>
        match accumTermsStack dVar limitVar (-(cert.denom : Int)) [] obj with
        | none => false
        | some objStack =>
            let finalAcc := acc.mergeAdd (BTree.flushStack .empty objStack)
            finalAcc.allNonNeg && decide (rhsSum < (cert.denom : Int) * (bound + 1))

theorem checkFarkasDualInt_sound (dStore dVar : Nat) (store : BTree Constraint)
    (obj : List (Nat × Int)) (cert : DualCert) (bound : Int)
    (x : Nat → Int)
    (hx : ∀ j, 0 ≤ x j)
    (hstore : store.All (fun c => c.Valid x))
    (hchk : checkFarkasDualInt dStore dVar store obj cert bound = true) :
    evalTerms obj x ≤ bound := by
  unfold checkFarkasDualInt at hchk
  split at hchk
  · cases hchk
  · rename_i hnz
    have hdenom_pos : (0 : Int) < (cert.denom : Int) := by
      have : cert.denom ≠ 0 := by
        intro h0
        simp [h0] at hnz
      omega
    cases hacc : accumWeights dStore dVar (2 ^ dVar) store [] 0 cert.weights with
    | none =>
        simp [hacc] at hchk
    | some pair =>
        rcases pair with ⟨acc, rhsSum⟩
        simp only [hacc] at hchk
        cases hsub : accumTermsStack dVar (2 ^ dVar) (-(cert.denom : Int)) [] obj with
        | none =>
            simp [hsub] at hchk
        | some objStack =>
            simp only [hsub, Bool.and_eq_true, decide_eq_true_eq] at hchk
            rcases hchk with ⟨hnn, hrhs⟩
            have ⟨hwf_acc, hle_acc⟩ :=
              accumWeights_sound dStore dVar store x hstore [] 0 cert.weights acc rhsSum
                trivial (by simp [BTree.stackEval]) hacc
            have ⟨hwf_st, heval_st⟩ :=
              accumTermsStack_sound dVar (-(cert.denom : Int)) x [] obj objStack trivial hsub
            have hwf_obj : (BTree.flushStack .empty objStack).WF dVar :=
              BTree.flushStack_wf dVar .empty objStack trivial hwf_st
            have heval_obj : (BTree.flushStack .empty objStack).evalAt 0 1 x =
                (-(cert.denom : Int)) * evalTerms obj x := by
              rw [BTree.flushStack_eval dVar x .empty objStack trivial hwf_st]
              rw [heval_st]
              simp [BTree.evalAt, BTree.stackEval]
            have hfinal_nn : 0 ≤ (acc.mergeAdd (BTree.flushStack .empty objStack)).evalAt 0 1 x :=
              BTree.evalAt_nonneg x hx _ 0 1 hnn
            rw [BTree.evalAt_mergeAdd dVar acc (BTree.flushStack .empty objStack) 0 1 x hwf_acc hwf_obj] at hfinal_nn
            rw [heval_obj] at hfinal_nn
            have hlt : (cert.denom : Int) * evalTerms obj x < (cert.denom : Int) * (bound + 1) := by
              have hneg : (-(cert.denom : Int)) * evalTerms obj x =
                  -((cert.denom : Int) * evalTerms obj x) := Int.neg_mul ..
              omega
            have hlt' : evalTerms obj x < bound + 1 :=
              Int.lt_of_mul_lt_mul_left hlt (by omega)
            omega

/--
Check a single Chvátal–Gomory rank-1 cut `cut` derived from `store` using non-negative
rational multipliers `w_r / cert.denom` (`cert.denom > 0`):
  1. `cert.denom * cut.coeffs_j ≤ ∑_r w_r * A_{r,j}` for every variable `j`
  2. `∑_r w_r * b_r < cert.denom * (cut.rhs + 1)`
Because `x` is integer-valued and non-negative, this implies `cut.Valid x`.
-/
def checkCGCut (dStore dVar : Nat) (store : BTree Constraint)
    (cut : Constraint) (cert : DualCert) : Bool :=
  checkFarkasDualInt dStore dVar store cut.terms cert cut.rhs

theorem checkCGCut_sound (dStore dVar : Nat) (store : BTree Constraint)
    (cut : Constraint) (cert : DualCert)
    (x : Nat → Int)
    (hx : ∀ j, 0 ≤ x j)
    (hstore : store.All (fun c => c.Valid x))
    (hchk : checkCGCut dStore dVar store cut cert = true) :
    cut.Valid x :=
  checkFarkasDualInt_sound dStore dVar store cut.terms cert cut.rhs x hx hstore hchk

/--
Tail-recursively verify a sequence (DAG in topological order) of Chvátal–Gomory cuts,
inserting each verified cut into the balanced-tree constraint store at `step.cid`.
-/
def runCGChain (dStore dVar : Nat) (store : BTree Constraint) :
    List CGStep → Option (BTree Constraint)
  | [] => some store
  | step :: rest =>
      if checkCGCut dStore dVar store step.cut step.cert then
        runCGChain dStore dVar (store.set dStore step.cid step.cut) rest
      else
        none

theorem runCGChain_sound (dStore dVar : Nat) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j) :
    ∀ (store : BTree Constraint) (chain : List CGStep) (finalStore : BTree Constraint),
      store.All (fun c => c.Valid x) →
      runCGChain dStore dVar store chain = some finalStore →
      finalStore.All (fun c => c.Valid x)
  | store, [], finalStore, hstore, h => by
      simp only [runCGChain, Option.some.injEq] at h
      subst h
      exact hstore
  | store, step :: rest, finalStore, hstore, h => by
      simp only [runCGChain] at h
      split at h
      · rename_i hcut
        have hvalid : step.cut.Valid x :=
          checkCGCut_sound dStore dVar store step.cut step.cert x hx hstore hcut
        have hstore' : (store.set dStore step.cid step.cut).All (fun c => c.Valid x) :=
          BTree.set_all dStore store step.cid step.cut hstore hvalid
        exact runCGChain_sound dStore dVar x hx (store.set dStore step.cid step.cut) rest finalStore hstore' h
      · cases h

/--
End-to-end proof-carrying checker: ingest `base : Array Constraint` into a `BTree`,
verify a Chvátal–Gomory cut chain `chain`, and verify a final rational Farkas dual
proving `boundDen * (obj · x) ≤ boundNum`.
-/
def checkCGChain (dStore dVar : Nat) (base : Array Constraint)
    (chain : List CGStep) (obj : List (Nat × Int))
    (finalCert : DualCert) (boundNum : Int) (boundDen : Nat) : Bool :=
  let store0 := BTree.ofArray dStore base
  match runCGChain dStore dVar store0 chain with
  | none => false
  | some finalStore =>
      checkFarkasDual dStore dVar finalStore obj finalCert boundNum boundDen

theorem checkCGChain_sound (dStore dVar : Nat) (base : Array Constraint)
    (chain : List CGStep) (obj : List (Nat × Int))
    (finalCert : DualCert) (boundNum : Int) (boundDen : Nat)
    (x : Nat → Int)
    (hx : ∀ j, 0 ≤ x j)
    (hbase : ∀ c ∈ base.toList, c.Valid x)
    (hchk : checkCGChain dStore dVar base chain obj finalCert boundNum boundDen = true) :
    (boundDen : Int) * evalTerms obj x ≤ boundNum := by
  unfold checkCGChain at hchk
  cases hchain : runCGChain dStore dVar (BTree.ofArray dStore base) chain with
  | none =>
      simp [hchain] at hchk
  | some finalStore =>
      simp only [hchain] at hchk
      have hstore0 : (BTree.ofArray dStore base).All (fun c => c.Valid x) :=
        BTree.ofArray_all dStore base hbase
      have hfinal : finalStore.All (fun c => c.Valid x) :=
        runCGChain_sound dStore dVar x hx (BTree.ofArray dStore base) chain finalStore hstore0 hchain
      exact checkFarkasDual_sound dStore dVar finalStore obj finalCert boundNum boundDen x hx hfinal hchk

/--
End-to-end integer-objective checker: ingest `base : Array Constraint` into a `BTree`,
verify a Chvátal–Gomory cut chain `chain`, and verify a final integer-rounded Farkas dual
proving `obj · x ≤ bound`.
-/
def checkCGChainInt (dStore dVar : Nat) (base : Array Constraint)
    (chain : List CGStep) (obj : List (Nat × Int))
    (finalCert : DualCert) (bound : Int) : Bool :=
  let store0 := BTree.ofArray dStore base
  match runCGChain dStore dVar store0 chain with
  | none => false
  | some finalStore =>
      checkFarkasDualInt dStore dVar finalStore obj finalCert bound

theorem checkCGChainInt_sound (dStore dVar : Nat) (base : Array Constraint)
    (chain : List CGStep) (obj : List (Nat × Int))
    (finalCert : DualCert) (bound : Int)
    (x : Nat → Int)
    (hx : ∀ j, 0 ≤ x j)
    (hbase : ∀ c ∈ base.toList, c.Valid x)
    (hchk : checkCGChainInt dStore dVar base chain obj finalCert bound = true) :
    evalTerms obj x ≤ bound := by
  unfold checkCGChainInt at hchk
  cases hchain : runCGChain dStore dVar (BTree.ofArray dStore base) chain with
  | none =>
      simp [hchain] at hchk
  | some finalStore =>
      simp only [hchain] at hchk
      have hstore0 : (BTree.ofArray dStore base).All (fun c => c.Valid x) :=
        BTree.ofArray_all dStore base hbase
      have hfinal : finalStore.All (fun c => c.Valid x) :=
        runCGChain_sound dStore dVar x hx (BTree.ofArray dStore base) chain finalStore hstore0 hchain
      exact checkFarkasDualInt_sound dStore dVar finalStore obj finalCert bound x hx hfinal hchk

/--
Balanced-tree-backed CG chain checker (O(log m) AST depth and O(log m) kernel lookup,
eliminating flat-list recursion depth limits for large constraint systems).
-/
def checkCGChainTree (dStore dVar : Nat) (baseStore : BTree Constraint)
    (chain : List CGStep) (obj : List (Nat × Int))
    (finalCert : DualCert) (boundNum : Int) (boundDen : Nat) : Bool :=
  match runCGChain dStore dVar baseStore chain with
  | none => false
  | some finalStore =>
      checkFarkasDual dStore dVar finalStore obj finalCert boundNum boundDen

theorem checkCGChainTree_sound (dStore dVar : Nat) (baseStore : BTree Constraint)
    (chain : List CGStep) (obj : List (Nat × Int))
    (finalCert : DualCert) (boundNum : Int) (boundDen : Nat)
    (x : Nat → Int)
    (hx : ∀ j, 0 ≤ x j)
    (hbase : baseStore.All (fun c => c.Valid x))
    (hchk : checkCGChainTree dStore dVar baseStore chain obj finalCert boundNum boundDen = true) :
    (boundDen : Int) * evalTerms obj x ≤ boundNum := by
  unfold checkCGChainTree at hchk
  cases hchain : runCGChain dStore dVar baseStore chain with
  | none =>
      simp [hchain] at hchk
  | some finalStore =>
      simp only [hchain] at hchk
      have hfinal : finalStore.All (fun c => c.Valid x) :=
        runCGChain_sound dStore dVar x hx baseStore chain finalStore hbase hchain
      exact checkFarkasDual_sound dStore dVar finalStore obj finalCert boundNum boundDen x hx hfinal hchk

/--
Balanced-tree-backed integer-objective CG chain checker proving `obj · x ≤ bound`.
-/
def checkCGChainIntTree (dStore dVar : Nat) (baseStore : BTree Constraint)
    (chain : List CGStep) (obj : List (Nat × Int))
    (finalCert : DualCert) (bound : Int) : Bool :=
  match runCGChain dStore dVar baseStore chain with
  | none => false
  | some finalStore =>
      checkFarkasDualInt dStore dVar finalStore obj finalCert bound

theorem checkCGChainIntTree_sound (dStore dVar : Nat) (baseStore : BTree Constraint)
    (chain : List CGStep) (obj : List (Nat × Int))
    (finalCert : DualCert) (bound : Int)
    (x : Nat → Int)
    (hx : ∀ j, 0 ≤ x j)
    (hbase : baseStore.All (fun c => c.Valid x))
    (hchk : checkCGChainIntTree dStore dVar baseStore chain obj finalCert bound = true) :
    evalTerms obj x ≤ bound := by
  unfold checkCGChainIntTree at hchk
  cases hchain : runCGChain dStore dVar baseStore chain with
  | none =>
      simp [hchain] at hchk
  | some finalStore =>
      simp only [hchain] at hchk
      have hfinal : finalStore.All (fun c => c.Valid x) :=
        runCGChain_sound dStore dVar x hx baseStore chain finalStore hbase hchain
      exact checkFarkasDualInt_sound dStore dVar finalStore obj finalCert bound x hx hfinal hchk

end FastFarkas


namespace Erdos301V11FarkasPrefixes

def M : Nat := 1441440

def sumRecipScaled : List Nat → Nat
  | [] => 0
  | d :: ds => M / d + sumRecipScaled ds

def hyperedgeExact : List Nat → Bool
  | [] => false
  | a :: bs =>
      (0 < a) && (M % a == 0) && (bs.length ≥ 2) &&
      (bs.all (fun b => a < b && M % b == 0)) &&
      (M / a == sumRecipScaled bs)

def allHyperedgesExact : List (List Nat) → Bool
  | [] => true
  | e :: es => hyperedgeExact e && allHyperedgesExact es


def base_0 : Array FastFarkas.Constraint := #[
  { terms := [(0, 1)], rhs := 1 }
]

def obj_0 : List (Nat × Int) := [(0, 1)]

def cert_0 : FastFarkas.DualCert := {
  denom := 1,
  weights := [(0, 1)]
}

def edgesDivs_0 : List (List Nat) := []

theorem prefix_0_hyperedges_exact : allHyperedgesExact edgesDivs_0 = true := by decide

theorem prefix_0_farkas_valid :
    FastFarkas.checkCGChainInt 1 1 base_0 [] obj_0 cert_0 1 = true := by
  decide

theorem prefix_0_ub_sound (x : Nat → Int)
    (hx : ∀ j, 0 ≤ x j)
    (hbase : ∀ c ∈ base_0.toList, c.Valid x) :
    FastFarkas.evalTerms obj_0 x ≤ 1 :=
  FastFarkas.checkCGChainInt_sound 1 1 base_0 [] obj_0 cert_0 1
    x hx hbase prefix_0_farkas_valid

def base_1 : Array FastFarkas.Constraint := #[
  { terms := [(0, 1)], rhs := 1 }, { terms := [(1, 1)], rhs := 1 }
]

def obj_1 : List (Nat × Int) := [(0, 1), (1, 1)]

def cert_1 : FastFarkas.DualCert := {
  denom := 1,
  weights := [(0, 1), (1, 1)]
}

def edgesDivs_1 : List (List Nat) := []

theorem prefix_1_hyperedges_exact : allHyperedgesExact edgesDivs_1 = true := by decide

theorem prefix_1_farkas_valid :
    FastFarkas.checkCGChainInt 1 1 base_1 [] obj_1 cert_1 2 = true := by
  decide

theorem prefix_1_ub_sound (x : Nat → Int)
    (hx : ∀ j, 0 ≤ x j)
    (hbase : ∀ c ∈ base_1.toList, c.Valid x) :
    FastFarkas.evalTerms obj_1 x ≤ 2 :=
  FastFarkas.checkCGChainInt_sound 1 1 base_1 [] obj_1 cert_1 2
    x hx hbase prefix_1_farkas_valid

def base_2 : Array FastFarkas.Constraint := #[
  { terms := [(0, 1)], rhs := 1 }, { terms := [(1, 1)], rhs := 1 }, { terms := [(2, 1)], rhs := 1 }
]

def obj_2 : List (Nat × Int) := [(0, 1), (1, 1), (2, 1)]

def cert_2 : FastFarkas.DualCert := {
  denom := 1,
  weights := [(0, 1), (1, 1), (2, 1)]
}

def edgesDivs_2 : List (List Nat) := []

theorem prefix_2_hyperedges_exact : allHyperedgesExact edgesDivs_2 = true := by decide

theorem prefix_2_farkas_valid :
    FastFarkas.checkCGChainInt 2 2 base_2 [] obj_2 cert_2 3 = true := by
  decide

theorem prefix_2_ub_sound (x : Nat → Int)
    (hx : ∀ j, 0 ≤ x j)
    (hbase : ∀ c ∈ base_2.toList, c.Valid x) :
    FastFarkas.evalTerms obj_2 x ≤ 3 :=
  FastFarkas.checkCGChainInt_sound 2 2 base_2 [] obj_2 cert_2 3
    x hx hbase prefix_2_farkas_valid

def base_3 : Array FastFarkas.Constraint := #[
  { terms := [(0, 1)], rhs := 1 }, { terms := [(1, 1)], rhs := 1 }, { terms := [(2, 1)], rhs := 1 }, { terms := [(3, 1)], rhs := 1 }
]

def obj_3 : List (Nat × Int) := [(0, 1), (1, 1), (2, 1), (3, 1)]

def cert_3 : FastFarkas.DualCert := {
  denom := 1,
  weights := [(0, 1), (1, 1), (2, 1), (3, 1)]
}

def edgesDivs_3 : List (List Nat) := []

theorem prefix_3_hyperedges_exact : allHyperedgesExact edgesDivs_3 = true := by decide

theorem prefix_3_farkas_valid :
    FastFarkas.checkCGChainInt 2 2 base_3 [] obj_3 cert_3 4 = true := by
  decide

theorem prefix_3_ub_sound (x : Nat → Int)
    (hx : ∀ j, 0 ≤ x j)
    (hbase : ∀ c ∈ base_3.toList, c.Valid x) :
    FastFarkas.evalTerms obj_3 x ≤ 4 :=
  FastFarkas.checkCGChainInt_sound 2 2 base_3 [] obj_3 cert_3 4
    x hx hbase prefix_3_farkas_valid

def base_4 : Array FastFarkas.Constraint := #[
  { terms := [(0, 1)], rhs := 1 }, { terms := [(1, 1)], rhs := 1 }, { terms := [(2, 1)], rhs := 1 }, { terms := [(3, 1)], rhs := 1 }, { terms := [(4, 1)], rhs := 1 }
]

def obj_4 : List (Nat × Int) := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)]

def cert_4 : FastFarkas.DualCert := {
  denom := 1,
  weights := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)]
}

def edgesDivs_4 : List (List Nat) := []

theorem prefix_4_hyperedges_exact : allHyperedgesExact edgesDivs_4 = true := by decide

theorem prefix_4_farkas_valid :
    FastFarkas.checkCGChainInt 3 3 base_4 [] obj_4 cert_4 5 = true := by
  decide

theorem prefix_4_ub_sound (x : Nat → Int)
    (hx : ∀ j, 0 ≤ x j)
    (hbase : ∀ c ∈ base_4.toList, c.Valid x) :
    FastFarkas.evalTerms obj_4 x ≤ 5 :=
  FastFarkas.checkCGChainInt_sound 3 3 base_4 [] obj_4 cert_4 5
    x hx hbase prefix_4_farkas_valid

def base_5 : Array FastFarkas.Constraint := #[
  { terms := [(0, 1)], rhs := 1 }, { terms := [(3, 1)], rhs := 1 }, { terms := [(4, 1)], rhs := 1 }, { terms := [(1, 1), (2, 1), (5, 1)], rhs := 2 }
]

def obj_5 : List (Nat × Int) := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)]

def cert_5 : FastFarkas.DualCert := {
  denom := 1,
  weights := [(0, 1), (1, 1), (2, 1), (3, 1)]
}

def edgesDivs_5 : List (List Nat) := [[2, 3, 6]]

theorem prefix_5_hyperedges_exact : allHyperedgesExact edgesDivs_5 = true := by decide

theorem prefix_5_farkas_valid :
    FastFarkas.checkCGChainInt 2 3 base_5 [] obj_5 cert_5 5 = true := by
  decide

theorem prefix_5_ub_sound (x : Nat → Int)
    (hx : ∀ j, 0 ≤ x j)
    (hbase : ∀ c ∈ base_5.toList, c.Valid x) :
    FastFarkas.evalTerms obj_5 x ≤ 5 :=
  FastFarkas.checkCGChainInt_sound 2 3 base_5 [] obj_5 cert_5 5
    x hx hbase prefix_5_farkas_valid

def base_6 : Array FastFarkas.Constraint := #[
  { terms := [(0, 1)], rhs := 1 }, { terms := [(3, 1)], rhs := 1 }, { terms := [(4, 1)], rhs := 1 }, { terms := [(6, 1)], rhs := 1 }, { terms := [(1, 1), (2, 1), (5, 1)], rhs := 2 }
]

def obj_6 : List (Nat × Int) := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1)]

def cert_6 : FastFarkas.DualCert := {
  denom := 1,
  weights := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)]
}

def edgesDivs_6 : List (List Nat) := [[2, 3, 6]]

theorem prefix_6_hyperedges_exact : allHyperedgesExact edgesDivs_6 = true := by decide

theorem prefix_6_farkas_valid :
    FastFarkas.checkCGChainInt 3 3 base_6 [] obj_6 cert_6 6 = true := by
  decide

theorem prefix_6_ub_sound (x : Nat → Int)
    (hx : ∀ j, 0 ≤ x j)
    (hbase : ∀ c ∈ base_6.toList, c.Valid x) :
    FastFarkas.evalTerms obj_6 x ≤ 6 :=
  FastFarkas.checkCGChainInt_sound 3 3 base_6 [] obj_6 cert_6 6
    x hx hbase prefix_6_farkas_valid

def base_7 : Array FastFarkas.Constraint := #[
  { terms := [(0, 1)], rhs := 1 }, { terms := [(3, 1)], rhs := 1 }, { terms := [(4, 1)], rhs := 1 }, { terms := [(6, 1)], rhs := 1 }, { terms := [(7, 1)], rhs := 1 }, { terms := [(1, 1), (2, 1), (5, 1)], rhs := 2 }
]

def obj_7 : List (Nat × Int) := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1)]

def cert_7 : FastFarkas.DualCert := {
  denom := 1,
  weights := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)]
}

def edgesDivs_7 : List (List Nat) := [[2, 3, 6]]

theorem prefix_7_hyperedges_exact : allHyperedgesExact edgesDivs_7 = true := by decide

theorem prefix_7_farkas_valid :
    FastFarkas.checkCGChainInt 3 3 base_7 [] obj_7 cert_7 7 = true := by
  decide

theorem prefix_7_ub_sound (x : Nat → Int)
    (hx : ∀ j, 0 ≤ x j)
    (hbase : ∀ c ∈ base_7.toList, c.Valid x) :
    FastFarkas.evalTerms obj_7 x ≤ 7 :=
  FastFarkas.checkCGChainInt_sound 3 3 base_7 [] obj_7 cert_7 7
    x hx hbase prefix_7_farkas_valid

def base_8 : Array FastFarkas.Constraint := #[
  { terms := [(0, 1)], rhs := 1 }, { terms := [(3, 1)], rhs := 1 }, { terms := [(4, 1)], rhs := 1 }, { terms := [(6, 1)], rhs := 1 }, { terms := [(7, 1)], rhs := 1 }, { terms := [(8, 1)], rhs := 1 }, { terms := [(1, 1), (2, 1), (5, 1)], rhs := 2 }
]

def obj_8 : List (Nat × Int) := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1)]

def cert_8 : FastFarkas.DualCert := {
  denom := 1,
  weights := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1)]
}

def edgesDivs_8 : List (List Nat) := [[2, 3, 6]]

theorem prefix_8_hyperedges_exact : allHyperedgesExact edgesDivs_8 = true := by decide

theorem prefix_8_farkas_valid :
    FastFarkas.checkCGChainInt 3 4 base_8 [] obj_8 cert_8 8 = true := by
  decide

theorem prefix_8_ub_sound (x : Nat → Int)
    (hx : ∀ j, 0 ≤ x j)
    (hbase : ∀ c ∈ base_8.toList, c.Valid x) :
    FastFarkas.evalTerms obj_8 x ≤ 8 :=
  FastFarkas.checkCGChainInt_sound 3 4 base_8 [] obj_8 cert_8 8
    x hx hbase prefix_8_farkas_valid

def base_9 : Array FastFarkas.Constraint := #[
  { terms := [(0, 1)], rhs := 1 }, { terms := [(3, 1)], rhs := 1 }, { terms := [(4, 1)], rhs := 1 }, { terms := [(6, 1)], rhs := 1 }, { terms := [(7, 1)], rhs := 1 }, { terms := [(8, 1)], rhs := 1 }, { terms := [(9, 1)], rhs := 1 }, { terms := [(1, 1), (2, 1), (5, 1)], rhs := 2 }
]

def obj_9 : List (Nat × Int) := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1)]

def cert_9 : FastFarkas.DualCert := {
  denom := 1,
  weights := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1)]
}

def edgesDivs_9 : List (List Nat) := [[2, 3, 6]]

theorem prefix_9_hyperedges_exact : allHyperedgesExact edgesDivs_9 = true := by decide

theorem prefix_9_farkas_valid :
    FastFarkas.checkCGChainInt 3 4 base_9 [] obj_9 cert_9 9 = true := by
  decide

theorem prefix_9_ub_sound (x : Nat → Int)
    (hx : ∀ j, 0 ≤ x j)
    (hbase : ∀ c ∈ base_9.toList, c.Valid x) :
    FastFarkas.evalTerms obj_9 x ≤ 9 :=
  FastFarkas.checkCGChainInt_sound 3 4 base_9 [] obj_9 cert_9 9
    x hx hbase prefix_9_farkas_valid

def base_10 : Array FastFarkas.Constraint := #[
  { terms := [(0, 1)], rhs := 1 }, { terms := [(3, 1)], rhs := 1 }, { terms := [(4, 1)], rhs := 1 }, { terms := [(6, 1)], rhs := 1 }, { terms := [(7, 1)], rhs := 1 }, { terms := [(8, 1)], rhs := 1 }, { terms := [(9, 1)], rhs := 1 }, { terms := [(10, 1)], rhs := 1 }, { terms := [(1, 1), (2, 1), (5, 1)], rhs := 2 }
]

def obj_10 : List (Nat × Int) := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1)]

def cert_10 : FastFarkas.DualCert := {
  denom := 1,
  weights := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1)]
}

def edgesDivs_10 : List (List Nat) := [[2, 3, 6]]

theorem prefix_10_hyperedges_exact : allHyperedgesExact edgesDivs_10 = true := by decide

theorem prefix_10_farkas_valid :
    FastFarkas.checkCGChainInt 4 4 base_10 [] obj_10 cert_10 10 = true := by
  decide

theorem prefix_10_ub_sound (x : Nat → Int)
    (hx : ∀ j, 0 ≤ x j)
    (hbase : ∀ c ∈ base_10.toList, c.Valid x) :
    FastFarkas.evalTerms obj_10 x ≤ 10 :=
  FastFarkas.checkCGChainInt_sound 4 4 base_10 [] obj_10 cert_10 10
    x hx hbase prefix_10_farkas_valid

def base_11 : Array FastFarkas.Constraint := #[
  { terms := [(0, 1)], rhs := 1 }, { terms := [(4, 1)], rhs := 1 }, { terms := [(6, 1)], rhs := 1 }, { terms := [(7, 1)], rhs := 1 }, { terms := [(8, 1)], rhs := 1 }, { terms := [(9, 1)], rhs := 1 }, { terms := [(10, 1)], rhs := 1 }, { terms := [(0, 1), (1, 1), (2, 1), (5, 1)], rhs := 3 }, { terms := [(1, 1), (3, 1), (5, 1), (11, 1)], rhs := 3 }, { terms := [(2, 1), (3, 1), (11, 1)], rhs := 2 }
]

def obj_11 : List (Nat × Int) := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1)]

def cert_11 : FastFarkas.DualCert := {
  denom := 2,
  weights := [(0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2), (7, 1), (8, 1), (9, 1)]
}

def edgesDivs_11 : List (List Nat) := [[1, 2, 3, 6], [2, 4, 6, 12], [3, 4, 12]]

theorem prefix_11_hyperedges_exact : allHyperedgesExact edgesDivs_11 = true := by decide

theorem prefix_11_farkas_valid :
    FastFarkas.checkCGChainInt 4 4 base_11 [] obj_11 cert_11 10 = true := by
  decide

theorem prefix_11_ub_sound (x : Nat → Int)
    (hx : ∀ j, 0 ≤ x j)
    (hbase : ∀ c ∈ base_11.toList, c.Valid x) :
    FastFarkas.evalTerms obj_11 x ≤ 10 :=
  FastFarkas.checkCGChainInt_sound 4 4 base_11 [] obj_11 cert_11 10
    x hx hbase prefix_11_farkas_valid

def base_12 : Array FastFarkas.Constraint := #[
  { terms := [(0, 1)], rhs := 1 }, { terms := [(4, 1)], rhs := 1 }, { terms := [(6, 1)], rhs := 1 }, { terms := [(7, 1)], rhs := 1 }, { terms := [(8, 1)], rhs := 1 }, { terms := [(9, 1)], rhs := 1 }, { terms := [(10, 1)], rhs := 1 }, { terms := [(12, 1)], rhs := 1 }, { terms := [(0, 1), (1, 1), (2, 1), (5, 1)], rhs := 3 }, { terms := [(1, 1), (3, 1), (5, 1), (11, 1)], rhs := 3 }, { terms := [(2, 1), (3, 1), (11, 1)], rhs := 2 }
]

def obj_12 : List (Nat × Int) := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1), (12, 1)]

def cert_12 : FastFarkas.DualCert := {
  denom := 2,
  weights := [(0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (8, 1), (9, 1), (10, 1)]
}

def edgesDivs_12 : List (List Nat) := [[1, 2, 3, 6], [2, 4, 6, 12], [3, 4, 12]]

theorem prefix_12_hyperedges_exact : allHyperedgesExact edgesDivs_12 = true := by decide

theorem prefix_12_farkas_valid :
    FastFarkas.checkCGChainInt 4 4 base_12 [] obj_12 cert_12 11 = true := by
  decide

theorem prefix_12_ub_sound (x : Nat → Int)
    (hx : ∀ j, 0 ≤ x j)
    (hbase : ∀ c ∈ base_12.toList, c.Valid x) :
    FastFarkas.evalTerms obj_12 x ≤ 11 :=
  FastFarkas.checkCGChainInt_sound 4 4 base_12 [] obj_12 cert_12 11
    x hx hbase prefix_12_farkas_valid

def base_13 : Array FastFarkas.Constraint := #[
  { terms := [(0, 1)], rhs := 1 }, { terms := [(4, 1)], rhs := 1 }, { terms := [(6, 1)], rhs := 1 }, { terms := [(7, 1)], rhs := 1 }, { terms := [(8, 1)], rhs := 1 }, { terms := [(9, 1)], rhs := 1 }, { terms := [(10, 1)], rhs := 1 }, { terms := [(12, 1)], rhs := 1 }, { terms := [(13, 1)], rhs := 1 }, { terms := [(0, 1), (1, 1), (2, 1), (5, 1)], rhs := 3 }, { terms := [(1, 1), (3, 1), (5, 1), (11, 1)], rhs := 3 }, { terms := [(2, 1), (3, 1), (11, 1)], rhs := 2 }
]

def obj_13 : List (Nat × Int) := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1)]

def cert_13 : FastFarkas.DualCert := {
  denom := 2,
  weights := [(0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (8, 2), (9, 1), (10, 1), (11, 1)]
}

def edgesDivs_13 : List (List Nat) := [[1, 2, 3, 6], [2, 4, 6, 12], [3, 4, 12]]

theorem prefix_13_hyperedges_exact : allHyperedgesExact edgesDivs_13 = true := by decide

theorem prefix_13_farkas_valid :
    FastFarkas.checkCGChainInt 4 4 base_13 [] obj_13 cert_13 12 = true := by
  decide

theorem prefix_13_ub_sound (x : Nat → Int)
    (hx : ∀ j, 0 ≤ x j)
    (hbase : ∀ c ∈ base_13.toList, c.Valid x) :
    FastFarkas.evalTerms obj_13 x ≤ 12 :=
  FastFarkas.checkCGChainInt_sound 4 4 base_13 [] obj_13 cert_13 12
    x hx hbase prefix_13_farkas_valid

def base_16 : Array FastFarkas.Constraint := #[
  { terms := [(0, 1)], rhs := 1 }, { terms := [(4, 1)], rhs := 1 }, { terms := [(6, 1)], rhs := 1 }, { terms := [(7, 1)], rhs := 1 }, { terms := [(10, 1)], rhs := 1 }, { terms := [(12, 1)], rhs := 1 }, { terms := [(13, 1)], rhs := 1 }, { terms := [(15, 1)], rhs := 1 }, { terms := [(0, 1), (1, 1), (2, 1), (8, 1), (16, 1)], rhs := 4 }, { terms := [(1, 1), (3, 1), (8, 1), (11, 1), (16, 1)], rhs := 4 }, { terms := [(2, 1), (3, 1), (11, 1)], rhs := 2 }, { terms := [(5, 1), (9, 1), (14, 1)], rhs := 2 }
]

def obj_16 : List (Nat × Int) := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (14, 1), (15, 1), (16, 1)]

def cert_16 : FastFarkas.DualCert := {
  denom := 2,
  weights := [(0, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (8, 1), (9, 1), (10, 1), (11, 2)]
}

def edgesDivs_16 : List (List Nat) := [[1, 2, 3, 9, 18], [2, 4, 9, 12, 18], [3, 4, 12], [6, 10, 15]]

theorem prefix_16_hyperedges_exact : allHyperedgesExact edgesDivs_16 = true := by decide

theorem prefix_16_farkas_valid :
    FastFarkas.checkCGChainInt 4 5 base_16 [] obj_16 cert_16 14 = true := by
  decide

theorem prefix_16_ub_sound (x : Nat → Int)
    (hx : ∀ j, 0 ≤ x j)
    (hbase : ∀ c ∈ base_16.toList, c.Valid x) :
    FastFarkas.evalTerms obj_16 x ≤ 14 :=
  FastFarkas.checkCGChainInt_sound 4 5 base_16 [] obj_16 cert_16 14
    x hx hbase prefix_16_farkas_valid


end Erdos301V11FarkasPrefixes

#print axioms Erdos301V11FarkasPrefixes.prefix_0_farkas_valid
#print axioms Erdos301V11FarkasPrefixes.prefix_0_hyperedges_exact
#print axioms Erdos301V11FarkasPrefixes.prefix_0_ub_sound
#print axioms Erdos301V11FarkasPrefixes.prefix_1_farkas_valid
#print axioms Erdos301V11FarkasPrefixes.prefix_1_hyperedges_exact
#print axioms Erdos301V11FarkasPrefixes.prefix_1_ub_sound
#print axioms Erdos301V11FarkasPrefixes.prefix_11_ub_sound
#print axioms Erdos301V11FarkasPrefixes.prefix_13_ub_sound
#print axioms Erdos301V11FarkasPrefixes.prefix_16_ub_sound
