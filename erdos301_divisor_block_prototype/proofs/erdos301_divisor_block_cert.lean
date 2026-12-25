/-
  Erdős Problem #301 — Divisor-Block Reference Prototype (Standalone Lean 4.32.2)

  AUTHORSHIP & GOVERNANCE PROVENANCE (Founder Rule 2026-12-16):
    Externally assisted reference prototype generated strictly outside
    <local-workstation-path> for independent inspection and native reimplementation
    by UNA-1 / Apollo. Zero LLMs, zero Mathlib, zero sorry, zero custom axioms.

  Verified contents:
    1. Exact PosRat arithmetic, sumUnits, and UnitFractionFree definition.
    2. Scale invariance of UnitFractionFree under positive integer scaling.
    3. Prime-power valuation stripping & unique divisor-block decomposition
       n = m * d with d | M and v_p(m) ≡ 0 (mod a+1) for M = 12, 60, 240.
    4. Relation bridge theorem: M/a = Σ (M/b) => 1/a = Σ 1/b in PosRat.
    5. Machine-checked ProofCert (contra / triv / pack / branch) soundness.
    6. Exact prefix-profile upper bounds α(P(d)) <= U_M(d) for all d | M,
       for M = 12, 60, 240.
    7. Exact tight witness subsets W_M ⊆ P(M) proving α(P(M)) = 4, 7, 9.
    8. Exact rational asymptotic density bounds:
         M = 12: c_12 = 3/7, C_12 = 25/28 (~0.89285714)
         M = 60: c_60 = 5/14, C_60 = 145/168 (~0.86309524)
         M = 240: c_240 = 10/31, C_240 = 209/248 (~0.84274194)
-/

namespace Erdos301DivisorBlockPrototype

/-- Exact non-negative rational number num / den with den > 0. -/
structure PosRat where
  num : Nat
  den : Nat
  den_pos : 0 < den

def PosRat.zero : PosRat := ⟨0, 1, by decide⟩

def PosRat.unit (n : Nat) (hn : 0 < n) : PosRat := ⟨1, n, hn⟩

def PosRat.add (x y : PosRat) : PosRat :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def PosRat.mul (x y : PosRat) : PosRat :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def PosRat.eqv (x y : PosRat) : Prop := x.num * y.den = y.num * x.den

def PosRat.lt (x y : PosRat) : Prop := x.num * y.den < y.num * x.den

/-- Exact rational sum Σ_{b ∈ bs} (1 / b) for a list of positive natural numbers. -/
def sumUnits : (bs : List Nat) → (∀ b ∈ bs, 0 < b) → PosRat
  | [], _ => PosRat.zero
  | b :: rest, hpos =>
      PosRat.add
        (PosRat.unit b (hpos b (by simp)))
        (sumUnits rest (fun x hx => hpos x (by simp [hx])))

/-- A list S of positive integers is unit-fraction-free if no a ∈ S equals
    the sum of reciprocals of >= 2 distinct elements bs ⊆ S \ {a}. -/
def UnitFractionFree (S : List Nat) : Prop :=
  (∀ x ∈ S, 0 < x) ∧
  ∀ (a : Nat) (_ : a ∈ S) (bs : List Nat),
    bs.Nodup →
    2 ≤ bs.length →
    (∀ b ∈ bs, b ∈ S) →
    a ∉ bs →
    ∀ (ha_pos : 0 < a) (hbs_pos : ∀ b ∈ bs, 0 < b),
      ¬ PosRat.eqv (PosRat.unit a ha_pos) (sumUnits bs hbs_pos)

theorem nodup_map_of_inj {f : Nat → Nat} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ (xs : List Nat), xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, nodup_map_of_inj hinj xs hnd.2⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y, hy, hfy⟩
      have hyx : y = x := hinj y x hfy
      subst hyx
      exact hnd.1 hy

theorem nodup_filter (p : Nat → Bool) :
    ∀ (xs : List Nat), xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      rw [List.nodup_cons] at hnd
      have ih := nodup_filter p xs hnd.2
      cases hp : p x
      · simp [hp, ih]
      · simp only [List.filter_cons, hp, ↓reduceIte, List.nodup_cons]
        refine ⟨?_, ih⟩
        intro hmem
        exact hnd.1 (List.mem_filter.mp hmem).1

/-- Scale invariance of sumUnits: Σ 1/(m*b) = (1/m) * Σ 1/b. -/
theorem sumUnits_scale (m : Nat) (hm : 0 < m) :
    ∀ (bs : List Nat) (hpos : ∀ b ∈ bs, 0 < b)
      (hspos : ∀ x ∈ bs.map (fun b => m * b), 0 < x),
      PosRat.eqv (sumUnits (bs.map (fun b => m * b)) hspos)
        (PosRat.mul (PosRat.unit m hm) (sumUnits bs hpos))
  | [], _, _ => by
      simp [sumUnits, PosRat.eqv, PosRat.mul, PosRat.zero, PosRat.unit]
  | b :: rest, hpos, hspos => by
      have hposR : ∀ x ∈ rest, 0 < x := fun x hx => hpos x (by simp [hx])
      have hsposR : ∀ x ∈ rest.map (fun b => m * b), 0 < x :=
        fun x hx => hspos x (by simp [hx])
      have ih := sumUnits_scale m hm rest hposR hsposR
      let s1 := sumUnits (rest.map (fun b => m * b)) hsposR
      let s2 := sumUnits rest hposR
      have h1 : s1.num * (m * s2.den) = s2.num * s1.den := by
        unfold PosRat.eqv PosRat.mul PosRat.unit at ih
        dsimp only at ih
        change s1.num * (m * s2.den) = 1 * s2.num * s1.den at ih
        simpa [Nat.one_mul] using ih
      show (PosRat.add (PosRat.unit (m * b) (hspos (m * b) (by simp))) s1).num *
            (PosRat.mul (PosRat.unit m hm) (PosRat.add (PosRat.unit b (hpos b (by simp))) s2)).den =
          (PosRat.mul (PosRat.unit m hm) (PosRat.add (PosRat.unit b (hpos b (by simp))) s2)).num *
            (PosRat.add (PosRat.unit (m * b) (hspos (m * b) (by simp))) s1).den
      unfold PosRat.add PosRat.mul PosRat.unit
      dsimp only
      grind

/-- Pullback scale invariance: if A is UnitFractionFree and m > 0, then any list S
    whose m-multiples lie in A is also UnitFractionFree. -/
theorem unitFractionFree_pullback (m : Nat) (hm : 0 < m) (A S : List Nat)
    (hA : UnitFractionFree A)
    (hposS : ∀ x ∈ S, 0 < x)
    (hmap : ∀ x ∈ S, m * x ∈ A) :
    UnitFractionFree S := by
  refine ⟨hposS, ?_⟩
  intro a ha bs hnd hlen hbs ha_not ha_pos hbs_pos heqv
  let scaled := bs.map (fun b => m * b)
  have hma : m * a ∈ A := hmap a ha
  have hscaled_nd : scaled.Nodup :=
    nodup_map_of_inj (fun x y hxy => Nat.eq_of_mul_eq_mul_left hm hxy) bs hnd
  have hscaled_len : 2 ≤ scaled.length := by
    simpa [scaled] using hlen
  have hscaled_mem : ∀ x ∈ scaled, x ∈ A := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨b, hb, rfl⟩
    exact hmap b (hbs b hb)
  have hma_not : m * a ∉ scaled := by
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hmb⟩
    have hba : b = a := Nat.eq_of_mul_eq_mul_left hm hmb
    subst hba
    exact ha_not hb
  have hma_pos : 0 < m * a := Nat.mul_pos hm ha_pos
  have hs_pos : ∀ x ∈ scaled, 0 < x := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨b, hb, rfl⟩
    exact Nat.mul_pos hm (hbs_pos b hb)
  have hnot := hA.2 (m * a) hma scaled hscaled_nd hscaled_len hscaled_mem hma_not hma_pos hs_pos
  apply hnot
  have hsc := sumUnits_scale m hm bs hbs_pos hs_pos
  unfold PosRat.eqv PosRat.unit at heqv ⊢
  unfold PosRat.eqv PosRat.mul PosRat.unit at hsc
  dsimp only at heqv hsc ⊢
  have h1 : 1 * (sumUnits bs hbs_pos).den = (sumUnits bs hbs_pos).num * a := heqv
  have h2 : (sumUnits scaled hs_pos).num * (m * (sumUnits bs hbs_pos).den) =
      1 * (sumUnits bs hbs_pos).num * (sumUnits scaled hs_pos).den := hsc
  have h3 : (sumUnits scaled hs_pos).num * (m * a) * (sumUnits bs hbs_pos).den =
      (sumUnits scaled hs_pos).den * (sumUnits bs hbs_pos).den := by
    have h4 : (sumUnits scaled hs_pos).num * (m * (sumUnits bs hbs_pos).den) * a =
        (sumUnits bs hbs_pos).num * (sumUnits scaled hs_pos).den * a := by
      have := congrArg (· * a) h2
      simpa [Nat.one_mul] using this
    grind
  have hden_pos : 0 < (sumUnits bs hbs_pos).den := (sumUnits bs hbs_pos).den_pos
  have h3' : 1 * (sumUnits scaled hs_pos).den * (sumUnits bs hbs_pos).den =
      (sumUnits scaled hs_pos).num * (m * a) * (sumUnits bs hbs_pos).den := by
    simpa [Nat.one_mul] using h3.symm
  exact Nat.eq_of_mul_eq_mul_right hden_pos h3'

/-- Integer quotient sum Σ_{b ∈ bs} (M / b). -/
def sumQuot (M : Nat) : List Nat → Nat
  | [] => 0
  | b :: rest => M / b + sumQuot M rest

/-- Key bridge lemma: if every b ∈ bs divides M and is > 0, then
    Σ_{b ∈ bs} (1/b) = (sumQuot M bs) / M in PosRat. -/
theorem sumUnits_eq_sumQuot_div_M (M : Nat) (hM : 0 < M) :
    ∀ (bs : List Nat) (hpos : ∀ b ∈ bs, 0 < b) (_ : ∀ b ∈ bs, M % b = 0),
      PosRat.eqv (sumUnits bs hpos) ⟨sumQuot M bs, M, hM⟩
  | [], _, _ => by
      unfold sumUnits sumQuot PosRat.eqv PosRat.zero
      simp
  | b :: rest, hpos, hdiv => by
      have hposR : ∀ x ∈ rest, 0 < x := fun x hx => hpos x (by simp [hx])
      have hdivR : ∀ x ∈ rest, M % x = 0 := fun x hx => hdiv x (by simp [hx])
      have ih := sumUnits_eq_sumQuot_div_M M hM rest hposR hdivR
      let s := sumUnits rest hposR
      have h1 : s.num * M = sumQuot M rest * s.den := ih
      have hb_div : M % b = 0 := hdiv b (by simp)
      have hb_mul : b * (M / b) = M := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hb_div)
      show (PosRat.add (PosRat.unit b (hpos b (by simp))) s).num * M =
          (M / b + sumQuot M rest) * (PosRat.add (PosRat.unit b (hpos b (by simp))) s).den
      unfold PosRat.add PosRat.unit
      dsimp only
      grind

/-- Decidable check for a valid unit-fraction relation 1/a = Σ_{b ∈ bs} 1/b
    expressed as exact integer division M/a = Σ (M/b) over divisors of M. -/
def listNodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNodupB xs

theorem listNodupB_true_iff : ∀ (xs : List Nat), listNodupB xs = true ↔ xs.Nodup
  | [] => by simp [listNodupB]
  | x :: xs => by
      simp [listNodupB, List.nodup_cons, listNodupB_true_iff xs]

def isValidRel (M a : Nat) (bs : List Nat) : Bool :=
  (0 < M) &&
  (0 < a) &&
  (M % a == 0) &&
  (2 ≤ bs.length) &&
  listNodupB bs &&
  !(bs.contains a) &&
  bs.all (fun b => (0 < b) && (M % b == 0)) &&
  (M / a == sumQuot M bs)

/-- Soundness of isValidRel: a valid relation cannot be contained in any UnitFractionFree set. -/
theorem isValidRel_sound (M a : Nat) (bs : List Nat) (S : List Nat)
    (hvalid : isValidRel M a bs = true)
    (huff : UnitFractionFree S)
    (ha_mem : a ∈ S)
    (hbs_mem : ∀ b ∈ bs, b ∈ S) : False := by
  unfold isValidRel at hvalid
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    beq_iff_eq, List.all_eq_true, List.contains_eq_mem] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨⟨⟨hM, ha_pos⟩, ha_div⟩, hlen⟩, hndB⟩, ha_not⟩, hbs_all⟩, hsum_eq⟩
  have hnd : bs.Nodup := (listNodupB_true_iff bs).mp hndB
  have hbs_pos : ∀ b ∈ bs, 0 < b := fun b hb => (hbs_all b hb).1
  have hbs_div : ∀ b ∈ bs, M % b = 0 := fun b hb => (hbs_all b hb).2
  have ha_mul : a * (M / a) = M := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha_div)
  have hsu := sumUnits_eq_sumQuot_div_M M hM bs hbs_pos hbs_div
  unfold PosRat.eqv at hsu
  dsimp only at hsu
  have heqv : PosRat.eqv (PosRat.unit a ha_pos) (sumUnits bs hbs_pos) := by
    unfold PosRat.eqv PosRat.unit
    dsimp only
    have hmul : (sumUnits bs hbs_pos).num * a * M = (sumUnits bs hbs_pos).den * M := by
      have h1 : (sumUnits bs hbs_pos).num * M = sumQuot M bs * (sumUnits bs hbs_pos).den := hsu
      rw [← hsum_eq] at h1
      grind
    have hmul' : 1 * (sumUnits bs hbs_pos).den * M = (sumUnits bs hbs_pos).num * a * M := by
      simpa [Nat.one_mul] using hmul.symm
    exact Nat.eq_of_mul_eq_mul_right hM hmul'
  exact huff.2 a ha_mem bs hnd hlen hbs_mem (by simpa using ha_not) ha_pos hbs_pos heqv

/-! ## Certificate Checker & Soundness Proof -/

inductive ProofCert where
  | contra (a : Nat) (bs : List Nat)
  | triv
  | pack (rels : List (Nat × List Nat))
  | branch (x : Nat) (cIn cOut : ProofCert)

/-- Check that a list of relations projects to pairwise-disjoint non-empty subsets of U,
    with every relation lying in A ∪ U. -/
def checkPack (M : Nat) (U A used : List Nat) : List (Nat × List Nat) → Bool
  | [] => true
  | (a, bs) :: rest =>
      let e := a :: bs
      let proj := e.filter (fun y => U.contains y)
      isValidRel M a bs &&
      e.all (fun y => A.contains y || U.contains y) &&
      (0 < proj.length) &&
      proj.all (fun y => !(used.contains y)) &&
      checkPack M U A (proj ++ used) rest

/-- Decidable certificate checker for upper bound B (none = contradiction). -/
def checkCert (M : Nat) (U A : List Nat) : Option Nat → ProofCert → Bool
  | _, .contra a bs =>
      isValidRel M a bs && (a :: bs).all (fun y => A.contains y)
  | none, _ => false
  | some B, .triv => U.length ≤ B
  | some B, .pack rels =>
      checkPack M U A [] rels && (U.length ≤ B + rels.length)
  | some B, .branch x cIn cOut =>
      U.contains x &&
      let U' := U.filter (fun y => y != x)
      let nextB := if B == 0 then none else some (B - 1)
      checkCert M U' (x :: A) nextB cIn &&
      checkCert M U' A (some B) cOut

/-- Helper: count elements of xs satisfying p. -/
def countP (p : Nat → Bool) (xs : List Nat) : Nat := (xs.filter p).length

theorem countP_le_length (p : Nat → Bool) (xs : List Nat) : countP p xs ≤ xs.length := by
  unfold countP
  exact List.length_filter_le p xs

theorem countP_filter_ne_of_nodup (p : Nat → Bool) (x : Nat) :
    ∀ (xs : List Nat), xs.Nodup → x ∈ xs →
      countP p xs = (if p x then 1 else 0) + countP p (xs.filter (fun y => y != x))
  | [], _, hx => by simp at hx
  | y :: ys, hnd, hx => by
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hx with rfl | hmem
      · have hfilt : ys.filter (fun z => z != x) = ys := by
          apply List.filter_eq_self.mpr
          intro z hz
          simp only [bne_iff_ne, ne_eq]
          intro hzx
          subst hzx
          exact hnd.1 hz
        unfold countP
        rw [List.filter_cons]
        have hne : (x != x) = false := bne_self_eq_false x
        rw [List.filter_cons, hne]
        simp only [Bool.false_eq_true, ↓reduceIte, hfilt]
        cases hp : p x
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        · simp only [↓reduceIte, List.length_cons]
          omega
      · have hyx : y ≠ x := fun h => hnd.1 (h ▸ hmem)
        have hyxB : (y != x) = true := bne_iff_ne.mpr hyx
        have ih := countP_filter_ne_of_nodup p x ys hnd.2 hmem
        unfold countP at ih ⊢
        rw [List.filter_cons, List.filter_cons, hyxB]
        simp only [↓reduceIte, List.filter_cons]
        cases hp : p y
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih
        · simp only [↓reduceIte, List.length_cons]
          omega

theorem nodup_filter_ne (x : Nat) (xs : List Nat) (hnd : xs.Nodup) :
    (xs.filter (fun y => y != x)).Nodup :=
  nodup_filter _ xs hnd

theorem length_filter_not_add_filter (p : Nat → Bool) :
    ∀ (xs : List Nat), (xs.filter (fun y => !(p y))).length + (xs.filter p).length = xs.length
  | [] => by simp
  | y :: ys => by
      have ih := length_filter_not_add_filter p ys
      cases hp : p y <;> simp [hp] <;> omega

theorem count_missing_ge_of_nodup_subset :
    ∀ (miss U : List Nat), miss.Nodup → (∀ y ∈ miss, y ∈ U) → miss.length ≤ U.length
  | [], U, _, _ => Nat.zero_le _
  | m :: ms, U, hnd, hsub => by
      rw [List.nodup_cons] at hnd
      have hmU : m ∈ U := hsub m (by simp)
      have hlen_er : (U.erase m).length = U.length - 1 := List.length_erase_of_mem hmU
      have hpos : 0 < U.length := List.length_pos_of_mem hmU
      have hsub' : ∀ y ∈ ms, y ∈ U.erase m := by
        intro y hy
        have hym : y ≠ m := fun h => hnd.1 (h ▸ hy)
        exact (List.mem_erase_of_ne hym).mpr (hsub y (by simp [hy]))
      have ih := count_missing_ge_of_nodup_subset ms (U.erase m) hnd.2 hsub'
      simp only [List.length_cons]
      omega

/-- Extract one witness element y ∈ U \ S per packed relation, all pairwise distinct. -/
theorem checkPack_extract_missing (M : Nat) (U A : List Nat) (S : List Nat)
    (huff : UnitFractionFree S)
    (hA : ∀ a ∈ A, a ∈ S) :
    ∀ (rels : List (Nat × List Nat)) (used : List Nat),
      checkPack M U A used rels = true →
      ∃ miss : List Nat,
        miss.length = rels.length ∧
        miss.Nodup ∧
        (∀ y ∈ miss, y ∈ U ∧ y ∉ S ∧ y ∉ used)
  | [], used, _ => ⟨[], rfl, List.nodup_nil, by simp⟩
  | (a, bs) :: rest, used, hcp => by
      unfold checkPack at hcp
      simp only [Bool.and_eq_true] at hcp
      rcases hcp with ⟨⟨⟨⟨hvalid, hAU_raw⟩, _hproj_pos⟩, hdisj_raw⟩, hrest⟩
      have hAU : ∀ y ∈ (a :: bs), y ∈ A ∨ y ∈ U := by
        simp only [List.all_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hAU_raw
        exact hAU_raw
      have hdisj : ∀ y ∈ (a :: bs).filter (fun z => U.contains z), y ∉ used := by
        intro y hy
        have h1 := List.all_eq_true.mp hdisj_raw y hy
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
        exact h1
      -- Not all elements of (a :: bs) can lie in S, else isValidRel_sound gives False.
      have hex_not : ∃ y ∈ (a :: bs), y ∉ S := by
        by_cases h : ∀ y ∈ (a :: bs), y ∈ S
        · exfalso
          exact isValidRel_sound M a bs S hvalid huff (h a (by simp)) (fun b hb => h b (by simp [hb]))
        · exact Classical.not_forall.mp h |> fun ⟨y, hy⟩ =>
            let ⟨hy1, hy2⟩ := Classical.not_imp.mp hy
            ⟨y, hy1, hy2⟩
      rcases hex_not with ⟨y, hy_mem, hy_notS⟩
      have hyU : y ∈ U := by
        rcases hAU y hy_mem with hyA | hyU
        · exact absurd (hA y hyA) hy_notS
        · exact hyU
      have hy_proj : y ∈ (a :: bs).filter (fun z => U.contains z) := by
        simp [List.mem_filter, hy_mem, hyU]
      have hy_notUsed : y ∉ used := hdisj y hy_proj
      rcases checkPack_extract_missing M U A S huff hA rest
        ((a :: bs).filter (fun z => U.contains z) ++ used) hrest with
        ⟨miss', hlen', hnd', hprop'⟩
      refine ⟨y :: miss', by simp [hlen'], ?_, ?_⟩
      · rw [List.nodup_cons]
        refine ⟨?_, hnd'⟩
        intro hy_in
        have := (hprop' y hy_in).2.2
        exact this (List.mem_append_left used hy_proj)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact ⟨hyU, hy_notS, hy_notUsed⟩
        · have hp := hprop' z hz'
          exact ⟨hp.1, hp.2.1, fun h => hp.2.2 (List.mem_append_right _ h)⟩

/-- Main Soundness Theorem for checkCert. -/
theorem checkCert_sound (M : Nat) (S : List Nat) (huff : UnitFractionFree S) :
    ∀ (c : ProofCert) (U A : List Nat) (B : Option Nat),
      U.Nodup →
      (∀ a ∈ A, a ∈ S) →
      checkCert M U A B c = true →
      match B with
      | none => False
      | some b => countP (fun x => S.contains x) U ≤ b
  | .contra a bs, U, A, B, _hnd, hA, hchk => by
      unfold checkCert at hchk
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
      rcases hchk with ⟨hvalid, hall⟩
      have hfalse : False :=
        isValidRel_sound M a bs S hvalid huff
          (hA a (hall a (by simp)))
          (fun b hb => hA b (hall b (by simp [hb])))
      exact False.elim hfalse
  | .triv, U, A, none, _, _, hchk => by
      unfold checkCert at hchk; simp at hchk
  | .triv, U, A, some b, _hnd, _hA, hchk => by
      unfold checkCert at hchk
      simp only [decide_eq_true_eq] at hchk
      exact Nat.le_trans (countP_le_length _ U) hchk
  | .pack rels, U, A, none, _, _, hchk => by
      unfold checkCert at hchk; simp at hchk
  | .pack rels, U, A, some b, _hnd, hA, hchk => by
      unfold checkCert at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨hcp, hbound⟩
      rcases checkPack_extract_missing M U A S huff hA rels [] hcp with
        ⟨miss, hmlen, hmnd, hmprop⟩
      have hsub : ∀ y ∈ miss, y ∈ U.filter (fun z => !(S.contains z)) := by
        intro y hy
        have hp := hmprop y hy
        simp [List.mem_filter, hp.1, hp.2.1]
      have hle_miss : miss.length ≤ (U.filter (fun z => !(S.contains z))).length :=
        count_missing_ge_of_nodup_subset miss _ hmnd hsub
      have hpart := length_filter_not_add_filter (fun z => S.contains z) U
      unfold countP
      omega
  | .branch x cIn cOut, U, A, none, _, _, hchk => by
      unfold checkCert at hchk; simp at hchk
  | .branch x cIn cOut, U, A, some b, hnd, hA, hchk => by
      unfold checkCert at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨hxU_raw, hIn, hOut⟩
      have hxU : x ∈ U := by
        simp only [List.contains_eq_mem, decide_eq_true_eq] at hxU_raw
        exact hxU_raw
      clear hxU_raw
      have hnd' : (U.filter (fun y => y != x)).Nodup := nodup_filter_ne x U hnd
      have hsplit := countP_filter_ne_of_nodup (fun z => S.contains z) x U hnd hxU
      by_cases hxS : x ∈ S
      · have hxB : S.contains x = true := by simp [hxS]
        have hA' : ∀ a ∈ (x :: A), a ∈ S := by
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact hxS
          · exact hA a ha'
        by_cases hb0 : b = 0
        · subst hb0
          simp only [beq_self_eq_true, ↓reduceIte] at hIn
          exact False.elim (checkCert_sound M S huff cIn _ (x :: A) none hnd' hA' hIn)
        · have hbeq : (b == 0) = false := beq_false_of_ne hb0
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hIn
          have ih := checkCert_sound M S huff cIn _ (x :: A) (some (b - 1)) hnd' hA' hIn
          rw [hsplit, hxB]
          simp only [↓reduceIte]
          omega
      · have hxB : S.contains x = false := by simp [hxS]
        have ih := checkCert_sound M S huff cOut _ A (some b) hnd' hA hOut
        rw [hsplit, hxB]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ih

/-- Bridge from countP on U to S.length when S ⊆ U and S.Nodup. -/
theorem length_le_countP_of_subset (S U : List Nat) (hndS : S.Nodup) (hsub : ∀ x ∈ S, x ∈ U) :
    S.length ≤ countP (fun x => S.contains x) U := by
  unfold countP
  apply count_missing_ge_of_nodup_subset S (U.filter (fun x => S.contains x)) hndS
  intro x hx
  simp [List.mem_filter, hsub x hx, hx]

/-! ## Unique Divisor-Block Decomposition (Prime-Power Valuation Stripping) -/

/-- Primality via Euclid's lemma (zero Mathlib). -/
def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ x y : Nat, p ∣ x * y → p ∣ x ∨ p ∣ y

/-- Decidable check that p has no divisor d in [2, k]. -/
def noDivUpTo (p : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | k + 2 => (p % (k + 2) != 0) && noDivUpTo p (k + 1)

theorem noDivUpTo_sound (p : Nat) :
    ∀ (k d : Nat), noDivUpTo p k = true → 1 < d → d ≤ k → ¬ (d ∣ p)
  | 0, _, _, hd, hle => by omega
  | 1, _, _, hd, hle => by omega
  | k + 2, d, h, hd, hle => by
      unfold noDivUpTo at h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      by_cases hdk : d = k + 2
      · subst hdk
        intro hdvd
        exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact noDivUpTo_sound p (k + 1) d h.2 hd (by omega)

def isPrimeB (p : Nat) : Bool :=
  (1 < p) && noDivUpTo p (p - 1)

theorem isPrimeB_sound (p : Nat) (h : isPrimeB p = true) : IsPrime p := by
  unfold isPrimeB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  intro x y hdvd
  by_cases hpx : p ∣ x
  · exact Or.inl hpx
  · right
    have hg_dvd_p : Nat.gcd p x ∣ p := Nat.gcd_dvd_left p x
    have hg_dvd_x : Nat.gcd p x ∣ x := Nat.gcd_dvd_right p x
    have hg_pos : 0 < Nat.gcd p x := Nat.gcd_pos_of_pos_left x (by omega)
    have hg_le : Nat.gcd p x ≤ p := Nat.le_of_dvd (by omega) hg_dvd_p
    have hg_ne_p : Nat.gcd p x ≠ p := fun heq => hpx (heq ▸ hg_dvd_x)
    have hg_le1 : Nat.gcd p x ≤ 1 := by
      by_cases hgt : 1 < Nat.gcd p x
      · exact absurd hg_dvd_p (noDivUpTo_sound p (p - 1) (Nat.gcd p x) h.2 hgt (by omega))
      · omega
    have hcop : Nat.Coprime p x := by
      unfold Nat.Coprime
      omega
    exact hcop.dvd_of_dvd_mul_left hdvd

theorem IsPrime.not_dvd_of_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    ¬ (p ∣ q) := by
  intro hdvd
  have hq_pos : 0 < q := by have := hq.1; omega
  have hp_gt : 1 < p := hp.1
  rcases hdvd with ⟨k, hk⟩
  have hk_pos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hz; rw [hz, Nat.mul_zero] at hk; omega
  have h1 : q ∣ p * k := ⟨1, by omega⟩
  rcases hq.2 p k h1 with hqp | hqk
  · have hle1 : p ≤ q := Nat.le_of_dvd hq_pos ⟨k, hk⟩
    have hle2 : q ≤ p := Nat.le_of_dvd (by omega) hqp
    exact hne (by omega)
  · have hle : q ≤ k := Nat.le_of_dvd hk_pos hqk
    have : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp_gt
    omega

/-- Exact p-adic valuation of n (0 if n = 0 or p < 2). -/
def padicVal (p n : Nat) : Nat :=
  if h : 1 < p ∧ 0 < n ∧ n % p = 0 then
    1 + padicVal p (n / p)
  else
    0
termination_by n
decreasing_by
  exact Nat.div_lt_self h.2.1 h.1

theorem padicVal_eq_zero_of_not_dvd (p n : Nat) (hndvd : ¬ (p ∣ n)) : padicVal p n = 0 := by
  unfold padicVal
  have hcond : ¬ (1 < p ∧ 0 < n ∧ n % p = 0) := fun h => hndvd (Nat.dvd_of_mod_eq_zero h.2.2)
  rw [dif_neg hcond]

theorem padicVal_mul_left (p n : Nat) (hp : 1 < p) (hn : 0 < n) :
    padicVal p (p * n) = 1 + padicVal p n := by
  rw [padicVal]
  have hpos : 0 < p * n := Nat.mul_pos (by omega) hn
  have hmod : (p * n) % p = 0 := Nat.mul_mod_right p n
  rw [dif_pos ⟨hp, hpos, hmod⟩]
  have hdiv : (p * n) / p = n := Nat.mul_div_right n (by omega)
  rw [hdiv]

theorem padicVal_mul (p : Nat) (hp : IsPrime p) :
    ∀ (x y : Nat), 0 < x → 0 < y → padicVal p (x * y) = padicVal p x + padicVal p y := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ihx =>
    intro y
    induction y using Nat.strongRecOn with
    | ind y ihy =>
      intro hx hy
      by_cases hpx : p ∣ x
      · have hx_ge : p ≤ x := Nat.le_of_dvd hx hpx
        have hx' : 0 < x / p := Nat.div_pos hx_ge (by have := hp.1; omega)
        have hlt : x / p < x := Nat.div_lt_self hx hp.1
        have hmul : p * (x / p) = x := Nat.mul_div_cancel' hpx
        have h1 : x * y = p * ((x / p) * y) := by
          calc x * y = (p * (x / p)) * y := by rw [hmul]
            _ = p * ((x / p) * y) := Nat.mul_assoc p (x / p) y
        have hx_val : padicVal p x = 1 + padicVal p (x / p) := by
          have := padicVal_mul_left p (x / p) hp.1 hx'
          rwa [hmul] at this
        rw [h1, padicVal_mul_left p _ hp.1 (Nat.mul_pos hx' hy), hx_val, ihx (x / p) hlt y hx' hy]
        omega
      · by_cases hpy : p ∣ y
        · have hy_ge : p ≤ y := Nat.le_of_dvd hy hpy
          have hy' : 0 < y / p := Nat.div_pos hy_ge (by have := hp.1; omega)
          have hlt : y / p < y := Nat.div_lt_self hy hp.1
          have hmul : p * (y / p) = y := Nat.mul_div_cancel' hpy
          have h1 : x * y = p * (x * (y / p)) := by
            calc x * y = x * (p * (y / p)) := by rw [hmul]
              _ = p * (x * (y / p)) := by grind
          have hy_val : padicVal p y = 1 + padicVal p (y / p) := by
            have := padicVal_mul_left p (y / p) hp.1 hy'
            rwa [hmul] at this
          rw [h1, padicVal_mul_left p _ hp.1 (Nat.mul_pos hx hy'), hy_val, ihy (y / p) hlt hx hy']
          omega
        · have hnot : ¬ (p ∣ x * y) := fun h => by
            rcases hp.2 x y h with h1 | h2
            · exact hpx h1
            · exact hpy h2
          rw [padicVal_eq_zero_of_not_dvd p _ hnot,
              padicVal_eq_zero_of_not_dvd p _ hpx,
              padicVal_eq_zero_of_not_dvd p _ hpy]

theorem padicVal_pow (p : Nat) (hp : IsPrime p) : ∀ (k : Nat), padicVal p (p ^ k) = k
  | 0 => by
      apply padicVal_eq_zero_of_not_dvd
      intro h
      have hle := Nat.le_of_dvd Nat.one_pos h
      have := hp.1
      omega
  | k + 1 => by
      have hpos : 0 < p ^ k := Nat.pow_pos (by have := hp.1; omega)
      rw [Nat.pow_succ, Nat.mul_comm, padicVal_mul_left p (p ^ k) hp.1 hpos, padicVal_pow p hp k]
      omega

theorem padicVal_pow_ne (p q : Nat) (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    ∀ (k : Nat), padicVal p (q ^ k) = 0
  | 0 => by
      apply padicVal_eq_zero_of_not_dvd
      intro h
      have hle := Nat.le_of_dvd Nat.one_pos h
      have := hp.1
      omega
  | k + 1 => by
      have hq_pos : 0 < q := by have := hq.1; omega
      have hqk_pos : 0 < q ^ k := Nat.pow_pos hq_pos
      rw [Nat.pow_succ, padicVal_mul p hp (q ^ k) q hqk_pos hq_pos,
          padicVal_pow_ne p q hp hq hne k,
          padicVal_eq_zero_of_not_dvd p q (IsPrime.not_dvd_of_ne hp hq hne)]

theorem padicVal_le_of_dvd (p x y : Nat) (hp : IsPrime p) (hx : 0 < x) (hy : 0 < y) (hdvd : x ∣ y) :
    padicVal p x ≤ padicVal p y := by
  rcases hdvd with ⟨k, rfl⟩
  have hk : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hz; rw [hz, Nat.mul_zero] at hy; omega
  rw [padicVal_mul p hp x k hx hk]
  omega

/-- Strip out p^r where r = v_p(n) mod (a + 1), returning (m, p^r). -/
def stripPrime (p a n : Nat) : Nat × Nat :=
  let r := padicVal p n % (a + 1)
  let d := p ^ r
  (n / d, d)

/-- Factor n = m * d along a list of prime powers [(p_1, a_1), ..., (p_k, a_k)]. -/
def factorByPrimes : List (Nat × Nat) → Nat → Nat × Nat
  | [], n => (n, 1)
  | (p, a) :: rest, n =>
      let (m1, d1) := stripPrime p a n
      let (m2, d2) := factorByPrimes rest m1
      (m2, d1 * d2)

theorem pow_padicVal_dvd (p : Nat) (hp : 1 < p) :
    ∀ (n : Nat), 0 < n → p ^ padicVal p n ∣ n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold padicVal
    by_cases hmod : n % p = 0
    · have hcond : 1 < p ∧ 0 < n ∧ n % p = 0 := ⟨hp, hn, hmod⟩
      rw [dif_pos hcond]
      have hlt : n / p < n := Nat.div_lt_self hn hp
      have hpos : 0 < n / p := by
        have hge : p ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero hmod)
        exact Nat.div_pos hge (by omega)
      have hdvd := ih (n / p) hlt hpos
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      have hstep : p * p ^ padicVal p (n / p) ∣ p * (n / p) := Nat.mul_dvd_mul_left p hdvd
      rw [hmul] at hstep
      rw [Nat.pow_add, Nat.pow_one]
      exact hstep
    · have hcond : ¬ (1 < p ∧ 0 < n ∧ n % p = 0) := fun h => hmod h.2.2
      rw [dif_neg hcond]
      simp

theorem pow_le_dvd_of_pow_dvd (p r v n : Nat) (hrv : r ≤ v) (hdvd : p ^ v ∣ n) : p ^ r ∣ n :=
  Nat.dvd_trans (Nat.pow_dvd_pow p hrv) hdvd

theorem stripPrime_spec (p a n : Nat) (hp : IsPrime p) (hn : 0 < n) :
    (stripPrime p a n).1 * (stripPrime p a n).2 = n ∧
    (stripPrime p a n).2 ∣ p ^ a ∧
    0 < (stripPrime p a n).1 ∧
    padicVal p (stripPrime p a n).1 % (a + 1) = 0 ∧
    (∀ q : Nat, IsPrime q → q ≠ p → padicVal q (stripPrime p a n).1 = padicVal q n) := by
  unfold stripPrime
  dsimp only
  have hp1 : 1 < p := hp.1
  have hr_le_v : padicVal p n % (a + 1) ≤ padicVal p n := Nat.mod_le _ _
  have hr_le_a : padicVal p n % (a + 1) ≤ a := by
    have hlt := Nat.mod_lt (padicVal p n) (Nat.add_pos_right a Nat.one_pos)
    omega
  have hdvd : p ^ (padicVal p n % (a + 1)) ∣ n :=
    pow_le_dvd_of_pow_dvd p _ _ n hr_le_v (pow_padicVal_dvd p hp1 n hn)
  have hmul : (n / p ^ (padicVal p n % (a + 1))) * p ^ (padicVal p n % (a + 1)) = n :=
    Nat.div_mul_cancel hdvd
  have hpos : 0 < n / p ^ (padicVal p n % (a + 1)) := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.zero_mul] at hmul
    omega
  have hd_pos : 0 < p ^ (padicVal p n % (a + 1)) := Nat.pow_pos (by omega)
  have hval_p : padicVal p (n / p ^ (padicVal p n % (a + 1))) % (a + 1) = 0 := by
    have hadd := padicVal_mul p hp _ _ hpos hd_pos
    rw [hmul, padicVal_pow p hp] at hadd
    have hdivmod : (a + 1) * (padicVal p n / (a + 1)) + padicVal p n % (a + 1) = padicVal p n :=
      Nat.div_add_mod (padicVal p n) (a + 1)
    have hEq : padicVal p (n / p ^ (padicVal p n % (a + 1))) = (a + 1) * (padicVal p n / (a + 1)) := by
      omega
    rw [hEq]
    exact Nat.mul_mod_right (a + 1) (padicVal p n / (a + 1))
  have hval_q : ∀ q : Nat, IsPrime q → q ≠ p →
      padicVal q (n / p ^ (padicVal p n % (a + 1))) = padicVal q n := by
    intro q hq hqp
    have hadd := padicVal_mul q hq _ _ hpos hd_pos
    rw [hmul, padicVal_pow_ne q p hq hp hqp] at hadd
    omega
  exact ⟨hmul, Nat.pow_dvd_pow p hr_le_a, hpos, hval_p, hval_q⟩

def prodPrimePowers : List (Nat × Nat) → Nat
  | [] => 1
  | (p, a) :: rest => p ^ a * prodPrimePowers rest

theorem prodPrimePowers_pos :
    ∀ (pps : List (Nat × Nat)), (∀ pa ∈ pps, IsPrime pa.1) → 0 < prodPrimePowers pps
  | [], _ => Nat.one_pos
  | (p, a) :: rest, hpr => by
      have hp : IsPrime p := hpr (p, a) (by simp)
      have hrest := prodPrimePowers_pos rest (fun pa hpa => hpr pa (by simp [hpa]))
      unfold prodPrimePowers
      exact Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega)) hrest

/-- Predicate: m lies in the divisor-block base set B_M, i.e., v_p(m) ≡ 0 (mod a + 1) for all (p, a) ∈ pps. -/
def InBaseSet (pps : List (Nat × Nat)) (m : Nat) : Prop :=
  ∀ pa ∈ pps, padicVal pa.1 m % (pa.2 + 1) = 0

/-- Valid prime-power factorization list: every p is prime and primes are pairwise distinct. -/
def ValidPrimePowers (pps : List (Nat × Nat)) : Prop :=
  (∀ pa ∈ pps, IsPrime pa.1) ∧ (pps.map Prod.fst).Nodup

def validPrimePowersB (pps : List (Nat × Nat)) : Bool :=
  pps.all (fun pa => isPrimeB pa.1) && listNodupB (pps.map Prod.fst)

theorem validPrimePowersB_sound (pps : List (Nat × Nat)) (h : validPrimePowersB pps = true) :
    ValidPrimePowers pps := by
  unfold validPrimePowersB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun pa hpa => isPrimeB_sound pa.1 (h.1 pa hpa), (listNodupB_true_iff _).mp h.2⟩

/-- Existence of divisor-block factorization n = m * d with d | M, 0 < m, and m ∈ B_M. -/
theorem factorByPrimes_spec :
    ∀ (pps : List (Nat × Nat)),
      ValidPrimePowers pps →
      ∀ (n : Nat), 0 < n →
        (factorByPrimes pps n).1 * (factorByPrimes pps n).2 = n ∧
        (factorByPrimes pps n).2 ∣ prodPrimePowers pps ∧
        0 < (factorByPrimes pps n).1 ∧
        InBaseSet pps (factorByPrimes pps n).1 ∧
        (∀ q : Nat, IsPrime q → q ∉ pps.map Prod.fst → padicVal q (factorByPrimes pps n).1 = padicVal q n)
  | [], _, n, hn => by
      refine ⟨by simp [factorByPrimes], by simp [factorByPrimes, prodPrimePowers], hn, ?_, ?_⟩
      · intro pa hpa; simp at hpa
      · intro q _ _; simp [factorByPrimes]
  | (p, a) :: rest, hv, n, hn => by
      rcases hv with ⟨hpr, hnd⟩
      rw [List.map_cons, List.nodup_cons] at hnd
      have hp : IsPrime p := hpr (p, a) (by simp)
      have hv_rest : ValidPrimePowers rest := ⟨fun pa hpa => hpr pa (by simp [hpa]), hnd.2⟩
      have hs := stripPrime_spec p a n hp hn
      have ih := factorByPrimes_spec rest hv_rest (stripPrime p a n).1 hs.2.2.1
      unfold factorByPrimes prodPrimePowers
      dsimp only
      refine ⟨?_, Nat.mul_dvd_mul hs.2.1 ih.2.1, ih.2.2.1, ?_, ?_⟩
      · have h1 := hs.1
        have h2 := ih.1
        grind
      · intro pa hpa
        rcases List.mem_cons.mp hpa with rfl | hpa'
        · have hpres := ih.2.2.2.2 p hp hnd.1
          rw [hpres]
          exact hs.2.2.2.1
        · exact ih.2.2.2.1 pa hpa'
      · intro q hq hq_not
        rw [List.map_cons, List.mem_cons] at hq_not
        have hqp : q ≠ p := fun h => hq_not (Or.inl h)
        have hq_rest : q ∉ rest.map Prod.fst := fun h => hq_not (Or.inr h)
        rw [ih.2.2.2.2 q hq hq_rest, hs.2.2.2.2 q hq hqp]

/-- Reconstruct a divisor d | prodPrimePowers pps from its p-adic valuations. -/
def prodVal : List (Nat × Nat) → Nat → Nat
  | [], _ => 1
  | (p, _) :: rest, d => p ^ padicVal p d * prodVal rest d

theorem prodVal_eq_of_dvd :
    ∀ (pps : List (Nat × Nat)),
      ValidPrimePowers pps →
      ∀ (d : Nat), 0 < d → d ∣ prodPrimePowers pps → d = prodVal pps d
  | [], _, d, hd, hdvd => by
      unfold prodPrimePowers at hdvd
      unfold prodVal
      have hle : d ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
      omega
  | (p, a) :: rest, hv, d, hd, hdvd => by
      rcases hv with ⟨hpr, hnd⟩
      rw [List.map_cons, List.nodup_cons] at hnd
      have hp : IsPrime p := hpr (p, a) (by simp)
      have hv_rest : ValidPrimePowers rest := ⟨fun pa hpa => hpr pa (by simp [hpa]), hnd.2⟩
      have hpow_dvd : p ^ padicVal p d ∣ d := pow_padicVal_dvd p hp.1 d hd
      let d' := d / p ^ padicVal p d
      have hpow_pos : 0 < p ^ padicVal p d := Nat.pow_pos (by have := hp.1; omega)
      have hmul : p ^ padicVal p d * d' = d := Nat.mul_div_cancel' hpow_dvd
      have hd'_pos : 0 < d' := by
        apply Nat.pos_of_ne_zero
        intro hz; rw [hz, Nat.mul_zero] at hmul; omega
      have hndvd_p : ¬ (p ∣ d') := by
        intro hp_d'
        have hadd := padicVal_mul p hp (p ^ padicVal p d) d' hpow_pos hd'_pos
        rw [hmul, padicVal_pow p hp] at hadd
        have hpos_val : 0 < padicVal p d' := by
          rcases hp_d' with ⟨k, hk⟩
          have hk_pos : 0 < k := by
            apply Nat.pos_of_ne_zero
            intro hz; rw [hz, Nat.mul_zero] at hk; omega
          rw [hk, padicVal_mul_left p k hp.1 hk_pos]
          omega
        omega
      have hcop_p : Nat.Coprime p d' := by
        have hg_dvd_p : Nat.gcd p d' ∣ p := Nat.gcd_dvd_left p d'
        have hg_dvd_d' : Nat.gcd p d' ∣ d' := Nat.gcd_dvd_right p d'
        have hg_pos : 0 < Nat.gcd p d' := Nat.gcd_pos_of_pos_left d' (by have := hp.1; omega)
        have hg_le : Nat.gcd p d' ≤ p := Nat.le_of_dvd (by have := hp.1; omega) hg_dvd_p
        have hg_ne_p : Nat.gcd p d' ≠ p := fun heq => hndvd_p (heq ▸ hg_dvd_d')
        have hp_gt : 1 < p := hp.1
        rcases hg_dvd_p with ⟨k, hk⟩
        have hk_pos : 0 < k := by
          apply Nat.pos_of_ne_zero
          intro hz; rw [hz, Nat.mul_zero] at hk; omega
        have h1 : p ∣ Nat.gcd p d' * k := ⟨1, by omega⟩
        rcases hp.2 (Nat.gcd p d') k h1 with hpg | hpk
        · have := Nat.le_of_dvd hg_pos hpg
          exact absurd (by omega) hg_ne_p
        · have := Nat.le_of_dvd hk_pos hpk
          have hge : Nat.gcd p d' * p ≤ Nat.gcd p d' * k := Nat.mul_le_mul_left _ this
          unfold Nat.Coprime
          have : Nat.gcd p d' * p ≤ p := by omega
          by_cases hg1 : Nat.gcd p d' = 1
          · exact hg1
          · have : 2 * p ≤ Nat.gcd p d' * p := Nat.mul_le_mul_right p (by omega)
            omega
      have hcop_pow : Nat.Coprime (p ^ a) d' := Nat.Coprime.pow_left a hcop_p
      have hd'_dvd_prod : d' ∣ p ^ a * prodPrimePowers rest :=
        Nat.dvd_trans ⟨p ^ padicVal p d, by rw [Nat.mul_comm]; exact hmul.symm⟩ hdvd
      have hd'_dvd_rest : d' ∣ prodPrimePowers rest := by
        have hcop_symm : Nat.Coprime d' (p ^ a) := hcop_pow.symm
        exact hcop_symm.dvd_of_dvd_mul_left hd'_dvd_prod
      have ih := prodVal_eq_of_dvd rest hv_rest d' hd'_pos hd'_dvd_rest
      have hprodVal_eq : ∀ (rs : List (Nat × Nat)),
          (∀ pa ∈ rs, IsPrime pa.1) → p ∉ rs.map Prod.fst →
          prodVal rs d' = prodVal rs d := by
        intro rs
        induction rs with
        | nil => intro _ _; rfl
        | cons qa qs ihrs =>
            intro hpr_rs hp_not
            rw [List.map_cons, List.mem_cons] at hp_not
            have hq : IsPrime qa.1 := hpr_rs qa (by simp)
            have hqp : qa.1 ≠ p := fun h => hp_not (Or.inl h.symm)
            have hval_eq : padicVal qa.1 d' = padicVal qa.1 d := by
              have hadd := padicVal_mul qa.1 hq (p ^ padicVal p d) d' hpow_pos hd'_pos
              rw [hmul, padicVal_pow_ne qa.1 p hq hp hqp] at hadd
              omega
            unfold prodVal
            rw [hval_eq, ihrs (fun pa hpa => hpr_rs pa (by simp [hpa])) (fun h => hp_not (Or.inr h))]
      unfold prodVal
      rw [← hprodVal_eq rest (fun pa hpa => hpr pa (by simp [hpa])) hnd.1, ← ih, hmul]

theorem padicVal_prodPrimePowers_mem :
    ∀ (pps : List (Nat × Nat)),
      ValidPrimePowers pps →
      ∀ (p a : Nat), (p, a) ∈ pps → padicVal p (prodPrimePowers pps) = a
  | [], _, _, _, hmem => by simp at hmem
  | (q, b) :: rest, hv, p, a, hmem => by
      rcases hv with ⟨hpr, hnd⟩
      rw [List.map_cons, List.nodup_cons] at hnd
      have hq : IsPrime q := hpr (q, b) (by simp)
      have hv_rest : ValidPrimePowers rest := ⟨fun pa hpa => hpr pa (by simp [hpa]), hnd.2⟩
      have hqb_pos : 0 < q ^ b := Nat.pow_pos (by have := hq.1; omega)
      have hrest_pos : 0 < prodPrimePowers rest := prodPrimePowers_pos rest hv_rest.1
      unfold prodPrimePowers
      rcases List.mem_cons.mp hmem with hhead | htail
      · injection hhead with hqp hab
        subst hqp; subst hab
        rw [padicVal_mul p hq _ _ hqb_pos hrest_pos, padicVal_pow p hq a]
        have hzero : ∀ (rs : List (Nat × Nat)),
            (∀ pa ∈ rs, IsPrime pa.1) → p ∉ rs.map Prod.fst →
            padicVal p (prodPrimePowers rs) = 0 := by
          intro rs
          induction rs with
          | nil =>
              intro _ _
              unfold prodPrimePowers
              apply padicVal_eq_zero_of_not_dvd
              intro h; have := Nat.le_of_dvd Nat.one_pos h; have := hq.1; omega
          | cons rc rrest ihz =>
              intro hpr_rs hp_not
              rw [List.map_cons, List.mem_cons] at hp_not
              have hrc : IsPrime rc.1 := hpr_rs rc (by simp)
              have hne : p ≠ rc.1 := fun h => hp_not (Or.inl h)
              unfold prodPrimePowers
              rw [padicVal_mul p hq _ _ (Nat.pow_pos (by have := hrc.1; omega))
                    (prodPrimePowers_pos rrest (fun pa hpa => hpr_rs pa (by simp [hpa]))),
                  padicVal_pow_ne p rc.1 hq hrc hne rc.2,
                  ihz (fun pa hpa => hpr_rs pa (by simp [hpa])) (fun h => hp_not (Or.inr h))]
        rw [hzero rest hv_rest.1 hnd.1, Nat.add_zero]
      · have hp : IsPrime p := hpr (p, a) (by simp [htail])
        have hpq : p ≠ q := by
          intro heq
          subst heq
          exact hnd.1 (List.mem_map.mpr ⟨(p, a), htail, rfl⟩)
        rw [padicVal_mul p hp _ _ hqb_pos hrest_pos,
            padicVal_pow_ne p q hp hq hpq b,
            padicVal_prodPrimePowers_mem rest hv_rest p a htail]
        omega

/-- Uniqueness of divisor-block decomposition (guarantees pairwise disjointness of blocks m · P(t)). -/
theorem divisor_block_unique (pps : List (Nat × Nat)) (hv : ValidPrimePowers pps)
    (m1 d1 m2 d2 : Nat)
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hdvd1 : d1 ∣ prodPrimePowers pps) (hdvd2 : d2 ∣ prodPrimePowers pps)
    (hb1 : InBaseSet pps m1) (hb2 : InBaseSet pps m2)
    (heq : m1 * d1 = m2 * d2) :
    m1 = m2 ∧ d1 = d2 := by
  have hM_pos : 0 < prodPrimePowers pps := prodPrimePowers_pos pps hv.1
  have hval_eq : ∀ pa ∈ pps, padicVal pa.1 d1 = padicVal pa.1 d2 := by
    intro pa hpa
    have hp : IsPrime pa.1 := hv.1 pa hpa
    have h1 := padicVal_mul pa.1 hp m1 d1 hm1 hd1
    have h2 := padicVal_mul pa.1 hp m2 d2 hm2 hd2
    have hMval := padicVal_prodPrimePowers_mem pps hv pa.1 pa.2 hpa
    have hle1 : padicVal pa.1 d1 ≤ pa.2 := by
      rw [← hMval]; exact padicVal_le_of_dvd pa.1 d1 _ hp hd1 hM_pos hdvd1
    have hle2 : padicVal pa.1 d2 ≤ pa.2 := by
      rw [← hMval]; exact padicVal_le_of_dvd pa.1 d2 _ hp hd2 hM_pos hdvd2
    have hm1_mod : padicVal pa.1 m1 % (pa.2 + 1) = 0 := hb1 pa hpa
    have hm2_mod : padicVal pa.1 m2 % (pa.2 + 1) = 0 := hb2 pa hpa
    have hsum : padicVal pa.1 m1 + padicVal pa.1 d1 = padicVal pa.1 m2 + padicVal pa.1 d2 := by
      rw [← h1, ← h2, heq]
    have hL : (padicVal pa.1 m1 + padicVal pa.1 d1) % (pa.2 + 1) = padicVal pa.1 d1 := by
      rw [Nat.add_mod, hm1_mod, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    have hR : (padicVal pa.1 m2 + padicVal pa.1 d2) % (pa.2 + 1) = padicVal pa.1 d2 := by
      rw [Nat.add_mod, hm2_mod, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    have hmod_eq : (padicVal pa.1 m1 + padicVal pa.1 d1) % (pa.2 + 1) =
        (padicVal pa.1 m2 + padicVal pa.1 d2) % (pa.2 + 1) := congrArg (· % (pa.2 + 1)) hsum
    rw [hL, hR] at hmod_eq
    exact hmod_eq
  have hprod_eq : ∀ (rs : List (Nat × Nat)),
      (∀ pa ∈ rs, padicVal pa.1 d1 = padicVal pa.1 d2) → prodVal rs d1 = prodVal rs d2 := by
    intro rs
    induction rs with
    | nil => intro _; rfl
    | cons pa rest ihrs =>
        intro h
        unfold prodVal
        rw [h pa (by simp), ihrs (fun x hx => h x (by simp [hx]))]
  have hd_eq : d1 = d2 := by
    rw [prodVal_eq_of_dvd pps hv d1 hd1 hdvd1,
        prodVal_eq_of_dvd pps hv d2 hd2 hdvd2,
        hprod_eq pps hval_eq]
  subst hd_eq
  exact ⟨Nat.eq_of_mul_eq_mul_right hd1 heq, rfl⟩

/-- Structurally recursive binary-halving check that every divisor d ∈ [lo, hi] of M lies in divs. -/
def allDivsTree (M : Nat) (divs : List Nat) : Nat → Nat → Nat → Bool
  | 0, lo, hi =>
      if hi < lo then true
      else if lo == hi then (lo == 0) || (M % lo != 0) || divs.contains lo
      else false
  | fuel + 1, lo, hi =>
      if hi < lo then true
      else if lo == hi then (lo == 0) || (M % lo != 0) || divs.contains lo
      else
        let mid := (lo + hi) / 2
        allDivsTree M divs fuel lo mid && allDivsTree M divs fuel (mid + 1) hi

theorem allDivsTree_sound (M : Nat) (divs : List Nat) :
    ∀ (fuel lo hi d : Nat), allDivsTree M divs fuel lo hi = true →
      0 < d → lo ≤ d → d ≤ hi → d ∣ M → d ∈ divs
  | 0, lo, hi, d, h, hd_pos, hlo, hhi, hdvd => by
      unfold allDivsTree at h
      have hnotlt : ¬ (hi < lo) := by omega
      simp only [hnotlt, ↓reduceIte] at h
      by_cases hEq : lo = hi
      · have hbeq : (lo == hi) = true := beq_iff_eq.mpr hEq
        simp only [hbeq, ↓reduceIte, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
          List.contains_eq_mem, decide_eq_true_eq] at h
        have hd_eq : d = lo := by omega
        subst hd_eq
        rcases h with (hd0 | hmod) | hmem
        · omega
        · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hmod
        · exact hmem
      · have hbeq : (lo == hi) = false := beq_false_of_ne hEq
        simp [hbeq] at h
  | fuel + 1, lo, hi, d, h, hd_pos, hlo, hhi, hdvd => by
      unfold allDivsTree at h
      have hnotlt : ¬ (hi < lo) := by omega
      simp only [hnotlt, ↓reduceIte] at h
      by_cases hEq : lo = hi
      · have hbeq : (lo == hi) = true := beq_iff_eq.mpr hEq
        simp only [hbeq, ↓reduceIte, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
          List.contains_eq_mem, decide_eq_true_eq] at h
        have hd_eq : d = lo := by omega
        subst hd_eq
        rcases h with (hd0 | hmod) | hmem
        · omega
        · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hmod
        · exact hmem
      · have hbeq : (lo == hi) = false := beq_false_of_ne hEq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
        let mid := (lo + hi) / 2
        by_cases hdm : d ≤ mid
        · exact allDivsTree_sound M divs fuel lo mid d h.1 hd_pos hlo hdm hdvd
        · exact allDivsTree_sound M divs fuel (mid + 1) hi d h.2 hd_pos (by omega) hhi hdvd

def checkDivsComplete (M : Nat) (divs : List Nat) : Bool :=
  (0 < M) &&
  listNodupB divs &&
  divs.all (fun d => (0 < d) && (M % d == 0)) &&
  allDivsTree M divs 16 1 M

theorem checkDivsComplete_sound (M : Nat) (divs : List Nat) (h : checkDivsComplete M divs = true) :
    ∀ d : Nat, d ∈ divs ↔ 0 < d ∧ d ∣ M := by
  unfold checkDivsComplete at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hM, _hnd⟩, hall⟩, hcomp⟩
  intro d
  constructor
  · intro hmem
    have hp := hall d hmem
    exact ⟨hp.1, Nat.dvd_of_mod_eq_zero hp.2⟩
  · intro ⟨hd_pos, hdvd⟩
    have hle : d ≤ M := Nat.le_of_dvd hM hdvd
    exact allDivsTree_sound M divs 16 1 M d hcomp hd_pos (by omega) hle hdvd

/-! ## Tight Witness Verification Helper -/

/-- Recursive subset-sum avoidance checker (recursion depth = xs.length, <= 9). -/
def noSubsetSum (M target : Nat) : Nat → Nat → List Nat → Bool
  | cnt, acc, [] => !(2 ≤ cnt) || (target != acc)
  | cnt, acc, x :: xs =>
      noSubsetSum M target (cnt + 1) (acc + M / x) xs &&
      noSubsetSum M target cnt acc xs

theorem noSubsetSum_sound (M target : Nat) (p : Nat → Bool) :
    ∀ (xs : List Nat) (cnt acc : Nat),
      noSubsetSum M target cnt acc xs = true →
      2 ≤ cnt + (xs.filter p).length →
      target ≠ acc + sumQuot M (xs.filter p)
  | [], cnt, acc, h, hlen => by
      unfold noSubsetSum at h
      simp only [List.filter_nil, List.length_nil, Nat.add_zero, sumQuot] at hlen ⊢
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne, ne_eq] at h
      rcases h with hlt | hneq
      · exact absurd hlen hlt
      · exact hneq
  | x :: xs, cnt, acc, h, hlen => by
      unfold noSubsetSum at h
      simp only [Bool.and_eq_true] at h
      cases hp : p x
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
        exact noSubsetSum_sound M target p xs cnt acc h.2 hlen
      · simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons, sumQuot] at hlen ⊢
        have ih := noSubsetSum_sound M target p xs (cnt + 1) (acc + M / x) h.1 (by omega)
        intro heq
        apply ih
        omega

theorem sumQuot_perm_eq (M : Nat) :
    ∀ (xs ys : List Nat), xs.Nodup → ys.Nodup → (∀ z, z ∈ xs ↔ z ∈ ys) →
      sumQuot M xs = sumQuot M ys
  | [], ys, _, _, hiff => by
      cases ys with
      | nil => rfl
      | cons y _ => exact absurd ((hiff y).mpr (by simp)) (by simp)
  | x :: xs, ys, hndX, hndY, hiff => by
      rw [List.nodup_cons] at hndX
      have hxY : x ∈ ys := (hiff x).mp (by simp)
      have hndY' : (ys.erase x).Nodup := List.Nodup.erase x hndY
      have hiff' : ∀ z, z ∈ xs ↔ z ∈ ys.erase x := by
        intro z
        by_cases hzx : z = x
        · subst hzx
          constructor
          · intro h; exact absurd h hndX.1
          · intro h; exact absurd h (List.Nodup.not_mem_erase hndY)
        · rw [List.mem_erase_of_ne hzx]
          constructor
          · intro h; exact (hiff z).mp (by simp [h])
          · intro h
            rcases List.mem_cons.mp ((hiff z).mpr h) with rfl | hz
            · exact absurd rfl hzx
            · exact hz
      have ih := sumQuot_perm_eq M xs (ys.erase x) hndX.2 hndY' hiff'
      have hsum_erase : ∀ (l : List Nat), x ∈ l → sumQuot M l = M / x + sumQuot M (l.erase x) := by
        intro l
        induction l with
        | nil => intro h; simp at h
        | cons u us ihl =>
            intro hu
            by_cases hux : u = x
            · subst hux
              simp [List.erase_cons_head, sumQuot]
            · have hneB : (u == x) = false := beq_false_of_ne hux
              have hmem : x ∈ us := by
                rcases List.mem_cons.mp hu with rfl | h
                · exact absurd rfl hux
                · exact h
              simp only [List.erase_cons, hneB, Bool.false_eq_true, ↓reduceIte, sumQuot]
              have := ihl hmem
              omega
      rw [hsum_erase ys hxY, sumQuot, ih]

theorem length_perm_eq :
    ∀ (xs ys : List Nat), xs.Nodup → ys.Nodup → (∀ z, z ∈ xs ↔ z ∈ ys) →
      xs.length = ys.length
  | [], ys, _, _, hiff => by
      cases ys with
      | nil => rfl
      | cons y _ => exact absurd ((hiff y).mpr (by simp)) (by simp)
  | x :: xs, ys, hndX, hndY, hiff => by
      rw [List.nodup_cons] at hndX
      have hxY : x ∈ ys := (hiff x).mp (by simp)
      have hndY' : (ys.erase x).Nodup := List.Nodup.erase x hndY
      have hiff' : ∀ z, z ∈ xs ↔ z ∈ ys.erase x := by
        intro z
        by_cases hzx : z = x
        · subst hzx
          constructor
          · intro h; exact absurd h hndX.1
          · intro h; exact absurd h (List.Nodup.not_mem_erase hndY)
        · rw [List.mem_erase_of_ne hzx]
          constructor
          · intro h; exact (hiff z).mp (by simp [h])
          · intro h
            rcases List.mem_cons.mp ((hiff z).mpr h) with rfl | hz
            · exact absurd rfl hzx
            · exact hz
      have ih := length_perm_eq xs (ys.erase x) hndX.2 hndY' hiff'
      have hlen : (ys.erase x).length + 1 = ys.length := by
        have := List.length_erase_of_mem hxY
        have hpos : 0 < ys.length := List.length_pos_of_mem hxY
        omega
      simp only [List.length_cons]
      omega

def checkWitnessUFF (M : Nat) (W : List Nat) : Bool :=
  (0 < M) &&
  listNodupB W &&
  W.all (fun x => (0 < x) && (M % x == 0)) &&
  W.all (fun a => noSubsetSum M (M / a) 0 0 (W.erase a))

theorem checkWitnessUFF_sound (M : Nat) (W : List Nat) (h : checkWitnessUFF M W = true) :
    UnitFractionFree W ∧ W.Nodup := by
  unfold checkWitnessUFF at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hM, hndB⟩, hdivW⟩, hnoRel⟩
  have hndW : W.Nodup := (listNodupB_true_iff W).mp hndB
  refine ⟨⟨fun x hx => (hdivW x hx).1, ?_⟩, hndW⟩
  intro a ha bs hndBs hlenBs hbs ha_not ha_pos hbs_pos heqv
  let sub := (W.erase a).filter (fun z => bs.contains z)
  have hndSub : sub.Nodup := nodup_filter _ (W.erase a) (List.Nodup.erase a hndW)
  have hiff : ∀ z, z ∈ bs ↔ z ∈ sub := by
    intro z
    simp only [sub, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq]
    constructor
    · intro hz
      have hza : z ≠ a := fun h => ha_not (h ▸ hz)
      exact ⟨(List.mem_erase_of_ne hza).mpr (hbs z hz), hz⟩
    · intro hz; exact hz.2
  have hlenEq : bs.length = sub.length := length_perm_eq bs sub hndBs hndSub hiff
  have hsumEq : sumQuot M bs = sumQuot M sub := sumQuot_perm_eq M bs sub hndBs hndSub hiff
  have hneq : M / a ≠ sumQuot M sub := by
    have hlen_sub : 2 ≤ 0 + ((W.erase a).filter (fun z => bs.contains z)).length := by
      change 2 ≤ 0 + sub.length
      omega
    have hns := noSubsetSum_sound M (M / a) (fun z => bs.contains z) (W.erase a) 0 0 (hnoRel a ha) hlen_sub
    simpa [Nat.zero_add, sub] using hns
  have hsu := sumUnits_eq_sumQuot_div_M M hM bs hbs_pos (fun b hb => (hdivW b (hbs b hb)).2)
  have ha_mul : a * (M / a) = M := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hdivW a ha).2)
  unfold PosRat.eqv PosRat.unit at heqv
  unfold PosRat.eqv at hsu
  dsimp only at heqv hsu
  have hmul : (M / a) * (sumUnits bs hbs_pos).den = sumQuot M bs * (sumUnits bs hbs_pos).den := by
    have h1 : (sumUnits bs hbs_pos).num * a = (sumUnits bs hbs_pos).den := by omega
    have h2 : (sumUnits bs hbs_pos).num * M = sumQuot M bs * (sumUnits bs hbs_pos).den := hsu
    have h3 : (M / a) * ((sumUnits bs hbs_pos).num * a) = (sumUnits bs hbs_pos).num * M := by grind
    rw [h1, h2] at h3
    exact h3
  have hEq : M / a = sumQuot M bs :=
    Nat.eq_of_mul_eq_mul_right (sumUnits bs hbs_pos).den_pos hmul
  rw [hsumEq] at hEq
  exact hneq hEq

/-! ## Rational Asymptotic Density Computation -/

def prefixDivs (divs : List Nat) (d : Nat) : List Nat :=
  divs.filter (fun x => x ≤ d)

/-- Exact base density c_M = ∏_{(p, a) ∈ pps} [p^a (p - 1) / (p^(a+1) - 1)] derived directly from primePowers. -/
def baseDensity : List (Nat × Nat) → PosRat
  | [] => ⟨1, 1, by decide⟩
  | (p, a) :: rest =>
      if h : 1 < p then
        have hden : 0 < p ^ (a + 1) - 1 := by
          have h1 : 1 < p ^ (a + 1) := by
            calc 1 < p := h
              _ = p ^ 1 := (Nat.pow_one p).symm
              _ ≤ p ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        PosRat.mul ⟨p ^ a * (p - 1), p ^ (a + 1) - 1, hden⟩ (baseDensity rest)
      else
        baseDensity rest

def weightedRecipDiffSum : List (Nat × Nat) → PosRat
  | [] => PosRat.zero
  | [(d, u)] =>
      if h : 0 < d then ⟨u, d, h⟩ else PosRat.zero
  | (d1, u1) :: (d2, u2) :: rest =>
      let term :=
        if h : 0 < d1 ∧ 0 < d2 ∧ d1 ≤ d2 then
          ⟨u1 * (d2 - d1), d1 * d2, Nat.mul_pos h.1 h.2.1⟩
        else
          PosRat.zero
      PosRat.add term (weightedRecipDiffSum ((d2, u2) :: rest))

/-! ## Modulus M = 12 -/

def primePowers12 : List (Nat × Nat) := [(2, 2), (3, 1)]
def divs12 : List Nat := [1, 2, 3, 4, 6, 12]

def profile12 (d : Nat) : Nat :=
  match d with
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 6 => 4
  | 12 => 4
  | _ => 4

def profileList12 : List (Nat × Nat) := divs12.map (fun d => (d, profile12 d))

theorem divs12_complete (d : Nat) : d ∈ divs12 ↔ 0 < d ∧ d ∣ 12 :=
  checkDivsComplete_sound 12 divs12 (by decide) d

theorem divisor_block_decomp_M12 (n : Nat) (hn : 0 < n) :
    (factorByPrimes primePowers12 n).1 * (factorByPrimes primePowers12 n).2 = n ∧
    (factorByPrimes primePowers12 n).2 ∣ 12 ∧
    0 < (factorByPrimes primePowers12 n).1 ∧
    InBaseSet primePowers12 (factorByPrimes primePowers12 n).1 := by
  have hv : ValidPrimePowers primePowers12 := validPrimePowersB_sound primePowers12 (by decide)
  have h := factorByPrimes_spec primePowers12 hv n hn
  have hprod : prodPrimePowers primePowers12 = 12 := by decide
  rw [hprod] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem divisor_block_unique_M12 (m1 d1 m2 d2 : Nat)
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hdvd1 : d1 ∣ 12) (hdvd2 : d2 ∣ 12)
    (hb1 : InBaseSet primePowers12 m1) (hb2 : InBaseSet primePowers12 m2)
    (heq : m1 * d1 = m2 * d2) : m1 = m2 ∧ d1 = d2 := by
  have hv : ValidPrimePowers primePowers12 := validPrimePowersB_sound primePowers12 (by decide)
  have hprod : prodPrimePowers primePowers12 = 12 := by decide
  rw [← hprod] at hdvd1 hdvd2
  exact divisor_block_unique primePowers12 hv m1 d1 m2 d2 hm1 hm2 hd1 hd2 hdvd1 hdvd2 hb1 hb2 heq

def cert_M12_d1 : ProofCert :=
  .triv

theorem cert_M12_d1_ok : checkCert 12 (prefixDivs divs12 1) [] (some 1) cert_M12_d1 = true := by
  decide

theorem bound_M12_d1 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs12 1) :
    S.length ≤ 1 := by
  have hU : (prefixDivs divs12 1).Nodup := by decide
  have h1 := length_le_countP_of_subset S (prefixDivs divs12 1) hnd hsub
  have h2 := checkCert_sound 12 S huff cert_M12_d1 (prefixDivs divs12 1) [] (some 1) hU (by simp) cert_M12_d1_ok
  exact Nat.le_trans h1 h2

def cert_M12_d2 : ProofCert :=
  .triv

theorem cert_M12_d2_ok : checkCert 12 (prefixDivs divs12 2) [] (some 2) cert_M12_d2 = true := by
  decide

theorem bound_M12_d2 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs12 2) :
    S.length ≤ 2 := by
  have hU : (prefixDivs divs12 2).Nodup := by decide
  have h1 := length_le_countP_of_subset S (prefixDivs divs12 2) hnd hsub
  have h2 := checkCert_sound 12 S huff cert_M12_d2 (prefixDivs divs12 2) [] (some 2) hU (by simp) cert_M12_d2_ok
  exact Nat.le_trans h1 h2

def cert_M12_d3 : ProofCert :=
  .triv

theorem cert_M12_d3_ok : checkCert 12 (prefixDivs divs12 3) [] (some 3) cert_M12_d3 = true := by
  decide

theorem bound_M12_d3 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs12 3) :
    S.length ≤ 3 := by
  have hU : (prefixDivs divs12 3).Nodup := by decide
  have h1 := length_le_countP_of_subset S (prefixDivs divs12 3) hnd hsub
  have h2 := checkCert_sound 12 S huff cert_M12_d3 (prefixDivs divs12 3) [] (some 3) hU (by simp) cert_M12_d3_ok
  exact Nat.le_trans h1 h2

def cert_M12_d12 : ProofCert :=
  (.branch 3 (.pack [(2, [3, 6]), (3, [4, 12])]) (.pack [(4, [6, 12])]))

theorem cert_M12_d12_ok : checkCert 12 (prefixDivs divs12 12) [] (some 4) cert_M12_d12 = true := by
  decide

theorem bound_M12_d12 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs12 12) :
    S.length ≤ 4 := by
  have hU : (prefixDivs divs12 12).Nodup := by decide
  have h1 := length_le_countP_of_subset S (prefixDivs divs12 12) hnd hsub
  have h2 := checkCert_sound 12 S huff cert_M12_d12 (prefixDivs divs12 12) [] (some 4) hU (by simp) cert_M12_d12_ok
  exact Nat.le_trans h1 h2

theorem prefix_profile_bound_M12 (d : Nat) (hd : d ∈ divs12)
    (S : List Nat) (huff : UnitFractionFree S) (hnd : S.Nodup)
    (hsub : ∀ x ∈ S, x ∈ prefixDivs divs12 d) :
    S.length ≤ profile12 d := by
  unfold divs12 at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound_M12_d1 S huff hnd hsub
  · exact bound_M12_d2 S huff hnd hsub
  · exact bound_M12_d3 S huff hnd hsub
  · exact bound_M12_d12 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M12_d12 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M12_d12 S huff hnd hsub

def witnessM12 : List Nat := [1, 2, 3, 4]

theorem witness_M12_valid :
    UnitFractionFree witnessM12 ∧ witnessM12.Nodup ∧ witnessM12.length = 4 ∧
    (∀ x ∈ witnessM12, x ∈ divs12) := by
  have hw := checkWitnessUFF_sound 12 witnessM12 (by decide)
  exact ⟨hw.1, hw.2, by decide, by decide⟩

def cM12 : PosRat := baseDensity primePowers12
theorem cM12_eq : PosRat.eqv cM12 ⟨3, 7, by decide⟩ := by
  unfold PosRat.eqv cM12 primePowers12
  decide

theorem density_norm_M12 :
    PosRat.eqv (PosRat.mul cM12 (weightedRecipDiffSum (divs12.map (fun d => (d, (prefixDivs divs12 d).length))))) ⟨1, 1, by decide⟩ := by
  unfold PosRat.eqv cM12 primePowers12 divs12
  decide

def densityM12 : PosRat := PosRat.mul cM12 (weightedRecipDiffSum profileList12)
theorem density_bound_M12 : PosRat.eqv densityM12 ⟨25, 28, by decide⟩ := by
  unfold PosRat.eqv densityM12 cM12 primePowers12 profileList12 divs12
  decide

/-! ## Modulus M = 60 -/

def primePowers60 : List (Nat × Nat) := [(2, 2), (3, 1), (5, 1)]
def divs60 : List Nat := [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60]

def profile60 (d : Nat) : Nat :=
  match d with
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 5
  | 10 => 6
  | 12 => 6
  | 15 => 6
  | 20 => 6
  | 30 => 7
  | 60 => 7
  | _ => 7

def profileList60 : List (Nat × Nat) := divs60.map (fun d => (d, profile60 d))

theorem divs60_complete (d : Nat) : d ∈ divs60 ↔ 0 < d ∧ d ∣ 60 :=
  checkDivsComplete_sound 60 divs60 (by decide) d

theorem divisor_block_decomp_M60 (n : Nat) (hn : 0 < n) :
    (factorByPrimes primePowers60 n).1 * (factorByPrimes primePowers60 n).2 = n ∧
    (factorByPrimes primePowers60 n).2 ∣ 60 ∧
    0 < (factorByPrimes primePowers60 n).1 ∧
    InBaseSet primePowers60 (factorByPrimes primePowers60 n).1 := by
  have hv : ValidPrimePowers primePowers60 := validPrimePowersB_sound primePowers60 (by decide)
  have h := factorByPrimes_spec primePowers60 hv n hn
  have hprod : prodPrimePowers primePowers60 = 60 := by decide
  rw [hprod] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem divisor_block_unique_M60 (m1 d1 m2 d2 : Nat)
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hdvd1 : d1 ∣ 60) (hdvd2 : d2 ∣ 60)
    (hb1 : InBaseSet primePowers60 m1) (hb2 : InBaseSet primePowers60 m2)
    (heq : m1 * d1 = m2 * d2) : m1 = m2 ∧ d1 = d2 := by
  have hv : ValidPrimePowers primePowers60 := validPrimePowersB_sound primePowers60 (by decide)
  have hprod : prodPrimePowers primePowers60 = 60 := by decide
  rw [← hprod] at hdvd1 hdvd2
  exact divisor_block_unique primePowers60 hv m1 d1 m2 d2 hm1 hm2 hd1 hd2 hdvd1 hdvd2 hb1 hb2 heq

def cert_M60_d1 : ProofCert :=
  .triv

theorem cert_M60_d1_ok : checkCert 60 (prefixDivs divs60 1) [] (some 1) cert_M60_d1 = true := by
  decide

theorem bound_M60_d1 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs60 1) :
    S.length ≤ 1 := by
  have hU : (prefixDivs divs60 1).Nodup := by decide
  have h1 := length_le_countP_of_subset S (prefixDivs divs60 1) hnd hsub
  have h2 := checkCert_sound 60 S huff cert_M60_d1 (prefixDivs divs60 1) [] (some 1) hU (by simp) cert_M60_d1_ok
  exact Nat.le_trans h1 h2

def cert_M60_d2 : ProofCert :=
  .triv

theorem cert_M60_d2_ok : checkCert 60 (prefixDivs divs60 2) [] (some 2) cert_M60_d2 = true := by
  decide

theorem bound_M60_d2 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs60 2) :
    S.length ≤ 2 := by
  have hU : (prefixDivs divs60 2).Nodup := by decide
  have h1 := length_le_countP_of_subset S (prefixDivs divs60 2) hnd hsub
  have h2 := checkCert_sound 60 S huff cert_M60_d2 (prefixDivs divs60 2) [] (some 2) hU (by simp) cert_M60_d2_ok
  exact Nat.le_trans h1 h2

def cert_M60_d3 : ProofCert :=
  .triv

theorem cert_M60_d3_ok : checkCert 60 (prefixDivs divs60 3) [] (some 3) cert_M60_d3 = true := by
  decide

theorem bound_M60_d3 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs60 3) :
    S.length ≤ 3 := by
  have hU : (prefixDivs divs60 3).Nodup := by decide
  have h1 := length_le_countP_of_subset S (prefixDivs divs60 3) hnd hsub
  have h2 := checkCert_sound 60 S huff cert_M60_d3 (prefixDivs divs60 3) [] (some 3) hU (by simp) cert_M60_d3_ok
  exact Nat.le_trans h1 h2

def cert_M60_d4 : ProofCert :=
  .triv

theorem cert_M60_d4_ok : checkCert 60 (prefixDivs divs60 4) [] (some 4) cert_M60_d4 = true := by
  decide

theorem bound_M60_d4 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs60 4) :
    S.length ≤ 4 := by
  have hU : (prefixDivs divs60 4).Nodup := by decide
  have h1 := length_le_countP_of_subset S (prefixDivs divs60 4) hnd hsub
  have h2 := checkCert_sound 60 S huff cert_M60_d4 (prefixDivs divs60 4) [] (some 4) hU (by simp) cert_M60_d4_ok
  exact Nat.le_trans h1 h2

def cert_M60_d6 : ProofCert :=
  (.pack [(2, [3, 6])])

theorem cert_M60_d6_ok : checkCert 60 (prefixDivs divs60 6) [] (some 5) cert_M60_d6 = true := by
  decide

theorem bound_M60_d6 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs60 6) :
    S.length ≤ 5 := by
  have hU : (prefixDivs divs60 6).Nodup := by decide
  have h1 := length_le_countP_of_subset S (prefixDivs divs60 6) hnd hsub
  have h2 := checkCert_sound 60 S huff cert_M60_d6 (prefixDivs divs60 6) [] (some 5) hU (by simp) cert_M60_d6_ok
  exact Nat.le_trans h1 h2

def cert_M60_d20 : ProofCert :=
  (.branch 12 (.branch 4 (.pack [(3, [4, 12]), (4, [6, 12]), (4, [10, 12, 15]), (4, [5, 20])]) (.branch 3 (.branch 2 (.pack [(2, [3, 6]), (2, [3, 10, 15]), (3, [5, 12, 20])]) (.pack [(3, [5, 12, 20]), (6, [10, 15])])) (.branch 15 (.pack [(6, [10, 15]), (5, [12, 15, 20])]) (.pack [(2, [5, 6, 12, 20])])))) (.branch 6 (.pack [(2, [3, 6]), (6, [10, 15]), (4, [5, 20])]) (.pack [(4, [5, 20]), (2, [3, 10, 15])])))

theorem cert_M60_d20_ok : checkCert 60 (prefixDivs divs60 20) [] (some 6) cert_M60_d20 = true := by
  decide

theorem bound_M60_d20 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs60 20) :
    S.length ≤ 6 := by
  have hU : (prefixDivs divs60 20).Nodup := by decide
  have h1 := length_le_countP_of_subset S (prefixDivs divs60 20) hnd hsub
  have h2 := checkCert_sound 60 S huff cert_M60_d20 (prefixDivs divs60 20) [] (some 6) hU (by simp) cert_M60_d20_ok
  exact Nat.le_trans h1 h2

def cert_M60_d60 : ProofCert :=
  (.branch 20 (.branch 60 (.branch 15 (.contra 15 [20, 60]) (.branch 30 (.contra 20 [30, 60]) (.branch 12 (.pack [(10, [12, 60]), (4, [5, 20]), (2, [3, 6])]) (.pack [(4, [5, 20]), (6, [10, 20, 60])])))) (.branch 12 (.branch 30 (.contra 12 [20, 30]) (.branch 4 (.pack [(3, [4, 12]), (4, [5, 20]), (4, [6, 12]), (4, [10, 12, 15])]) (.pack [(3, [5, 12, 20]), (6, [10, 15])]))) (.pack [(4, [5, 20]), (2, [3, 6]), (10, [15, 30])]))) (.branch 15 (.branch 10 (.pack [(6, [10, 15]), (10, [15, 30]), (2, [3, 10, 15]), (10, [12, 60])]) (.branch 60 (.pack [(12, [15, 60]), (3, [4, 15, 60]), (5, [6, 30])]) (.pack [(5, [6, 30]), (3, [4, 12])]))) (.branch 12 (.branch 4 (.pack [(4, [6, 12]), (3, [4, 12]), (10, [12, 60])]) (.pack [(10, [12, 60]), (2, [3, 6])])) (.pack [(2, [3, 6]), (4, [5, 30, 60])]))))

theorem cert_M60_d60_ok : checkCert 60 (prefixDivs divs60 60) [] (some 7) cert_M60_d60 = true := by
  decide

theorem bound_M60_d60 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs60 60) :
    S.length ≤ 7 := by
  have hU : (prefixDivs divs60 60).Nodup := by decide
  have h1 := length_le_countP_of_subset S (prefixDivs divs60 60) hnd hsub
  have h2 := checkCert_sound 60 S huff cert_M60_d60 (prefixDivs divs60 60) [] (some 7) hU (by simp) cert_M60_d60_ok
  exact Nat.le_trans h1 h2

theorem prefix_profile_bound_M60 (d : Nat) (hd : d ∈ divs60)
    (S : List Nat) (huff : UnitFractionFree S) (hnd : S.Nodup)
    (hsub : ∀ x ∈ S, x ∈ prefixDivs divs60 d) :
    S.length ≤ profile60 d := by
  unfold divs60 at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound_M60_d1 S huff hnd hsub
  · exact bound_M60_d2 S huff hnd hsub
  · exact bound_M60_d3 S huff hnd hsub
  · exact bound_M60_d4 S huff hnd hsub
  · exact bound_M60_d6 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M60_d6 S huff hnd hsub
  · exact bound_M60_d20 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M60_d20 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M60_d20 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M60_d20 S huff hnd hsub
  · exact bound_M60_d60 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M60_d60 S huff hnd hsub

def witnessM60 : List Nat := [1, 2, 3, 4, 5, 10, 60]

theorem witness_M60_valid :
    UnitFractionFree witnessM60 ∧ witnessM60.Nodup ∧ witnessM60.length = 7 ∧
    (∀ x ∈ witnessM60, x ∈ divs60) := by
  have hw := checkWitnessUFF_sound 60 witnessM60 (by decide)
  exact ⟨hw.1, hw.2, by decide, by decide⟩

def cM60 : PosRat := baseDensity primePowers60
theorem cM60_eq : PosRat.eqv cM60 ⟨5, 14, by decide⟩ := by
  unfold PosRat.eqv cM60 primePowers60
  decide

theorem density_norm_M60 :
    PosRat.eqv (PosRat.mul cM60 (weightedRecipDiffSum (divs60.map (fun d => (d, (prefixDivs divs60 d).length))))) ⟨1, 1, by decide⟩ := by
  unfold PosRat.eqv cM60 primePowers60 divs60
  decide

def densityM60 : PosRat := PosRat.mul cM60 (weightedRecipDiffSum profileList60)
theorem density_bound_M60 : PosRat.eqv densityM60 ⟨145, 168, by decide⟩ := by
  unfold PosRat.eqv densityM60 cM60 primePowers60 profileList60 divs60
  decide

/-! ## Modulus M = 240 -/

def primePowers240 : List (Nat × Nat) := [(2, 4), (3, 1), (5, 1)]
def divs240 : List Nat := [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 20, 24, 30, 40, 48, 60, 80, 120, 240]

def profile240 (d : Nat) : Nat :=
  match d with
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 5
  | 8 => 6
  | 10 => 7
  | 12 => 7
  | 15 => 7
  | 16 => 8
  | 20 => 8
  | 24 => 9
  | 30 => 9
  | 40 => 9
  | 48 => 9
  | 60 => 9
  | 80 => 9
  | 120 => 9
  | 240 => 9
  | _ => 9

def profileList240 : List (Nat × Nat) := divs240.map (fun d => (d, profile240 d))

theorem divs240_complete (d : Nat) : d ∈ divs240 ↔ 0 < d ∧ d ∣ 240 :=
  checkDivsComplete_sound 240 divs240 (by decide) d

theorem divisor_block_decomp_M240 (n : Nat) (hn : 0 < n) :
    (factorByPrimes primePowers240 n).1 * (factorByPrimes primePowers240 n).2 = n ∧
    (factorByPrimes primePowers240 n).2 ∣ 240 ∧
    0 < (factorByPrimes primePowers240 n).1 ∧
    InBaseSet primePowers240 (factorByPrimes primePowers240 n).1 := by
  have hv : ValidPrimePowers primePowers240 := validPrimePowersB_sound primePowers240 (by decide)
  have h := factorByPrimes_spec primePowers240 hv n hn
  have hprod : prodPrimePowers primePowers240 = 240 := by decide
  rw [hprod] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem divisor_block_unique_M240 (m1 d1 m2 d2 : Nat)
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hdvd1 : d1 ∣ 240) (hdvd2 : d2 ∣ 240)
    (hb1 : InBaseSet primePowers240 m1) (hb2 : InBaseSet primePowers240 m2)
    (heq : m1 * d1 = m2 * d2) : m1 = m2 ∧ d1 = d2 := by
  have hv : ValidPrimePowers primePowers240 := validPrimePowersB_sound primePowers240 (by decide)
  have hprod : prodPrimePowers primePowers240 = 240 := by decide
  rw [← hprod] at hdvd1 hdvd2
  exact divisor_block_unique primePowers240 hv m1 d1 m2 d2 hm1 hm2 hd1 hd2 hdvd1 hdvd2 hb1 hb2 heq

def cert_M240_d1 : ProofCert :=
  .triv

theorem cert_M240_d1_ok : checkCert 240 (prefixDivs divs240 1) [] (some 1) cert_M240_d1 = true := by
  decide

theorem bound_M240_d1 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs240 1) :
    S.length ≤ 1 := by
  have hU : (prefixDivs divs240 1).Nodup := by decide
  have h1 := length_le_countP_of_subset S (prefixDivs divs240 1) hnd hsub
  have h2 := checkCert_sound 240 S huff cert_M240_d1 (prefixDivs divs240 1) [] (some 1) hU (by simp) cert_M240_d1_ok
  exact Nat.le_trans h1 h2

def cert_M240_d2 : ProofCert :=
  .triv

theorem cert_M240_d2_ok : checkCert 240 (prefixDivs divs240 2) [] (some 2) cert_M240_d2 = true := by
  decide

theorem bound_M240_d2 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs240 2) :
    S.length ≤ 2 := by
  have hU : (prefixDivs divs240 2).Nodup := by decide
  have h1 := length_le_countP_of_subset S (prefixDivs divs240 2) hnd hsub
  have h2 := checkCert_sound 240 S huff cert_M240_d2 (prefixDivs divs240 2) [] (some 2) hU (by simp) cert_M240_d2_ok
  exact Nat.le_trans h1 h2

def cert_M240_d3 : ProofCert :=
  .triv

theorem cert_M240_d3_ok : checkCert 240 (prefixDivs divs240 3) [] (some 3) cert_M240_d3 = true := by
  decide

theorem bound_M240_d3 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs240 3) :
    S.length ≤ 3 := by
  have hU : (prefixDivs divs240 3).Nodup := by decide
  have h1 := length_le_countP_of_subset S (prefixDivs divs240 3) hnd hsub
  have h2 := checkCert_sound 240 S huff cert_M240_d3 (prefixDivs divs240 3) [] (some 3) hU (by simp) cert_M240_d3_ok
  exact Nat.le_trans h1 h2

def cert_M240_d4 : ProofCert :=
  .triv

theorem cert_M240_d4_ok : checkCert 240 (prefixDivs divs240 4) [] (some 4) cert_M240_d4 = true := by
  decide

theorem bound_M240_d4 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs240 4) :
    S.length ≤ 4 := by
  have hU : (prefixDivs divs240 4).Nodup := by decide
  have h1 := length_le_countP_of_subset S (prefixDivs divs240 4) hnd hsub
  have h2 := checkCert_sound 240 S huff cert_M240_d4 (prefixDivs divs240 4) [] (some 4) hU (by simp) cert_M240_d4_ok
  exact Nat.le_trans h1 h2

def cert_M240_d6 : ProofCert :=
  (.pack [(2, [3, 6])])

theorem cert_M240_d6_ok : checkCert 240 (prefixDivs divs240 6) [] (some 5) cert_M240_d6 = true := by
  decide

theorem bound_M240_d6 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs240 6) :
    S.length ≤ 5 := by
  have hU : (prefixDivs divs240 6).Nodup := by decide
  have h1 := length_le_countP_of_subset S (prefixDivs divs240 6) hnd hsub
  have h2 := checkCert_sound 240 S huff cert_M240_d6 (prefixDivs divs240 6) [] (some 5) hU (by simp) cert_M240_d6_ok
  exact Nat.le_trans h1 h2

def cert_M240_d8 : ProofCert :=
  (.pack [(2, [3, 6])])

theorem cert_M240_d8_ok : checkCert 240 (prefixDivs divs240 8) [] (some 6) cert_M240_d8 = true := by
  decide

theorem bound_M240_d8 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs240 8) :
    S.length ≤ 6 := by
  have hU : (prefixDivs divs240 8).Nodup := by decide
  have h1 := length_le_countP_of_subset S (prefixDivs divs240 8) hnd hsub
  have h2 := checkCert_sound 240 S huff cert_M240_d8 (prefixDivs divs240 8) [] (some 6) hU (by simp) cert_M240_d8_ok
  exact Nat.le_trans h1 h2

def cert_M240_d15 : ProofCert :=
  (.branch 6 (.pack [(2, [3, 6]), (4, [6, 12]), (6, [10, 15])]) (.branch 3 (.pack [(3, [4, 12]), (2, [3, 10, 15])]) (.pack [(4, [10, 12, 15])])))

theorem cert_M240_d15_ok : checkCert 240 (prefixDivs divs240 15) [] (some 7) cert_M240_d15 = true := by
  decide

theorem bound_M240_d15 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs240 15) :
    S.length ≤ 7 := by
  have hU : (prefixDivs divs240 15).Nodup := by decide
  have h1 := length_le_countP_of_subset S (prefixDivs divs240 15) hnd hsub
  have h2 := checkCert_sound 240 S huff cert_M240_d15 (prefixDivs divs240 15) [] (some 7) hU (by simp) cert_M240_d15_ok
  exact Nat.le_trans h1 h2

def cert_M240_d20 : ProofCert :=
  (.branch 12 (.branch 4 (.pack [(3, [4, 12]), (4, [6, 12]), (4, [10, 12, 15]), (4, [5, 20])]) (.branch 3 (.branch 2 (.pack [(2, [3, 6]), (2, [3, 10, 15]), (3, [5, 12, 20])]) (.pack [(3, [5, 12, 20]), (6, [10, 15])])) (.branch 15 (.pack [(6, [10, 15]), (5, [12, 15, 20])]) (.pack [(2, [5, 6, 12, 20])])))) (.branch 6 (.pack [(2, [3, 6]), (6, [10, 15]), (4, [5, 20])]) (.pack [(4, [5, 20]), (2, [3, 10, 15])])))

theorem cert_M240_d20_ok : checkCert 240 (prefixDivs divs240 20) [] (some 8) cert_M240_d20 = true := by
  decide

theorem bound_M240_d20 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs240 20) :
    S.length ≤ 8 := by
  have hU : (prefixDivs divs240 20).Nodup := by decide
  have h1 := length_le_countP_of_subset S (prefixDivs divs240 20) hnd hsub
  have h2 := checkCert_sound 240 S huff cert_M240_d20 (prefixDivs divs240 20) [] (some 8) hU (by simp) cert_M240_d20_ok
  exact Nat.le_trans h1 h2

def cert_M240_d240 : ProofCert :=
  (.branch 16 (.branch 240 (.branch 15 (.contra 15 [16, 240]) (.branch 48 (.branch 12 (.contra 12 [16, 48]) (.branch 24 (.contra 16 [24, 48]) (.branch 40 (.contra 40 [48, 240]) (.branch 60 (.contra 48 [60, 240]) (.branch 80 (.pack [(10, [16, 48, 80, 240]), (30, [48, 80]), (48, [80, 120]), (16, [20, 80]), (5, [8, 16, 80]), (3, [4, 16, 48])]) (.branch 120 (.pack [(16, [20, 120, 240]), (16, [30, 48, 120]), (8, [10, 48, 240]), (3, [4, 16, 48]), (5, [6, 48, 120, 240])]) (.branch 6 (.pack [(4, [6, 16, 48]), (6, [10, 16, 240]), (2, [3, 6]), (5, [6, 30])]) (.branch 10 (.pack [(8, [10, 48, 240]), (10, [16, 30, 240]), (2, [3, 10, 16, 240]), (4, [5, 20])]) (.pack [(3, [4, 16, 48]), (5, [8, 20, 48, 240])]))))))))) (.branch 80 (.branch 20 (.contra 16 [20, 80]) (.branch 60 (.contra 60 [80, 240]) (.branch 120 (.contra 80 [120, 240]) (.branch 10 (.pack [(6, [10, 16, 240]), (10, [12, 80, 240]), (10, [16, 30, 240]), (10, [16, 40, 80]), (2, [3, 10, 16, 240]), (5, [8, 16, 80])]) (.branch 40 (.branch 30 (.contra 16 [30, 40, 240]) (.branch 24 (.contra 24 [40, 80, 240]) (.branch 8 (.pack [(5, [8, 16, 80]), (6, [8, 40, 80, 240]), (8, [12, 40, 80, 240]), (2, [3, 8, 40, 80, 240])]) (.branch 3 (.pack [(2, [3, 6]), (3, [4, 12])]) (.pack [(4, [6, 12])]))))) (.branch 5 (.pack [(5, [8, 16, 80]), (4, [5, 30, 80, 240]), (5, [12, 16, 24, 80]), (2, [3, 6])]) (.branch 6 (.pack [(2, [3, 6]), (4, [6, 12]), (6, [8, 24])]) (.branch 12 (.pack [(3, [4, 12]), (8, [12, 24])]) (.pack [(2, [3, 8, 24])]))))))))) (.branch 60 (.branch 12 (.contra 12 [16, 60, 240]) (.branch 24 (.contra 16 [24, 60, 240]) (.branch 30 (.branch 20 (.contra 20 [30, 60]) (.branch 10 (.contra 10 [16, 30, 240]) (.pack [(16, [30, 40, 240]), (16, [30, 60, 120, 240]), (3, [4, 16, 60, 240]), (5, [6, 30])]))) (.branch 120 (.branch 40 (.contra 40 [60, 120]) (.branch 20 (.contra 16 [20, 120, 240]) (.pack [(3, [4, 16, 60, 240]), (6, [10, 16, 240]), (5, [8, 16, 120, 240])]))) (.branch 6 (.pack [(4, [6, 16, 60, 240]), (6, [10, 16, 240]), (6, [8, 40, 60]), (2, [3, 6])]) (.branch 3 (.pack [(3, [4, 16, 60, 240]), (2, [3, 10, 16, 240]), (3, [5, 16, 20, 60, 240])]) (.pack [(4, [5, 20]), (8, [10, 40])]))))))) (.branch 120 (.branch 20 (.contra 16 [20, 120, 240]) (.branch 30 (.branch 24 (.contra 24 [30, 120]) (.branch 40 (.contra 30 [40, 120]) (.branch 10 (.contra 10 [16, 30, 240]) (.branch 8 (.pack [(8, [12, 30, 120]), (5, [8, 16, 120, 240]), (6, [8, 30, 120]), (2, [3, 8, 30, 120])]) (.pack [(5, [6, 30]), (3, [4, 12])]))))) (.branch 5 (.branch 8 (.contra 5 [8, 16, 120, 240]) (.branch 24 (.pack [(4, [5, 24, 120]), (5, [12, 16, 24, 120, 240]), (5, [6, 40, 120]), (2, [3, 10, 16, 240])]) (.branch 10 (.pack [(10, [16, 40, 120, 240]), (6, [10, 16, 240]), (2, [3, 10, 16, 240]), (4, [10, 12, 16, 240])]) (.pack [(5, [6, 40, 120]), (3, [4, 12])])))) (.branch 10 (.pack [(6, [10, 16, 240]), (10, [16, 40, 120, 240]), (4, [10, 12, 16, 240]), (2, [3, 10, 16, 240])]) (.branch 6 (.pack [(2, [3, 6]), (4, [6, 12]), (6, [8, 24])]) (.branch 12 (.pack [(3, [4, 12]), (8, [12, 24])]) (.pack [(2, [3, 8, 24])]))))))) (.branch 10 (.branch 6 (.contra 6 [10, 16, 240]) (.branch 30 (.contra 10 [16, 30, 240]) (.branch 12 (.pack [(4, [10, 12, 16, 240]), (2, [3, 10, 16, 240]), (5, [12, 16, 20, 240]), (8, [12, 24])]) (.pack [(2, [3, 10, 16, 240]), (8, [10, 40]), (4, [5, 20])])))) (.branch 5 (.branch 20 (.branch 4 (.contra 4 [5, 20]) (.branch 12 (.contra 5 [12, 16, 20, 240]) (.branch 30 (.pack [(5, [6, 30]), (16, [30, 40, 240]), (5, [8, 24, 30])]) (.pack [(5, [8, 20, 40]), (2, [3, 6])])))) (.branch 6 (.pack [(5, [6, 30]), (4, [6, 12]), (2, [3, 6]), (6, [8, 24])]) (.branch 40 (.pack [(16, [30, 40, 240]), (3, [5, 16, 24, 40, 240]), (2, [5, 8, 12, 16, 40, 240])]) (.pack [(3, [4, 12]), (5, [8, 24, 30])])))) (.branch 30 (.branch 40 (.contra 16 [30, 40, 240]) (.branch 12 (.pack [(12, [20, 30]), (3, [4, 12]), (8, [12, 24])]) (.pack [(2, [3, 6]), (8, [20, 24, 30])]))) (.branch 6 (.pack [(2, [3, 6]), (4, [6, 12]), (6, [8, 24])]) (.branch 12 (.pack [(3, [4, 12]), (8, [12, 24])]) (.pack [(2, [3, 8, 24])]))))))))))) (.branch 80 (.branch 20 (.contra 16 [20, 80]) (.branch 120 (.branch 48 (.contra 48 [80, 120]) (.branch 12 (.contra 12 [16, 80, 120]) (.branch 24 (.contra 16 [24, 80, 120]) (.branch 40 (.pack [(40, [60, 120]), (10, [16, 40, 80]), (30, [40, 120]), (4, [6, 16, 80, 120]), (5, [8, 16, 80]), (2, [3, 15, 16, 40, 80])]) (.branch 60 (.pack [(10, [16, 60, 80, 120]), (16, [30, 60, 80]), (3, [4, 16, 80, 120]), (5, [8, 16, 80]), (6, [15, 16, 60, 80, 120])]) (.branch 8 (.branch 5 (.contra 5 [8, 16, 80]) (.branch 6 (.pack [(4, [6, 16, 80, 120]), (6, [8, 30, 120]), (2, [3, 6]), (6, [10, 15])]) (.pack [(3, [4, 16, 80, 120]), (10, [15, 30])]))) (.branch 4 (.pack [(3, [4, 16, 80, 120]), (4, [6, 16, 80, 120]), (4, [10, 15, 16, 80, 120])]) (.pack [(2, [3, 6]), (10, [15, 30])])))))))) (.branch 48 (.branch 12 (.contra 12 [16, 48]) (.branch 24 (.contra 16 [24, 48]) (.branch 30 (.contra 30 [48, 80]) (.branch 10 (.pack [(10, [16, 48, 60]), (10, [16, 40, 80]), (10, [15, 48, 80]), (4, [6, 16, 48]), (5, [8, 16, 80])]) (.branch 6 (.pack [(4, [6, 16, 48]), (5, [6, 48, 80]), (2, [3, 6]), (16, [40, 48, 60])]) (.pack [(3, [4, 16, 48]), (5, [8, 16, 80]), (16, [40, 48, 60])])))))) (.branch 40 (.branch 10 (.contra 10 [16, 40, 80]) (.branch 60 (.branch 24 (.contra 24 [40, 60]) (.branch 30 (.contra 16 [30, 60, 80]) (.branch 12 (.pack [(5, [12, 16, 40, 60, 80]), (8, [12, 40, 60]), (12, [15, 60]), (4, [6, 12])]) (.branch 6 (.pack [(6, [8, 40, 60]), (6, [15, 16, 40, 80]), (2, [3, 6])]) (.pack [(5, [8, 16, 80]), (3, [4, 15, 60])]))))) (.branch 15 (.pack [(6, [15, 16, 40, 80]), (15, [24, 40]), (2, [3, 15, 16, 40, 80]), (4, [12, 15, 16, 40, 80]), (8, [15, 30, 40])]) (.branch 5 (.branch 8 (.contra 5 [8, 16, 80]) (.branch 30 (.pack [(5, [6, 30]), (3, [5, 16, 30, 40, 80]), (5, [12, 16, 24, 80])]) (.pack [(5, [12, 16, 24, 80]), (2, [3, 6])]))) (.branch 6 (.pack [(2, [3, 6]), (4, [6, 12]), (6, [8, 24])]) (.branch 12 (.pack [(3, [4, 12]), (8, [12, 24])]) (.pack [(2, [3, 8, 24])]))))))) (.branch 30 (.branch 60 (.contra 16 [30, 60, 80]) (.branch 10 (.branch 15 (.contra 10 [15, 30]) (.branch 5 (.pack [(5, [6, 30]), (3, [5, 10, 30]), (5, [8, 16, 80]), (4, [10, 16, 24, 30, 80])]) (.branch 24 (.pack [(4, [10, 16, 24, 30, 80]), (6, [8, 24]), (3, [10, 12, 16, 24, 30, 80])]) (.pack [(3, [8, 10, 16, 30, 80]), (4, [6, 12])])))) (.branch 5 (.branch 6 (.contra 5 [6, 30]) (.branch 8 (.contra 5 [8, 16, 80]) (.branch 12 (.pack [(5, [12, 16, 24, 80]), (3, [4, 12])]) (.pack [(1, [3, 4, 5, 15, 16, 24, 30, 80])])))) (.branch 6 (.pack [(2, [3, 6]), (4, [6, 12]), (6, [8, 24])]) (.branch 12 (.pack [(3, [4, 12]), (8, [12, 24])]) (.pack [(2, [3, 8, 24])])))))) (.branch 12 (.branch 24 (.branch 8 (.contra 8 [12, 24]) (.branch 5 (.contra 5 [12, 16, 24, 80]) (.branch 4 (.pack [(3, [4, 12]), (4, [6, 12]), (10, [12, 60])]) (.pack [(10, [12, 60]), (2, [3, 6])])))) (.branch 4 (.pack [(3, [4, 12]), (4, [6, 12]), (5, [8, 16, 80]), (10, [12, 60])]) (.pack [(5, [8, 16, 80]), (10, [12, 60]), (2, [3, 6])]))) (.branch 8 (.branch 5 (.contra 5 [8, 16, 80]) (.branch 6 (.pack [(6, [8, 24]), (2, [3, 6]), (6, [10, 15])]) (.branch 3 (.pack [(2, [3, 8, 24]), (3, [4, 15, 60])]) (.pack [(8, [15, 24, 60])])))) (.branch 15 (.branch 6 (.pack [(6, [10, 15]), (2, [3, 6]), (4, [6, 15, 60])]) (.pack [(2, [3, 10, 15]), (5, [15, 16, 24, 60, 80])])) (.branch 3 (.pack [(2, [3, 6]), (3, [5, 16, 24, 60, 80])]) (.pack [(2, [5, 6, 16, 24, 60, 80])])))))))))) (.branch 60 (.branch 15 (.branch 12 (.contra 12 [15, 60]) (.branch 20 (.contra 15 [20, 60]) (.branch 40 (.branch 24 (.contra 15 [24, 40]) (.branch 120 (.contra 40 [60, 120]) (.branch 48 (.contra 16 [40, 48, 60]) (.branch 8 (.pack [(8, [10, 40]), (6, [8, 40, 60]), (8, [15, 30, 40]), (2, [3, 8, 40, 60])]) (.branch 6 (.pack [(4, [6, 15, 60]), (6, [10, 15]), (2, [3, 6]), (5, [6, 30])]) (.pack [(3, [4, 15, 60]), (10, [15, 30])])))))) (.branch 48 (.branch 24 (.contra 16 [24, 48]) (.branch 10 (.contra 10 [16, 48, 60]) (.branch 6 (.contra 6 [15, 16, 48, 60]) (.branch 3 (.pack [(2, [3, 15, 16, 48, 60]), (3, [4, 15, 60]), (16, [30, 48, 120])]) (.branch 30 (.pack [(16, [30, 48, 120]), (5, [15, 16, 30, 48, 60])]) (.pack [(5, [8, 15, 120])])))))) (.branch 8 (.branch 24 (.contra 8 [15, 24, 60]) (.branch 120 (.pack [(8, [10, 60, 120]), (5, [8, 15, 120]), (8, [15, 30, 60, 120]), (3, [4, 15, 60])]) (.branch 6 (.pack [(4, [6, 15, 60]), (6, [10, 15]), (2, [3, 6]), (5, [6, 30])]) (.pack [(3, [4, 15, 60]), (10, [15, 30])])))) (.branch 6 (.pack [(4, [6, 15, 60]), (6, [10, 15]), (2, [3, 6]), (5, [6, 30]), (15, [24, 60, 120])]) (.pack [(3, [4, 15, 60]), (10, [15, 30]), (15, [24, 60, 120])]))))))) (.branch 40 (.branch 24 (.contra 24 [40, 60]) (.branch 120 (.contra 40 [60, 120]) (.branch 48 (.contra 16 [40, 48, 60]) (.branch 8 (.pack [(8, [10, 40]), (6, [8, 40, 60]), (8, [12, 40, 60]), (2, [3, 8, 40, 60]), (5, [8, 30, 40, 60])]) (.branch 20 (.branch 30 (.contra 20 [30, 60]) (.branch 12 (.pack [(10, [12, 60]), (4, [5, 20]), (2, [3, 6])]) (.pack [(4, [5, 20]), (6, [10, 20, 60])]))) (.pack [(10, [12, 60]), (2, [3, 6]), (4, [5, 30, 60])])))))) (.branch 30 (.branch 20 (.contra 20 [30, 60]) (.branch 48 (.pack [(10, [16, 48, 60]), (12, [16, 48]), (16, [24, 48]), (16, [30, 48, 120]), (4, [6, 16, 48]), (3, [5, 16, 30, 48, 60])]) (.branch 5 (.branch 6 (.contra 5 [6, 30]) (.branch 4 (.contra 4 [5, 30, 60]) (.branch 3 (.pack [(3, [5, 10, 30]), (3, [5, 12, 30, 60]), (24, [30, 120])]) (.pack [(10, [12, 60]), (24, [30, 120])])))) (.branch 120 (.branch 24 (.contra 24 [30, 120]) (.branch 8 (.pack [(8, [10, 60, 120]), (6, [8, 30, 120]), (8, [12, 30, 120]), (2, [3, 8, 30, 120])]) (.pack [(10, [12, 60]), (2, [3, 6])]))) (.branch 12 (.pack [(10, [12, 60]), (3, [4, 12]), (8, [12, 24])]) (.branch 6 (.pack [(2, [3, 6]), (6, [8, 24])]) (.pack [(2, [3, 8, 24])]))))))) (.branch 48 (.branch 12 (.contra 12 [16, 48]) (.branch 24 (.contra 16 [24, 48]) (.branch 10 (.contra 10 [16, 48, 60]) (.branch 4 (.pack [(3, [4, 16, 48]), (4, [6, 16, 48]), (4, [5, 20])]) (.pack [(2, [3, 6]), (5, [8, 20, 60, 120])]))))) (.branch 12 (.branch 10 (.contra 10 [12, 60]) (.branch 24 (.branch 8 (.contra 8 [12, 24]) (.branch 4 (.pack [(3, [4, 12]), (4, [6, 12]), (20, [24, 120])]) (.pack [(20, [24, 120]), (2, [3, 6])]))) (.branch 4 (.pack [(3, [4, 12]), (4, [6, 12]), (4, [5, 20])]) (.pack [(2, [3, 6]), (5, [8, 20, 60, 120])])))) (.branch 120 (.branch 8 (.branch 10 (.contra 8 [10, 60, 120]) (.branch 5 (.pack [(3, [5, 8, 120]), (5, [8, 20, 60, 120]), (4, [5, 24, 120]), (2, [5, 6, 8, 120])]) (.pack [(20, [24, 120]), (2, [3, 6])]))) (.branch 20 (.pack [(20, [24, 120]), (4, [5, 20]), (6, [10, 20, 60])]) (.pack [(4, [5, 24, 120]), (2, [3, 6])]))) (.branch 6 (.pack [(6, [8, 24]), (2, [3, 6]), (6, [10, 20, 60])]) (.pack [(4, [5, 20]), (2, [3, 8, 24])])))))))) (.branch 24 (.branch 48 (.contra 16 [24, 48]) (.branch 8 (.branch 6 (.contra 6 [8, 24]) (.branch 12 (.contra 8 [12, 24]) (.branch 30 (.pack [(8, [20, 24, 30]), (5, [8, 24, 30]), (24, [30, 120]), (2, [3, 8, 24]), (10, [15, 30])]) (.branch 40 (.pack [(8, [10, 40]), (15, [24, 40]), (2, [3, 8, 24]), (5, [8, 20, 40])]) (.branch 120 (.pack [(20, [24, 120]), (2, [3, 8, 24]), (4, [5, 24, 120])]) (.pack [(2, [3, 8, 24]), (4, [5, 20])])))))) (.branch 120 (.branch 20 (.contra 20 [24, 120]) (.branch 30 (.contra 24 [30, 120]) (.branch 40 (.branch 15 (.contra 15 [24, 40]) (.branch 6 (.pack [(6, [10, 24, 40]), (5, [6, 40, 120]), (2, [3, 6]), (4, [6, 12])]) (.pack [(4, [5, 24, 120]), (2, [3, 10, 24, 40])]))) (.branch 12 (.branch 4 (.pack [(3, [4, 12]), (4, [6, 12]), (4, [5, 24, 120]), (4, [10, 12, 15])]) (.pack [(3, [5, 12, 24, 120]), (6, [10, 15])])) (.pack [(4, [5, 24, 120]), (2, [3, 6])]))))) (.branch 10 (.branch 15 (.pack [(15, [24, 40]), (6, [10, 15]), (10, [15, 30]), (2, [3, 10, 15]), (4, [10, 12, 15])]) (.branch 40 (.pack [(6, [10, 24, 40]), (10, [24, 30, 40]), (2, [3, 10, 24, 40]), (4, [10, 12, 24, 40])]) (.branch 3 (.pack [(2, [3, 6]), (3, [4, 12]), (3, [5, 10, 30])]) (.branch 20 (.pack [(4, [5, 20]), (12, [20, 30])]) (.pack [(4, [6, 12])]))))) (.branch 20 (.pack [(15, [24, 40]), (4, [5, 20]), (12, [20, 30]), (2, [3, 6])]) (.pack [(15, [24, 40]), (5, [6, 30]), (3, [4, 12])])))))) (.branch 20 (.branch 5 (.branch 4 (.contra 4 [5, 20]) (.branch 12 (.pack [(12, [16, 48]), (12, [20, 30]), (3, [5, 12, 20]), (5, [12, 15, 20]), (2, [5, 6, 12, 20]), (5, [8, 20, 40])]) (.branch 48 (.pack [(3, [5, 16, 20, 48]), (5, [15, 16, 20, 48]), (2, [5, 6, 16, 20, 48]), (5, [8, 20, 40]), (16, [30, 48, 120])]) (.branch 8 (.branch 40 (.contra 5 [8, 20, 40]) (.branch 120 (.pack [(3, [5, 8, 120]), (5, [8, 15, 120]), (2, [5, 6, 8, 120])]) (.pack [(5, [6, 30]), (2, [3, 10, 15])]))) (.branch 6 (.pack [(5, [6, 30]), (2, [3, 6]), (5, [6, 40, 120]), (6, [10, 15])]) (.pack [(30, [40, 120]), (2, [3, 10, 15])])))))) (.branch 30 (.branch 12 (.contra 12 [20, 30]) (.branch 120 (.branch 40 (.contra 30 [40, 120]) (.branch 48 (.contra 16 [30, 48, 120]) (.pack [(3, [4, 20, 30]), (10, [15, 30]), (6, [8, 30, 120])]))) (.branch 6 (.pack [(4, [6, 20, 30]), (6, [16, 20, 30, 48]), (2, [3, 6]), (6, [10, 15])]) (.branch 3 (.pack [(3, [4, 20, 30]), (2, [3, 16, 20, 30, 48]), (10, [15, 30])]) (.branch 10 (.pack [(10, [15, 30]), (8, [10, 40])]) (.pack [(8, [15, 30, 40])])))))) (.branch 4 (.branch 12 (.pack [(3, [4, 12]), (4, [6, 12]), (12, [16, 48]), (4, [10, 12, 15]), (12, [20, 40, 120])]) (.branch 48 (.branch 3 (.contra 3 [4, 16, 48]) (.branch 6 (.contra 4 [6, 16, 48]) (.branch 10 (.pack [(4, [10, 15, 16, 48]), (8, [10, 40])]) (.pack [(8, [15, 20, 120])])))) (.branch 40 (.branch 120 (.pack [(3, [4, 20, 40, 120]), (4, [6, 20, 40, 120]), (8, [10, 40])]) (.pack [(8, [10, 40]), (2, [3, 6])])) (.pack [(8, [15, 20, 120]), (2, [3, 6])])))) (.branch 40 (.branch 120 (.branch 12 (.contra 12 [20, 40, 120]) (.branch 10 (.pack [(8, [10, 40]), (10, [15, 40, 120]), (6, [16, 20, 40, 48, 120])]) (.pack [(8, [15, 20, 120]), (6, [16, 20, 40, 48, 120])]))) (.pack [(12, [16, 48]), (8, [10, 40]), (2, [3, 6])])) (.pack [(12, [16, 48]), (8, [15, 20, 120]), (2, [3, 6])]))))) (.branch 6 (.branch 30 (.branch 5 (.contra 5 [6, 30]) (.branch 120 (.pack [(30, [40, 120]), (6, [8, 30, 120]), (16, [30, 48, 120]), (2, [3, 6]), (4, [6, 12]), (6, [10, 15])]) (.branch 4 (.pack [(4, [6, 12]), (4, [6, 16, 48]), (2, [3, 6]), (6, [10, 15])]) (.pack [(12, [16, 48]), (2, [3, 6]), (6, [10, 15])])))) (.branch 4 (.pack [(4, [6, 12]), (4, [6, 16, 48]), (2, [3, 6]), (6, [10, 15]), (5, [6, 40, 120])]) (.pack [(12, [16, 48]), (2, [3, 6]), (6, [10, 15]), (5, [6, 40, 120])]))) (.branch 10 (.branch 15 (.branch 30 (.contra 10 [15, 30]) (.branch 4 (.pack [(4, [10, 12, 15]), (4, [10, 15, 16, 48]), (2, [3, 10, 15]), (10, [15, 40, 120])]) (.pack [(12, [16, 48]), (2, [3, 10, 15]), (10, [15, 40, 120])]))) (.branch 3 (.branch 48 (.pack [(3, [4, 16, 48]), (12, [16, 48]), (8, [10, 40]), (3, [5, 10, 30])]) (.pack [(3, [4, 12]), (8, [10, 40]), (3, [5, 10, 30])])) (.branch 40 (.pack [(8, [10, 40]), (12, [16, 48]), (30, [40, 120])]) (.branch 48 (.pack [(12, [16, 48]), (16, [30, 48, 120])]) (.pack [(8, [12, 30, 120])]))))) (.branch 48 (.pack [(12, [16, 48]), (3, [4, 16, 48]), (16, [30, 48, 120]), (2, [5, 8, 15, 16, 40, 48])]) (.branch 120 (.pack [(30, [40, 120]), (3, [4, 12]), (5, [8, 15, 120])]) (.pack [(3, [4, 12]), (8, [15, 30, 40])])))))))))) (.branch 8 (.branch 24 (.branch 6 (.contra 6 [8, 24]) (.branch 12 (.contra 8 [12, 24]) (.branch 120 (.branch 20 (.contra 20 [24, 120]) (.branch 30 (.contra 24 [30, 120]) (.branch 40 (.pack [(24, [40, 60]), (5, [8, 24, 40, 120]), (8, [10, 40]), (15, [24, 40]), (2, [3, 8, 24]), (80, [120, 240])]) (.branch 15 (.branch 5 (.contra 5 [8, 15, 120]) (.branch 60 (.contra 8 [15, 24, 60]) (.branch 240 (.pack [(80, [120, 240]), (15, [24, 48, 240]), (2, [3, 8, 24])]) (.pack [(48, [80, 120]), (2, [3, 8, 24])])))) (.pack [(2, [3, 8, 24]), (4, [5, 24, 120]), (8, [10, 60, 120]), (80, [120, 240])]))))) (.branch 40 (.branch 10 (.contra 8 [10, 40]) (.branch 15 (.contra 15 [24, 40]) (.branch 60 (.contra 24 [40, 60]) (.branch 20 (.pack [(5, [8, 20, 40]), (8, [20, 24, 30]), (2, [3, 8, 24]), (40, [48, 240])]) (.pack [(2, [3, 8, 24]), (40, [48, 240]), (5, [8, 24, 30])]))))) (.branch 30 (.branch 5 (.contra 5 [8, 24, 30]) (.branch 20 (.contra 8 [20, 24, 30]) (.branch 15 (.pack [(8, [15, 24, 60]), (10, [15, 30]), (2, [3, 8, 24]), (30, [48, 80])]) (.branch 48 (.pack [(30, [48, 80]), (2, [3, 8, 24]), (48, [60, 240])]) (.pack [(2, [3, 8, 24]), (60, [80, 240])]))))) (.branch 15 (.branch 60 (.contra 8 [15, 24, 60]) (.branch 240 (.pack [(15, [24, 48, 240]), (8, [15, 24, 80, 240]), (2, [3, 8, 24]), (4, [5, 20])]) (.pack [(2, [3, 8, 24]), (4, [5, 20]), (10, [15, 48, 80])]))) (.branch 48 (.branch 80 (.pack [(5, [8, 24, 48, 80]), (8, [20, 24, 48, 80]), (2, [3, 8, 24]), (48, [60, 240])]) (.pack [(48, [60, 240]), (2, [3, 8, 24]), (4, [5, 20])])) (.pack [(2, [3, 8, 24]), (4, [5, 20]), (60, [80, 240])])))))))) (.branch 120 (.branch 40 (.branch 10 (.contra 8 [10, 40]) (.branch 30 (.contra 30 [40, 120]) (.branch 60 (.contra 40 [60, 120]) (.branch 5 (.branch 3 (.contra 3 [5, 8, 120]) (.branch 6 (.contra 5 [6, 40, 120]) (.branch 15 (.contra 5 [8, 15, 120]) (.branch 20 (.contra 5 [8, 20, 40]) (.branch 240 (.pack [(40, [48, 240]), (80, [120, 240])]) (.pack [(48, [80, 120])])))))) (.branch 80 (.branch 48 (.contra 48 [80, 120]) (.branch 240 (.contra 80 [120, 240]) (.branch 20 (.pack [(8, [15, 20, 120]), (12, [20, 40, 120]), (3, [4, 20, 40, 120])]) (.branch 3 (.pack [(2, [3, 6]), (3, [4, 12])]) (.pack [(4, [6, 12])]))))) (.branch 20 (.pack [(8, [15, 20, 120]), (12, [20, 40, 120]), (40, [48, 240]), (3, [4, 20, 40, 120])]) (.branch 48 (.branch 240 (.contra 40 [48, 240]) (.branch 3 (.pack [(2, [3, 6]), (3, [4, 12])]) (.pack [(4, [6, 12])]))) (.branch 3 (.pack [(2, [3, 6]), (3, [4, 12])]) (.pack [(4, [6, 12])]))))))))) (.branch 30 (.branch 6 (.contra 6 [8, 30, 120]) (.branch 12 (.contra 8 [12, 30, 120]) (.branch 15 (.pack [(10, [15, 30]), (5, [8, 15, 120]), (8, [15, 30, 60, 120]), (8, [15, 20, 120]), (2, [3, 8, 30, 120]), (30, [48, 80])]) (.branch 48 (.pack [(30, [48, 80]), (30, [48, 120, 240]), (2, [3, 8, 30, 120]), (8, [10, 60, 120]), (4, [5, 20])]) (.pack [(2, [3, 8, 30, 120]), (80, [120, 240]), (8, [10, 60, 120]), (4, [5, 20])]))))) (.branch 15 (.branch 5 (.contra 5 [8, 15, 120]) (.branch 20 (.contra 8 [15, 20, 120]) (.branch 10 (.pack [(6, [10, 15]), (8, [10, 60, 120]), (2, [3, 10, 15]), (48, [80, 120]), (4, [10, 12, 15])]) (.branch 80 (.pack [(48, [80, 120]), (80, [120, 240]), (12, [15, 60]), (2, [3, 6])]) (.branch 60 (.pack [(12, [15, 60]), (48, [60, 240]), (3, [4, 15, 60])]) (.branch 3 (.pack [(2, [3, 6]), (3, [4, 12])]) (.pack [(4, [6, 12])]))))))) (.branch 48 (.branch 80 (.contra 48 [80, 120]) (.branch 240 (.branch 60 (.contra 48 [60, 240]) (.branch 10 (.contra 8 [10, 48, 240]) (.branch 5 (.pack [(3, [5, 8, 120]), (5, [6, 48, 120, 240]), (5, [8, 20, 48, 240])]) (.pack [(12, [20, 48, 120, 240]), (2, [3, 6])])))) (.branch 5 (.pack [(3, [5, 8, 120]), (4, [5, 20]), (8, [10, 60, 120]), (2, [5, 6, 8, 120])]) (.branch 10 (.branch 60 (.contra 8 [10, 60, 120]) (.branch 3 (.pack [(2, [3, 6]), (3, [4, 12])]) (.pack [(4, [6, 12])]))) (.branch 3 (.pack [(2, [3, 6]), (3, [4, 12])]) (.pack [(4, [6, 12])])))))) (.branch 5 (.pack [(3, [5, 8, 120]), (80, [120, 240]), (4, [5, 20]), (2, [5, 6, 8, 120]), (8, [10, 60, 120])]) (.branch 10 (.branch 60 (.contra 8 [10, 60, 120]) (.branch 80 (.branch 240 (.contra 80 [120, 240]) (.branch 3 (.pack [(2, [3, 6]), (3, [4, 12])]) (.pack [(4, [6, 12])]))) (.branch 3 (.pack [(2, [3, 6]), (3, [4, 12])]) (.pack [(4, [6, 12])])))) (.branch 80 (.branch 240 (.contra 80 [120, 240]) (.branch 3 (.pack [(2, [3, 6]), (3, [4, 12])]) (.pack [(4, [6, 12])]))) (.branch 3 (.pack [(2, [3, 6]), (3, [4, 12])]) (.pack [(4, [6, 12])]))))))))) (.branch 60 (.branch 20 (.branch 15 (.contra 15 [20, 60]) (.branch 30 (.contra 20 [30, 60]) (.branch 40 (.pack [(8, [10, 40]), (6, [8, 40, 60]), (5, [8, 20, 40]), (8, [12, 40, 60]), (2, [3, 8, 40, 60]), (40, [48, 240])]) (.branch 48 (.branch 240 (.contra 48 [60, 240]) (.branch 80 (.contra 20 [48, 60, 80]) (.branch 12 (.pack [(10, [12, 60]), (4, [5, 20]), (2, [3, 6])]) (.pack [(4, [5, 20]), (6, [10, 20, 60])])))) (.branch 10 (.pack [(6, [10, 20, 60]), (10, [12, 60]), (4, [5, 20]), (60, [80, 240]), (2, [3, 10, 20, 60])]) (.pack [(60, [80, 240]), (4, [5, 20]), (2, [3, 6])])))))) (.branch 40 (.branch 10 (.contra 8 [10, 40]) (.branch 6 (.contra 6 [8, 40, 60]) (.branch 12 (.contra 8 [12, 40, 60]) (.branch 240 (.pack [(40, [48, 240]), (60, [80, 240]), (2, [3, 8, 40, 60]), (8, [15, 30, 40])]) (.pack [(2, [3, 8, 40, 60]), (8, [15, 30, 40]), (5, [8, 40, 48, 60, 80])]))))) (.branch 15 (.branch 12 (.contra 12 [15, 60]) (.branch 10 (.branch 6 (.contra 6 [10, 15]) (.branch 30 (.contra 10 [15, 30]) (.branch 48 (.pack [(48, [60, 240]), (10, [15, 48, 80]), (2, [3, 10, 15])]) (.pack [(60, [80, 240]), (2, [3, 10, 15])])))) (.branch 4 (.pack [(3, [4, 15, 60]), (4, [6, 15, 60]), (4, [5, 30, 60]), (48, [60, 240])]) (.branch 240 (.pack [(60, [80, 240]), (48, [60, 240]), (2, [3, 6])]) (.pack [(2, [3, 6]), (30, [48, 80])]))))) (.branch 240 (.pack [(48, [60, 240]), (60, [80, 240]), (10, [12, 60]), (2, [3, 6]), (4, [5, 30, 60])]) (.branch 12 (.branch 10 (.contra 10 [12, 60]) (.branch 4 (.pack [(3, [4, 12]), (4, [6, 12]), (4, [5, 30, 60])]) (.pack [(2, [3, 6]), (30, [48, 80])]))) (.branch 5 (.branch 30 (.pack [(4, [5, 30, 60]), (5, [6, 30]), (3, [5, 10, 30]), (30, [48, 80])]) (.pack [(2, [3, 6]), (4, [5, 48, 60, 80])])) (.pack [(2, [3, 6]), (30, [48, 80])]))))))) (.branch 80 (.branch 240 (.branch 15 (.branch 12 (.contra 12 [15, 80, 240]) (.branch 20 (.contra 15 [20, 80, 240]) (.branch 48 (.branch 30 (.contra 30 [48, 80]) (.pack [(40, [48, 240]), (8, [10, 48, 240]), (5, [6, 48, 80]), (3, [4, 15, 80, 240])])) (.branch 40 (.pack [(8, [10, 40]), (6, [8, 40, 80, 240]), (8, [15, 30, 40]), (2, [3, 8, 40, 80, 240])]) (.branch 6 (.pack [(4, [6, 15, 80, 240]), (6, [10, 15]), (2, [3, 6]), (5, [6, 30])]) (.pack [(3, [4, 15, 80, 240]), (10, [15, 30])])))))) (.branch 40 (.pack [(8, [10, 40]), (40, [48, 240]), (6, [8, 40, 80, 240]), (8, [12, 40, 80, 240]), (2, [3, 8, 40, 80, 240]), (5, [8, 30, 40, 80, 240])]) (.branch 20 (.branch 30 (.contra 20 [30, 80, 240]) (.branch 48 (.pack [(8, [10, 48, 240]), (12, [20, 48, 80]), (5, [8, 20, 48, 240]), (3, [4, 20, 48, 80])]) (.branch 12 (.pack [(10, [12, 80, 240]), (4, [5, 20]), (2, [3, 6])]) (.pack [(4, [5, 20]), (6, [10, 20, 80, 240])])))) (.branch 48 (.pack [(8, [10, 48, 240]), (30, [48, 80]), (5, [6, 48, 80]), (3, [4, 12])]) (.pack [(10, [12, 80, 240]), (2, [3, 6]), (4, [5, 30, 80, 240])]))))) (.branch 30 (.branch 48 (.contra 30 [48, 80]) (.branch 15 (.branch 10 (.contra 10 [15, 30]) (.branch 40 (.contra 8 [15, 30, 40]) (.branch 20 (.pack [(12, [20, 30]), (3, [4, 20, 30]), (5, [6, 30])]) (.pack [(5, [6, 30]), (3, [4, 12])])))) (.branch 20 (.pack [(12, [20, 30]), (8, [10, 40]), (3, [4, 20, 30]), (5, [6, 30])]) (.pack [(8, [10, 40]), (5, [6, 30]), (3, [4, 12])])))) (.branch 10 (.branch 40 (.contra 8 [10, 40]) (.branch 15 (.pack [(6, [10, 15]), (10, [15, 48, 80]), (2, [3, 10, 15]), (4, [10, 12, 15])]) (.branch 3 (.pack [(2, [3, 6]), (3, [4, 12]), (3, [5, 10, 48, 80])]) (.branch 20 (.pack [(4, [5, 20]), (12, [20, 48, 80])]) (.pack [(4, [6, 12])]))))) (.branch 20 (.branch 5 (.pack [(5, [8, 20, 40]), (4, [5, 20]), (5, [6, 48, 80]), (5, [12, 15, 20])]) (.branch 48 (.pack [(12, [20, 48, 80]), (8, [15, 40, 48, 80]), (3, [4, 20, 48, 80])]) (.branch 3 (.pack [(2, [3, 6]), (3, [4, 12])]) (.pack [(4, [6, 12])])))) (.branch 6 (.pack [(2, [3, 6]), (5, [6, 48, 80]), (4, [6, 12])]) (.pack [(3, [4, 12]), (8, [15, 40, 48, 80])])))))) (.branch 5 (.branch 20 (.branch 4 (.contra 4 [5, 20]) (.branch 40 (.contra 5 [8, 20, 40]) (.branch 12 (.pack [(12, [20, 30]), (3, [5, 12, 20]), (5, [12, 15, 20]), (2, [5, 6, 12, 20]), (5, [8, 20, 48, 240])]) (.pack [(5, [8, 20, 48, 240]), (5, [6, 30]), (2, [3, 10, 15])])))) (.branch 10 (.branch 40 (.contra 8 [10, 40]) (.branch 15 (.pack [(10, [15, 30]), (6, [10, 15]), (2, [3, 10, 15]), (4, [10, 12, 15]), (8, [10, 48, 240])]) (.pack [(8, [10, 48, 240]), (5, [6, 30]), (3, [4, 12])]))) (.branch 6 (.pack [(5, [6, 30]), (2, [3, 6]), (4, [6, 12]), (40, [48, 240])]) (.branch 15 (.branch 40 (.pack [(8, [15, 30, 40]), (2, [5, 8, 12, 15, 40]), (40, [48, 240]), (1, [3, 4, 5, 8, 15, 40])]) (.pack [(3, [4, 12]), (8, [15, 30, 48, 240])])) (.pack [(3, [4, 12]), (40, [48, 240])]))))) (.branch 10 (.branch 40 (.contra 8 [10, 40]) (.branch 15 (.pack [(6, [10, 15]), (10, [15, 30]), (8, [10, 48, 240]), (2, [3, 10, 15]), (4, [10, 12, 15])]) (.pack [(8, [10, 48, 240]), (2, [3, 6]), (12, [20, 30])]))) (.branch 30 (.branch 12 (.branch 20 (.contra 12 [20, 30]) (.branch 4 (.pack [(3, [4, 12]), (4, [6, 12]), (8, [15, 30, 40])]) (.pack [(8, [15, 30, 40]), (2, [3, 6])]))) (.branch 40 (.pack [(8, [15, 30, 40]), (40, [48, 240]), (2, [3, 6])]) (.pack [(8, [15, 30, 48, 240]), (2, [3, 6])]))) (.branch 3 (.pack [(2, [3, 6]), (3, [4, 12]), (40, [48, 240])]) (.pack [(4, [6, 12]), (40, [48, 240])]))))))))) (.branch 20 (.branch 60 (.branch 15 (.contra 15 [20, 60]) (.branch 30 (.contra 20 [30, 60]) (.branch 48 (.branch 240 (.contra 48 [60, 240]) (.branch 80 (.contra 20 [48, 60, 80]) (.branch 120 (.branch 24 (.contra 20 [24, 120]) (.pack [(40, [60, 120]), (4, [5, 20]), (10, [12, 60]), (2, [3, 6])])) (.branch 10 (.pack [(6, [10, 20, 60]), (10, [12, 60]), (4, [5, 20]), (2, [3, 10, 20, 60]), (24, [40, 60])]) (.pack [(24, [40, 60]), (4, [5, 20]), (2, [3, 6])]))))) (.branch 120 (.branch 24 (.contra 20 [24, 120]) (.pack [(40, [60, 120]), (4, [5, 20]), (60, [80, 240]), (10, [12, 60]), (2, [3, 6])])) (.branch 10 (.pack [(6, [10, 20, 60]), (10, [12, 60]), (4, [5, 20]), (60, [80, 240]), (2, [3, 10, 20, 60]), (24, [40, 60])]) (.pack [(60, [80, 240]), (24, [40, 60]), (4, [5, 20]), (2, [3, 6])])))))) (.branch 120 (.branch 24 (.contra 20 [24, 120]) (.branch 80 (.branch 48 (.contra 48 [80, 120]) (.branch 240 (.contra 80 [120, 240]) (.branch 12 (.branch 30 (.contra 12 [20, 30]) (.branch 40 (.contra 12 [20, 40, 120]) (.branch 4 (.pack [(3, [4, 12]), (4, [5, 20]), (4, [6, 12]), (4, [10, 12, 15])]) (.pack [(3, [5, 12, 20]), (6, [10, 15])])))) (.branch 30 (.pack [(30, [40, 120]), (4, [5, 20]), (10, [15, 30]), (2, [3, 6])]) (.pack [(4, [5, 20]), (2, [3, 6]), (10, [15, 40, 120])]))))) (.branch 12 (.branch 30 (.contra 12 [20, 30]) (.branch 40 (.contra 12 [20, 40, 120]) (.branch 4 (.pack [(3, [4, 12]), (4, [5, 20]), (4, [6, 12]), (4, [10, 12, 15]), (12, [20, 48, 120, 240])]) (.pack [(12, [20, 48, 120, 240]), (3, [5, 12, 20]), (6, [10, 15])])))) (.branch 30 (.pack [(30, [40, 120]), (10, [15, 30]), (4, [5, 20]), (30, [48, 120, 240]), (2, [3, 6])]) (.branch 40 (.pack [(4, [5, 20]), (10, [15, 40, 120]), (40, [48, 240]), (2, [3, 6])]) (.pack [(4, [5, 20]), (2, [3, 6]), (10, [15, 48, 120, 240])])))))) (.branch 12 (.branch 30 (.contra 12 [20, 30]) (.branch 4 (.branch 3 (.contra 3 [4, 12]) (.branch 5 (.contra 4 [5, 20]) (.branch 6 (.contra 4 [6, 12]) (.branch 80 (.pack [(12, [20, 48, 80]), (4, [10, 12, 15]), (24, [40, 80, 240])]) (.pack [(4, [10, 12, 15]), (40, [48, 240])]))))) (.branch 80 (.branch 48 (.contra 12 [20, 48, 80]) (.branch 15 (.pack [(5, [12, 15, 20]), (12, [15, 80, 240]), (15, [24, 40]), (6, [10, 15])]) (.branch 240 (.pack [(10, [12, 80, 240]), (3, [5, 12, 20]), (24, [40, 80, 240])]) (.pack [(3, [5, 12, 20]), (6, [10, 24, 40])])))) (.branch 5 (.pack [(3, [5, 12, 20]), (5, [12, 15, 20]), (2, [5, 6, 12, 20]), (5, [12, 20, 24, 40])]) (.branch 15 (.branch 10 (.pack [(6, [10, 15]), (2, [3, 10, 15]), (15, [24, 40])]) (.pack [(15, [24, 40]), (2, [3, 6])])) (.pack [(2, [3, 6]), (40, [48, 240])])))))) (.branch 80 (.branch 240 (.branch 15 (.contra 15 [20, 80, 240]) (.branch 30 (.contra 20 [30, 80, 240]) (.branch 48 (.branch 40 (.contra 40 [48, 240]) (.branch 6 (.pack [(5, [6, 48, 80]), (4, [6, 20, 48, 80]), (6, [10, 20, 80, 240]), (2, [3, 6])]) (.pack [(4, [5, 20]), (2, [3, 10, 20, 80, 240])]))) (.pack [(4, [5, 20]), (24, [40, 80, 240]), (6, [10, 20, 80, 240])])))) (.branch 30 (.branch 48 (.contra 30 [48, 80]) (.branch 6 (.pack [(5, [6, 30]), (4, [6, 20, 30]), (2, [3, 6]), (6, [10, 15])]) (.branch 10 (.pack [(10, [15, 30]), (4, [5, 20]), (10, [24, 30, 40])]) (.pack [(4, [5, 20]), (15, [24, 40])])))) (.branch 48 (.branch 6 (.pack [(5, [6, 48, 80]), (4, [6, 20, 48, 80]), (2, [3, 6]), (6, [10, 15])]) (.branch 10 (.pack [(10, [15, 48, 80]), (4, [5, 20]), (10, [24, 40, 48, 80])]) (.pack [(4, [5, 20]), (15, [24, 40])]))) (.pack [(4, [5, 20]), (2, [3, 6]), (15, [24, 40])])))) (.branch 10 (.branch 30 (.branch 15 (.contra 10 [15, 30]) (.branch 6 (.pack [(5, [6, 30]), (4, [6, 20, 30]), (2, [3, 6]), (6, [10, 24, 40])]) (.branch 3 (.pack [(3, [4, 20, 30]), (3, [5, 10, 30]), (10, [24, 30, 40])]) (.pack [(4, [5, 20]), (10, [24, 30, 40])])))) (.branch 6 (.pack [(6, [10, 15]), (4, [5, 20]), (2, [3, 6]), (6, [10, 24, 40])]) (.pack [(4, [5, 20]), (40, [48, 240]), (2, [3, 10, 15])]))) (.branch 4 (.branch 5 (.contra 4 [5, 20]) (.branch 30 (.pack [(3, [4, 20, 30]), (4, [6, 20, 30]), (15, [24, 40])]) (.pack [(2, [3, 6]), (15, [24, 40])]))) (.branch 6 (.pack [(2, [3, 6]), (5, [6, 30]), (15, [24, 40])]) (.branch 40 (.pack [(15, [24, 40]), (40, [48, 240])]) (.pack [(15, [24, 48, 240])]))))))))) (.branch 10 (.branch 15 (.branch 6 (.contra 6 [10, 15]) (.branch 30 (.contra 10 [15, 30]) (.branch 12 (.branch 60 (.contra 10 [12, 60]) (.branch 4 (.contra 4 [10, 12, 15]) (.branch 80 (.pack [(10, [12, 80, 240]), (10, [15, 48, 80]), (2, [3, 10, 15]), (15, [24, 40])]) (.pack [(2, [3, 10, 15]), (15, [24, 40]), (10, [15, 48, 120, 240])])))) (.branch 40 (.branch 24 (.contra 15 [24, 40]) (.branch 120 (.contra 10 [15, 40, 120]) (.branch 48 (.pack [(40, [48, 240]), (10, [15, 48, 80]), (2, [3, 10, 15])]) (.pack [(2, [3, 10, 15]), (60, [80, 240])])))) (.branch 48 (.branch 80 (.contra 10 [15, 48, 80]) (.pack [(2, [3, 10, 15]), (48, [60, 240]), (4, [5, 24, 120])])) (.pack [(2, [3, 10, 15]), (60, [80, 240]), (4, [5, 24, 120])])))))) (.branch 24 (.branch 40 (.branch 60 (.contra 24 [40, 60]) (.branch 6 (.contra 6 [10, 24, 40]) (.branch 30 (.contra 10 [24, 30, 40]) (.branch 80 (.pack [(24, [40, 80, 240]), (10, [24, 40, 48, 80]), (2, [3, 10, 24, 40]), (4, [10, 12, 24, 40])]) (.pack [(40, [48, 240]), (2, [3, 10, 24, 40]), (4, [10, 12, 24, 40])]))))) (.branch 48 (.branch 240 (.pack [(6, [10, 24, 48, 240]), (48, [60, 240]), (10, [24, 30, 48, 240]), (2, [3, 10, 24, 48, 240]), (4, [10, 12, 24, 48, 240]), (48, [80, 120])]) (.branch 120 (.branch 30 (.contra 24 [30, 120]) (.branch 80 (.contra 48 [80, 120]) (.branch 12 (.pack [(10, [12, 60]), (4, [5, 24, 120]), (2, [3, 6])]) (.pack [(4, [5, 24, 120]), (6, [10, 24, 60, 120])])))) (.branch 5 (.branch 30 (.pack [(5, [6, 30]), (30, [48, 80]), (3, [5, 10, 30]), (4, [5, 30, 60])]) (.branch 80 (.pack [(5, [6, 48, 80]), (3, [5, 10, 48, 80]), (4, [5, 48, 60, 80])]) (.pack [(10, [12, 60]), (2, [3, 6])]))) (.pack [(30, [48, 80]), (10, [12, 60]), (2, [3, 6])])))) (.branch 12 (.branch 60 (.contra 10 [12, 60]) (.branch 4 (.pack [(4, [6, 12]), (3, [4, 12]), (10, [12, 80, 240]), (24, [30, 120])]) (.pack [(10, [12, 80, 240]), (24, [30, 120]), (2, [3, 6])]))) (.branch 120 (.pack [(24, [30, 120]), (80, [120, 240]), (6, [10, 24, 60, 120]), (4, [5, 24, 120])]) (.branch 5 (.branch 30 (.pack [(5, [6, 30]), (3, [5, 10, 30]), (4, [5, 30, 60])]) (.pack [(2, [3, 6]), (60, [80, 240])])) (.pack [(2, [3, 6]), (60, [80, 240])])))))) (.branch 80 (.branch 240 (.pack [(10, [12, 80, 240]), (60, [80, 240]), (80, [120, 240]), (40, [48, 240]), (2, [3, 6]), (4, [5, 30, 80, 240])]) (.branch 48 (.branch 30 (.contra 30 [48, 80]) (.branch 120 (.contra 48 [80, 120]) (.branch 5 (.pack [(5, [6, 48, 80]), (3, [5, 10, 48, 80]), (4, [5, 48, 60, 80])]) (.pack [(10, [12, 60]), (2, [3, 6])])))) (.branch 12 (.branch 60 (.contra 10 [12, 60]) (.branch 3 (.pack [(3, [4, 12]), (2, [3, 6]), (3, [5, 10, 30])]) (.pack [(4, [6, 12]), (30, [40, 120])]))) (.branch 5 (.branch 30 (.pack [(5, [6, 30]), (3, [5, 10, 30]), (4, [5, 30, 60]), (30, [40, 120])]) (.pack [(2, [3, 6]), (40, [60, 120])])) (.pack [(2, [3, 6]), (30, [40, 120])]))))) (.branch 60 (.pack [(10, [12, 60]), (48, [60, 240]), (40, [60, 120]), (2, [3, 6]), (4, [5, 30, 60])]) (.branch 3 (.pack [(3, [4, 12]), (2, [3, 6]), (3, [5, 10, 30]), (40, [48, 240])]) (.branch 6 (.pack [(4, [6, 12]), (5, [6, 30]), (40, [48, 240])]) (.branch 40 (.pack [(30, [40, 120]), (40, [48, 240])]) (.pack [(30, [48, 120, 240])])))))))) (.branch 120 (.branch 80 (.branch 48 (.contra 48 [80, 120]) (.branch 240 (.contra 80 [120, 240]) (.branch 24 (.branch 30 (.contra 24 [30, 120]) (.branch 60 (.pack [(24, [40, 60]), (15, [24, 60, 120]), (4, [5, 24, 120]), (2, [3, 6])]) (.pack [(15, [24, 40]), (4, [5, 24, 120]), (2, [3, 6])]))) (.branch 40 (.pack [(30, [40, 120]), (40, [60, 120]), (5, [6, 40, 120]), (3, [4, 12])]) (.branch 4 (.branch 12 (.pack [(3, [4, 12]), (4, [6, 12]), (12, [15, 60])]) (.pack [(2, [3, 6]), (4, [5, 30, 60])])) (.pack [(2, [3, 6]), (12, [15, 60])])))))) (.branch 40 (.pack [(30, [40, 120]), (40, [60, 120]), (40, [48, 240]), (15, [24, 40]), (5, [6, 40, 120]), (3, [4, 12])]) (.branch 24 (.branch 30 (.contra 24 [30, 120]) (.branch 15 (.pack [(15, [24, 60, 120]), (15, [24, 48, 240]), (4, [5, 24, 120]), (2, [3, 6])]) (.pack [(4, [5, 24, 120]), (48, [60, 240]), (2, [3, 6])]))) (.branch 6 (.pack [(2, [3, 6]), (5, [6, 30]), (4, [6, 12]), (48, [60, 240])]) (.branch 60 (.pack [(48, [60, 240]), (12, [15, 60]), (4, [5, 30, 60])]) (.pack [(3, [4, 12]), (30, [48, 120, 240])])))))) (.branch 60 (.branch 240 (.pack [(48, [60, 240]), (60, [80, 240]), (24, [40, 60]), (12, [15, 60]), (2, [3, 6]), (4, [5, 30, 60])]) (.branch 4 (.branch 15 (.pack [(12, [15, 60]), (3, [4, 15, 60]), (4, [6, 15, 60]), (15, [24, 40]), (4, [5, 30, 60])]) (.branch 5 (.pack [(4, [5, 30, 60]), (24, [40, 60]), (3, [4, 12]), (4, [5, 48, 60, 80])]) (.pack [(24, [40, 60]), (3, [4, 12]), (30, [48, 80])]))) (.pack [(24, [40, 60]), (12, [15, 60]), (2, [3, 6]), (30, [48, 80])]))) (.branch 80 (.branch 240 (.branch 48 (.pack [(40, [48, 240]), (30, [48, 80]), (15, [24, 48, 240]), (5, [6, 48, 80]), (3, [4, 12])]) (.pack [(24, [40, 80, 240]), (12, [15, 80, 240]), (2, [3, 6]), (4, [5, 30, 80, 240])])) (.branch 6 (.pack [(2, [3, 6]), (4, [6, 12]), (5, [6, 30]), (15, [24, 40])]) (.pack [(30, [48, 80]), (3, [4, 12]), (15, [24, 40])]))) (.branch 6 (.pack [(5, [6, 30]), (2, [3, 6]), (4, [6, 12]), (15, [24, 40])]) (.branch 40 (.pack [(15, [24, 40]), (40, [48, 240]), (3, [4, 12])]) (.pack [(3, [4, 12]), (15, [24, 48, 240])]))))))))))

theorem cert_M240_d240_ok : checkCert 240 (prefixDivs divs240 240) [] (some 9) cert_M240_d240 = true := by
  decide

theorem bound_M240_d240 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs240 240) :
    S.length ≤ 9 := by
  have hU : (prefixDivs divs240 240).Nodup := by decide
  have h1 := length_le_countP_of_subset S (prefixDivs divs240 240) hnd hsub
  have h2 := checkCert_sound 240 S huff cert_M240_d240 (prefixDivs divs240 240) [] (some 9) hU (by simp) cert_M240_d240_ok
  exact Nat.le_trans h1 h2

theorem prefix_profile_bound_M240 (d : Nat) (hd : d ∈ divs240)
    (S : List Nat) (huff : UnitFractionFree S) (hnd : S.Nodup)
    (hsub : ∀ x ∈ S, x ∈ prefixDivs divs240 d) :
    S.length ≤ profile240 d := by
  unfold divs240 at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound_M240_d1 S huff hnd hsub
  · exact bound_M240_d2 S huff hnd hsub
  · exact bound_M240_d3 S huff hnd hsub
  · exact bound_M240_d4 S huff hnd hsub
  · exact bound_M240_d6 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M240_d6 S huff hnd hsub
  · exact bound_M240_d8 S huff hnd hsub
  · exact bound_M240_d15 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M240_d15 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M240_d15 S huff hnd hsub
  · exact bound_M240_d20 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M240_d20 S huff hnd hsub
  · exact bound_M240_d240 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M240_d240 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M240_d240 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M240_d240 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M240_d240 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M240_d240 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M240_d240 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M240_d240 S huff hnd hsub

def witnessM240 : List Nat := [1, 2, 3, 4, 5, 8, 10, 16, 60]

theorem witness_M240_valid :
    UnitFractionFree witnessM240 ∧ witnessM240.Nodup ∧ witnessM240.length = 9 ∧
    (∀ x ∈ witnessM240, x ∈ divs240) := by
  have hw := checkWitnessUFF_sound 240 witnessM240 (by decide)
  exact ⟨hw.1, hw.2, by decide, by decide⟩

def cM240 : PosRat := baseDensity primePowers240
theorem cM240_eq : PosRat.eqv cM240 ⟨10, 31, by decide⟩ := by
  unfold PosRat.eqv cM240 primePowers240
  decide

theorem density_norm_M240 :
    PosRat.eqv (PosRat.mul cM240 (weightedRecipDiffSum (divs240.map (fun d => (d, (prefixDivs divs240 d).length))))) ⟨1, 1, by decide⟩ := by
  unfold PosRat.eqv cM240 primePowers240 divs240
  decide

def densityM240 : PosRat := PosRat.mul cM240 (weightedRecipDiffSum profileList240)
theorem density_bound_M240 : PosRat.eqv densityM240 ⟨209, 248, by decide⟩ := by
  unfold PosRat.eqv densityM240 cM240 primePowers240 profileList240 divs240
  decide

/-! ## Strict Monotone Improvement Across M = 12, 60, 240 -/

theorem density_strict_monotone :
    PosRat.lt ⟨209, 248, by decide⟩ ⟨145, 168, by decide⟩ ∧
    PosRat.lt ⟨145, 168, by decide⟩ ⟨25, 28, by decide⟩ ∧
    PosRat.lt ⟨25, 28, by decide⟩ ⟨1, 1, by decide⟩ := by
  unfold PosRat.lt
  decide

end Erdos301DivisorBlockPrototype

#print axioms Erdos301DivisorBlockPrototype.prefix_profile_bound_M12
#print axioms Erdos301DivisorBlockPrototype.density_bound_M12
#print axioms Erdos301DivisorBlockPrototype.witness_M12_valid
#print axioms Erdos301DivisorBlockPrototype.divisor_block_decomp_M12
#print axioms Erdos301DivisorBlockPrototype.divisor_block_unique_M12
#print axioms Erdos301DivisorBlockPrototype.divs12_complete
#print axioms Erdos301DivisorBlockPrototype.density_norm_M12
#print axioms Erdos301DivisorBlockPrototype.prefix_profile_bound_M60
#print axioms Erdos301DivisorBlockPrototype.density_bound_M60
#print axioms Erdos301DivisorBlockPrototype.witness_M60_valid
#print axioms Erdos301DivisorBlockPrototype.divisor_block_decomp_M60
#print axioms Erdos301DivisorBlockPrototype.divisor_block_unique_M60
#print axioms Erdos301DivisorBlockPrototype.divs60_complete
#print axioms Erdos301DivisorBlockPrototype.density_norm_M60
#print axioms Erdos301DivisorBlockPrototype.prefix_profile_bound_M240
#print axioms Erdos301DivisorBlockPrototype.density_bound_M240
#print axioms Erdos301DivisorBlockPrototype.witness_M240_valid
#print axioms Erdos301DivisorBlockPrototype.divisor_block_decomp_M240
#print axioms Erdos301DivisorBlockPrototype.divisor_block_unique_M240
#print axioms Erdos301DivisorBlockPrototype.divs240_complete
#print axioms Erdos301DivisorBlockPrototype.density_norm_M240
#print axioms Erdos301DivisorBlockPrototype.unitFractionFree_pullback
#print axioms Erdos301DivisorBlockPrototype.density_strict_monotone
