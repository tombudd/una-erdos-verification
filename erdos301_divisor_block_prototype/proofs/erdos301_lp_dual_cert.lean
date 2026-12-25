/-
  Erdős Problem #301 — LP-Dual Divisor-Block Reference Prototype (Standalone Lean 4.32.2)

  AUTHORSHIP & GOVERNANCE PROVENANCE (Founder Rule 2026-12-16):
    Externally assisted reference prototype generated strictly outside
    <local-workstation-path> for independent inspection and native reimplementation
    by UNA-1 / Apollo. Zero LLMs, zero Mathlib, zero sorry, zero ofReduceBool.

  Certified asymptotic upper bounds:
    M = 360: c_360 = 4/13, C_360 = 163/195 (~0.83589744), rels = 310, nodes = 807 (dual leaves = 146)
    M = 720: c_720 = 120/403, C_720 = 77/93 (~0.82795699), rels = 704, nodes = 5847 (dual leaves = 966)
-/

namespace Erdos301LPDualPrototype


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

def sumUnits : (bs : List Nat) → (∀ b ∈ bs, 0 < b) → PosRat
  | [], _ => PosRat.zero
  | b :: rest, hpos =>
      PosRat.add
        (PosRat.unit b (hpos b (by simp)))
        (sumUnits rest (fun x hx => hpos x (by simp [hx])))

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
  have hscaled_len : 2 ≤ scaled.length := by simpa [scaled] using hlen
  have hscaled_mem : ∀ x ∈ scaled, x ∈ A := by
    intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨b, hb, rfl⟩; exact hmap b (hbs b hb)
  have hma_not : m * a ∉ scaled := by
    intro hmem; rw [List.mem_map] at hmem; rcases hmem with ⟨b, hb, hmb⟩
    have hba : b = a := Nat.eq_of_mul_eq_mul_left hm hmb; subst hba; exact ha_not hb
  have hma_pos : 0 < m * a := Nat.mul_pos hm ha_pos
  have hs_pos : ∀ x ∈ scaled, 0 < x := by
    intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨b, hb, rfl⟩; exact Nat.mul_pos hm (hbs_pos b hb)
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
      have := congrArg (· * a) h2; simpa [Nat.one_mul] using this
    grind
  have hden_pos : 0 < (sumUnits bs hbs_pos).den := (sumUnits bs hbs_pos).den_pos
  have h3' : 1 * (sumUnits scaled hs_pos).den * (sumUnits bs hbs_pos).den =
      (sumUnits scaled hs_pos).num * (m * a) * (sumUnits bs hbs_pos).den := by
    simpa [Nat.one_mul] using h3.symm
  exact Nat.eq_of_mul_eq_mul_right hden_pos h3'

def sumQuot (M : Nat) : List Nat → Nat
  | [] => 0
  | b :: rest => M / b + sumQuot M rest

theorem sumUnits_eq_sumQuot_div_M (M : Nat) (hM : 0 < M) :
    ∀ (bs : List Nat) (hpos : ∀ b ∈ bs, 0 < b) (_ : ∀ b ∈ bs, M % b = 0),
      PosRat.eqv (sumUnits bs hpos) ⟨sumQuot M bs, M, hM⟩
  | [], _, _ => by unfold sumUnits sumQuot PosRat.eqv PosRat.zero; simp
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

def listNodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNodupB xs

theorem listNodupB_true_iff : ∀ (xs : List Nat), listNodupB xs = true ↔ xs.Nodup
  | [] => by simp [listNodupB]
  | x :: xs => by simp [listNodupB, List.nodup_cons, listNodupB_true_iff xs]

def isValidRel (M a : Nat) (bs : List Nat) : Bool :=
  (0 < M) && (0 < a) && (M % a == 0) && (2 ≤ bs.length) &&
  listNodupB bs && !(bs.contains a) &&
  bs.all (fun b => (0 < b) && (M % b == 0)) &&
  (M / a == sumQuot M bs)

theorem isValidRel_nodup (M a : Nat) (bs : List Nat) (hvalid : isValidRel M a bs = true) :
    (a :: bs).Nodup := by
  unfold isValidRel at hvalid
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    beq_iff_eq, List.all_eq_true, List.contains_eq_mem] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hndB⟩, ha_not⟩, _⟩, _⟩
  rw [List.nodup_cons]
  exact ⟨by simpa using ha_not, (listNodupB_true_iff bs).mp hndB⟩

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

/-! ## Indexed Hybrid Certificate Checker (RelTree + contra / triv / pack / dual / branch) -/

inductive RelTree where
  | empty
  | leaf (r : Nat × List Nat)
  | node (l r : RelTree)

def RelTree.get : RelTree → Nat → Option (Nat × List Nat)
  | .empty, _ => none
  | .leaf r, _ => some r
  | .node l r, idx =>
      if idx % 2 == 0 then l.get (idx / 2) else r.get (idx / 2)

def RelTree.valid (M : Nat) : RelTree → Bool
  | .empty => true
  | .leaf r => isValidRel M r.1 r.2
  | .node l r => l.valid M && r.valid M

theorem RelTree.valid_get (M : Nat) :
    ∀ (t : RelTree) (idx : Nat) (a : Nat) (bs : List Nat),
      t.valid M = true → t.get idx = some (a, bs) → isValidRel M a bs = true
  | .empty, _, _, _, _, hget => by simp [RelTree.get] at hget
  | .leaf r, _, a, bs, hval, hget => by
      simp only [RelTree.get, Option.some.injEq] at hget
      subst hget
      exact hval
  | .node l r, idx, a, bs, hval, hget => by
      unfold RelTree.valid at hval
      simp only [Bool.and_eq_true] at hval
      unfold RelTree.get at hget
      cases hmod : (idx % 2 == 0)
      · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at hget
        exact RelTree.valid_get M r (idx / 2) a bs hval.2 hget
      · simp only [hmod, ↓reduceIte] at hget
        exact RelTree.valid_get M l (idx / 2) a bs hval.1 hget

inductive IndexedCert where
  | contra (idx : Nat)
  | triv
  | pack (idxs : List Nat)
  | dual (K : Nat) (widxs : List (Nat × Nat))
  | branch (x : Nat) (cIn cOut : IndexedCert)

def checkIndexedPack (rels : RelTree) (U A used : List Nat) : List Nat → Bool
  | [] => true
  | idx :: rest =>
      match rels.get idx with
      | none => false
      | some (a, bs) =>
          let e := a :: bs
          let proj := e.filter (fun y => U.contains y)
          e.all (fun y => A.contains y || U.contains y) &&
          (0 < proj.length) &&
          proj.all (fun y => !(used.contains y)) &&
          checkIndexedPack rels U A (proj ++ used) rest

def checkDualRels (rels : RelTree) (U A : List Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (_w, idx) :: rest =>
      match rels.get idx with
      | none => false
      | some (a, bs) =>
          let e := a :: bs
          let proj := e.filter (fun y => U.contains y)
          e.all (fun y => A.contains y || U.contains y) &&
          (0 < proj.length) &&
          checkDualRels rels U A rest

def covOf (rels : RelTree) (u : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (w, idx) :: rest =>
      let add := match rels.get idx with
        | some (a, bs) => if (a :: bs).contains u then w else 0
        | none => 0
      add + covOf rels u rest

def slackSum (rels : RelTree) (K : Nat) (widxs : List (Nat × Nat)) : List Nat → Nat
  | [] => 0
  | u :: us => (K - covOf rels u widxs) + slackSum rels K widxs us

def dualRhsRels (rels : RelTree) (U : List Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (w, idx) :: rest =>
      let term := match rels.get idx with
        | some (a, bs) => w * (((a :: bs).filter (fun y => U.contains y)).length - 1)
        | none => 0
      term + dualRhsRels rels U rest

def checkIndexedCert (rels : RelTree) (U A : List Nat) : Option Nat → IndexedCert → Bool
  | _, .contra idx =>
      match rels.get idx with
      | none => false
      | some (a, bs) => (a :: bs).all (fun y => A.contains y)
  | none, _ => false
  | some B, .triv => U.length ≤ B
  | some B, .pack idxs =>
      checkIndexedPack rels U A [] idxs && (U.length ≤ B + idxs.length)
  | some B, .dual K widxs =>
      (0 < K) &&
      checkDualRels rels U A widxs &&
      (slackSum rels K widxs U + dualRhsRels rels U widxs < K * (B + 1))
  | some B, .branch x cIn cOut =>
      U.contains x &&
      let U' := U.filter (fun y => y != x)
      let nextB := if B == 0 then none else some (B - 1)
      checkIndexedCert rels U' (x :: A) nextB cIn &&
      checkIndexedCert rels U' A (some B) cOut

def countP (p : Nat → Bool) (xs : List Nat) : Nat := (xs.filter p).length

theorem countP_le_length (p : Nat → Bool) (xs : List Nat) : countP p xs ≤ xs.length := by
  unfold countP; exact List.length_filter_le p xs

theorem countP_filter_ne_of_nodup (p : Nat → Bool) (x : Nat) :
    ∀ (xs : List Nat), xs.Nodup → x ∈ xs →
      countP p xs = (if p x then 1 else 0) + countP p (xs.filter (fun y => y != x))
  | [], _, hx => by simp at hx
  | y :: ys, hnd, hx => by
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hx with rfl | hmem
      · have hfilt : ys.filter (fun z => z != x) = ys := by
          apply List.filter_eq_self.mpr
          intro z hz; simp only [bne_iff_ne, ne_eq]; intro hzx; subst hzx; exact hnd.1 hz
        unfold countP
        rw [List.filter_cons]
        have hne : (x != x) = false := bne_self_eq_false x
        rw [List.filter_cons, hne]
        simp only [Bool.false_eq_true, ↓reduceIte, hfilt]
        cases hp : p x
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        · simp only [↓reduceIte, List.length_cons]; omega
      · have hyx : y ≠ x := fun h => hnd.1 (h ▸ hmem)
        have hyxB : (y != x) = true := bne_iff_ne.mpr hyx
        have ih := countP_filter_ne_of_nodup p x ys hnd.2 hmem
        unfold countP at ih ⊢
        rw [List.filter_cons, List.filter_cons, hyxB]
        simp only [↓reduceIte, List.filter_cons]
        cases hp : p y
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
        · simp only [↓reduceIte, List.length_cons]; omega

theorem length_filter_not_add_filter (p : Nat → Bool) :
    ∀ (xs : List Nat), (xs.filter (fun y => !(p y))).length + (xs.filter p).length = xs.length
  | [] => by simp
  | y :: ys => by
      have ih := length_filter_not_add_filter p ys
      cases hp : p y <;> simp [hp] <;> omega

theorem count_missing_ge_of_nodup_subset :
    ∀ (miss U : List Nat), miss.Nodup → (∀ y ∈ miss, y ∈ U) → miss.length ≤ U.length
  | [], _, _, _ => Nat.zero_le _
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
      simp only [List.length_cons]; omega

theorem length_perm_eq :
    ∀ (xs ys : List Nat), xs.Nodup → ys.Nodup → (∀ z, z ∈ xs ↔ z ∈ ys) → xs.length = ys.length
  | [], ys, _, _, hiff => by
      cases ys with
      | nil => rfl
      | cons y _ => exact absurd ((hiff y).mpr (by simp)) (by simp)
  | x :: xs, ys, hndx, hndy, hiff => by
      rw [List.nodup_cons] at hndx
      have hxy : x ∈ ys := (hiff x).mp (by simp)
      have hnd_er : (ys.erase x).Nodup := List.Nodup.erase x hndy
      have hiff' : ∀ z, z ∈ xs ↔ z ∈ ys.erase x := by
        intro z
        constructor
        · intro hz
          have hzx : z ≠ x := fun h => hndx.1 (h ▸ hz)
          exact (List.mem_erase_of_ne hzx).mpr ((hiff z).mp (by simp [hz]))
        · intro hz
          have hzx : z ≠ x := (List.Nodup.mem_erase_iff hndy).mp hz |>.1
          have hzy : z ∈ ys := List.mem_of_mem_erase hz
          rcases List.mem_cons.mp ((hiff z).mpr hzy) with rfl | hmem
          · exact absurd rfl hzx
          · exact hmem
      have ih := length_perm_eq xs (ys.erase x) hndx.2 hnd_er hiff'
      have hlen_er : (ys.erase x).length = ys.length - 1 := List.length_erase_of_mem hxy
      have hpos : 0 < ys.length := List.length_pos_of_mem hxy
      simp only [List.length_cons]; omega

theorem checkIndexedPack_extract_missing (M : Nat) (rels : RelTree) (U A S : List Nat)
    (hrels : rels.valid M = true)
    (huff : UnitFractionFree S)
    (hA : ∀ a ∈ A, a ∈ S) :
    ∀ (idxs : List Nat) (used : List Nat),
      checkIndexedPack rels U A used idxs = true →
      ∃ miss : List Nat,
        miss.length = idxs.length ∧
        miss.Nodup ∧
        (∀ y ∈ miss, y ∈ U ∧ y ∉ S ∧ y ∉ used)
  | [], _, _ => ⟨[], rfl, List.nodup_nil, by simp⟩
  | idx :: rest, used, hcp => by
      unfold checkIndexedPack at hcp
      cases hget : rels.get idx with
      | none => simp [hget] at hcp
      | some r =>
          rcases r with ⟨a, bs⟩
          simp only [hget, Bool.and_eq_true] at hcp
          rcases hcp with ⟨⟨⟨hAU_raw, _hproj_pos⟩, hdisj_raw⟩, hrest⟩
          have hvalid : isValidRel M a bs = true := RelTree.valid_get M rels idx a bs hrels hget
          have hAU : ∀ y ∈ (a :: bs), y ∈ A ∨ y ∈ U := by
            simp only [List.all_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hAU_raw
            exact hAU_raw
          have hdisj : ∀ y ∈ (a :: bs).filter (fun z => U.contains z), y ∉ used := by
            intro y hy
            have h1 := List.all_eq_true.mp hdisj_raw y hy
            simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
            exact h1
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
          rcases checkIndexedPack_extract_missing M rels U A S hrels huff hA rest
            ((a :: bs).filter (fun z => U.contains z) ++ used) hrest with
            ⟨miss', hlen', hnd', hprop'⟩
          refine ⟨y :: miss', by simp [hlen'], ?_, ?_⟩
          · rw [List.nodup_cons]
            refine ⟨?_, hnd'⟩
            intro hy_in
            exact (hprop' y hy_in).2.2 (List.mem_append_left used hy_proj)
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact ⟨hyU, hy_notS, hy_notUsed⟩
            · have hp := hprop' z hz'
              exact ⟨hp.1, hp.2.1, fun h => hp.2.2 (List.mem_append_right _ h)⟩

/-! ### Exact Integer LP-Dual Soundness Lemmas -/

def sumCovList (rels : RelTree) (widxs : List (Nat × Nat)) : List Nat → Nat
  | [] => 0
  | u :: us => covOf rels u widxs + sumCovList rels widxs us

theorem K_mul_countP_le_slack_add_cov (rels : RelTree) (K : Nat)
    (widxs : List (Nat × Nat)) (S : List Nat) :
    ∀ (U : List Nat),
      K * countP (fun x => S.contains x) U ≤
        slackSum rels K widxs U + sumCovList rels widxs (U.filter (fun x => S.contains x))
  | [] => by simp [countP, slackSum, sumCovList]
  | u :: us => by
      have ih := K_mul_countP_le_slack_add_cov rels K widxs S us
      unfold countP at ih ⊢
      simp only [List.filter_cons, slackSum]
      cases hSu : S.contains u
      · simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [↓reduceIte, List.length_cons, sumCovList]
        have hstep : K ≤ (K - covOf rels u widxs) + covOf rels u widxs := by omega
        have hmul : K * ((us.filter (fun x => S.contains x)).length + 1) =
            K * (us.filter (fun x => S.contains x)).length + K := by
          rw [Nat.mul_add, Nat.mul_one]
        omega

theorem sumCovList_cons_rel (rels : RelTree) (w idx : Nat) (rest : List (Nat × Nat)) :
    ∀ (xs : List Nat),
      sumCovList rels ((w, idx) :: rest) xs =
        (match rels.get idx with
         | some (a, bs) => w * countP (fun u => (a :: bs).contains u) xs
         | none => 0) + sumCovList rels rest xs
  | [] => by
      cases hget : rels.get idx <;> simp [sumCovList, countP]
  | x :: xs => by
      have ih := sumCovList_cons_rel rels w idx rest xs
      simp only [sumCovList, covOf, countP]
      rw [ih]
      cases hget : rels.get idx with
      | none =>
          simp only [Nat.zero_add]
      | some r =>
          rcases r with ⟨a, bs⟩
          simp only [List.filter_cons, countP]
          cases hc : (a :: bs).contains x
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            exact Nat.add_left_comm _ _ _
          · simp only [↓reduceIte, List.length_cons]
            rw [Nat.mul_add, Nat.mul_one]
            omega

theorem countP_rel_swap (U S e : List Nat) (hndU : U.Nodup) (hnde : e.Nodup) :
    countP (fun u => e.contains u) (U.filter (fun x => S.contains x)) =
      countP (fun y => S.contains y) (e.filter (fun y => U.contains y)) := by
  unfold countP
  apply length_perm_eq
  · exact nodup_filter _ _ (nodup_filter _ U hndU)
  · exact nodup_filter _ _ (nodup_filter _ e hnde)
  · intro z
    simp only [List.mem_filter, List.contains_eq_mem, decide_eq_true_eq]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h3, h1⟩, h2⟩, fun ⟨⟨h3, h1⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

theorem countP_proj_le_sub_one (M a : Nat) (bs U A S : List Nat)
    (hvalid : isValidRel M a bs = true)
    (huff : UnitFractionFree S)
    (hA : ∀ x ∈ A, x ∈ S)
    (hAU : ∀ y ∈ (a :: bs), y ∈ A ∨ y ∈ U) :
    countP (fun y => S.contains y) ((a :: bs).filter (fun y => U.contains y)) ≤
      ((a :: bs).filter (fun y => U.contains y)).length - 1 := by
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
  let proj := (a :: bs).filter (fun z => U.contains z)
  have hy_not_in : y ∈ proj.filter (fun z => !(S.contains z)) := by
    simp [proj, List.mem_filter, hy_mem, hyU, hy_notS]
  have hpos_not : 0 < (proj.filter (fun z => !(S.contains z))).length :=
    List.length_pos_of_mem hy_not_in
  have hpart := length_filter_not_add_filter (fun z => S.contains z) proj
  unfold countP
  change (proj.filter (fun z => S.contains z)).length ≤ proj.length - 1
  omega

theorem sumCovList_le_dualRhsRels (M : Nat) (rels : RelTree) (U A S : List Nat)
    (hrels : rels.valid M = true)
    (hndU : U.Nodup)
    (huff : UnitFractionFree S)
    (hA : ∀ x ∈ A, x ∈ S) :
    ∀ (widxs : List (Nat × Nat)),
      checkDualRels rels U A widxs = true →
      sumCovList rels widxs (U.filter (fun x => S.contains x)) ≤ dualRhsRels rels U widxs
  | [], _ => by
      have h0 : ∀ xs : List Nat, sumCovList rels [] xs = 0 := by
        intro xs; induction xs with
        | nil => rfl
        | cons _ _ ih => simp [sumCovList, covOf, ih]
      simp [h0, dualRhsRels]
  | (w, idx) :: rest, hchk => by
      unfold checkDualRels at hchk
      cases hget : rels.get idx with
      | none => simp [hget] at hchk
      | some r =>
          rcases r with ⟨a, bs⟩
          simp only [hget, Bool.and_eq_true] at hchk
          rcases hchk with ⟨⟨hAU_raw, _hpos⟩, hrest⟩
          have hAU : ∀ y ∈ (a :: bs), y ∈ A ∨ y ∈ U := by
            simp only [List.all_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hAU_raw
            exact hAU_raw
          have hvalid : isValidRel M a bs = true := RelTree.valid_get M rels idx a bs hrels hget
          have hnde : (a :: bs).Nodup := isValidRel_nodup M a bs hvalid
          have hswap := countP_rel_swap U S (a :: bs) hndU hnde
          have hle1 := countP_proj_le_sub_one M a bs U A S hvalid huff hA hAU
          have ih := sumCovList_le_dualRhsRels M rels U A S hrels hndU huff hA rest hrest
          rw [sumCovList_cons_rel]
          unfold dualRhsRels
          simp only [hget]
          rw [hswap]
          have hmul : w * countP (fun y => S.contains y) ((a :: bs).filter (fun y => U.contains y)) ≤
              w * (((a :: bs).filter (fun y => U.contains y)).length - 1) :=
            Nat.mul_le_mul_left w hle1
          exact Nat.add_le_add hmul ih

theorem checkIndexedCert_sound (M : Nat) (rels : RelTree) (S : List Nat)
    (hrels : rels.valid M = true)
    (huff : UnitFractionFree S) :
    ∀ (c : IndexedCert) (U A : List Nat) (B : Option Nat),
      U.Nodup →
      (∀ a ∈ A, a ∈ S) →
      checkIndexedCert rels U A B c = true →
      match B with
      | none => False
      | some b => countP (fun x => S.contains x) U ≤ b
  | .contra idx, U, A, B, _hnd, hA, hchk => by
      unfold checkIndexedCert at hchk
      cases hget : rels.get idx with
      | none => simp [hget] at hchk
      | some r =>
          rcases r with ⟨a, bs⟩
          simp only [hget, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
          have hvalid := RelTree.valid_get M rels idx a bs hrels hget
          exact False.elim (isValidRel_sound M a bs S hvalid huff
            (hA a (hchk a (by simp))) (fun b hb => hA b (hchk b (by simp [hb]))))
  | .triv, _, _, none, _, _, hchk => by unfold checkIndexedCert at hchk; simp at hchk
  | .triv, U, _, some b, _, _, hchk => by
      unfold checkIndexedCert at hchk
      simp only [decide_eq_true_eq] at hchk
      exact Nat.le_trans (countP_le_length _ U) hchk
  | .pack _, _, _, none, _, _, hchk => by unfold checkIndexedCert at hchk; simp at hchk
  | .pack idxs, U, A, some b, _, hA, hchk => by
      unfold checkIndexedCert at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨hcp, hbound⟩
      rcases checkIndexedPack_extract_missing M rels U A S hrels huff hA idxs [] hcp with
        ⟨miss, hmlen, hmnd, hmprop⟩
      have hsub : ∀ y ∈ miss, y ∈ U.filter (fun z => !(S.contains z)) := by
        intro y hy; have hp := hmprop y hy; simp [List.mem_filter, hp.1, hp.2.1]
      have hle_miss := count_missing_ge_of_nodup_subset miss _ hmnd hsub
      have hpart := length_filter_not_add_filter (fun z => S.contains z) U
      unfold countP; omega
  | .dual _ _, _, _, none, _, _, hchk => by unfold checkIndexedCert at hchk; simp at hchk
  | .dual K widxs, U, A, some b, hnd, hA, hchk => by
      unfold checkIndexedCert at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hK, hdr⟩, hlt⟩
      have h1 := K_mul_countP_le_slack_add_cov rels K widxs S U
      have h2 := sumCovList_le_dualRhsRels M rels U A S hrels hnd huff hA widxs hdr
      have hlt' : K * countP (fun x => S.contains x) U < K * (b + 1) := by omega
      have hlt'' : countP (fun x => S.contains x) U < b + 1 := Nat.lt_of_mul_lt_mul_left hlt'
      omega
  | .branch _ _ _, _, _, none, _, _, hchk => by unfold checkIndexedCert at hchk; simp at hchk
  | .branch x cIn cOut, U, A, some b, hnd, hA, hchk => by
      unfold checkIndexedCert at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨hxU_raw, hIn, hOut⟩
      have hxU : x ∈ U := by
        simp only [List.contains_eq_mem, decide_eq_true_eq] at hxU_raw; exact hxU_raw
      clear hxU_raw
      have hnd' : (U.filter (fun y => y != x)).Nodup := nodup_filter _ U hnd
      have hsplit := countP_filter_ne_of_nodup (fun z => S.contains z) x U hnd hxU
      by_cases hxS : x ∈ S
      · have hxB : S.contains x = true := by simp [hxS]
        have hA' : ∀ a ∈ (x :: A), a ∈ S := by
          intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
          · exact hxS
          · exact hA a ha'
        by_cases hb0 : b = 0
        · subst hb0
          simp only [beq_self_eq_true, ↓reduceIte] at hIn
          exact False.elim (checkIndexedCert_sound M rels S hrels huff cIn _ (x :: A) none hnd' hA' hIn)
        · have hbeq : (b == 0) = false := beq_false_of_ne hb0
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hIn
          have ih := checkIndexedCert_sound M rels S hrels huff cIn _ (x :: A) (some (b - 1)) hnd' hA' hIn
          rw [hsplit, hxB]; simp only [↓reduceIte]; omega
      · have hxB : S.contains x = false := by simp [hxS]
        have ih := checkIndexedCert_sound M rels S hrels huff cOut _ A (some b) hnd' hA hOut
        rw [hsplit, hxB]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih

theorem length_le_countP_of_subset (S U : List Nat) (hndS : S.Nodup) (hsub : ∀ x ∈ S, x ∈ U) :
    S.length ≤ countP (fun x => S.contains x) U := by
  unfold countP
  apply count_missing_ge_of_nodup_subset S (U.filter (fun x => S.contains x)) hndS
  intro x hx; simp [List.mem_filter, hsub x hx, hx]

theorem unitFractionFree_subset (S S' : List Nat) (huff : UnitFractionFree S) (hsub : ∀ x ∈ S', x ∈ S) :
    UnitFractionFree S' :=
  ⟨fun x hx => huff.1 x (hsub x hx),
   fun a ha bs hnd hlen hbs ha_not ha_pos hbs_pos heqv =>
     huff.2 a (hsub a ha) bs hnd hlen (fun b hb => hsub b (hbs b hb)) ha_not ha_pos hbs_pos heqv⟩

theorem bound_add_one (S U : List Nat) (x B : Nat)
    (huff : UnitFractionFree S) (hnd : S.Nodup)
    (hsub : ∀ y ∈ S, y ∈ U ∨ y = x)
    (hprev : ∀ S' : List Nat, UnitFractionFree S' → S'.Nodup → (∀ y ∈ S', y ∈ U) → S'.length ≤ B) :
    S.length ≤ B + 1 := by
  by_cases hx : x ∈ S
  · let S' := S.erase x
    have hsubS : ∀ y ∈ S', y ∈ S := fun y hy => List.mem_of_mem_erase hy
    have huff' : UnitFractionFree S' := unitFractionFree_subset S S' huff hsubS
    have hnd' : S'.Nodup := List.Nodup.erase x hnd
    have hsubU : ∀ y ∈ S', y ∈ U := by
      intro y hy
      have hne : y ≠ x := (List.Nodup.mem_erase_iff hnd).mp hy |>.1
      rcases hsub y (hsubS y hy) with hU | rfl
      · exact hU
      · exact absurd rfl hne
    have hle := hprev S' huff' hnd' hsubU
    have hlen : S'.length = S.length - 1 := List.length_erase_of_mem hx
    have hpos : 0 < S.length := List.length_pos_of_mem hx
    omega
  · have hsubU : ∀ y ∈ S, y ∈ U := by
      intro y hy
      rcases hsub y hy with hU | rfl
      · exact hU
      · exact absurd hy hx
    have hle := hprev S huff hnd hsubU
    omega

theorem branch_combine (S U : List Nat) (x B : Nat)
    (hnd : U.Nodup) (hxU : x ∈ U) (hB : 0 < B)
    (hIn : x ∈ S → countP (fun z => S.contains z) (U.filter (fun y => y != x)) ≤ B - 1)
    (hOut : x ∉ S → countP (fun z => S.contains z) (U.filter (fun y => y != x)) ≤ B) :
    countP (fun z => S.contains z) U ≤ B := by
  have hsplit := countP_filter_ne_of_nodup (fun z => S.contains z) x U hnd hxU
  by_cases hxS : x ∈ S
  · have hxB : S.contains x = true := by simp [hxS]
    have h1 := hIn hxS
    rw [hsplit, hxB]; simp only [↓reduceIte]; omega
  · have hxB : S.contains x = false := by simp [hxS]
    have h1 := hOut hxS
    rw [hsplit, hxB]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact h1

/-! ## Unique Divisor-Block Decomposition (Prime-Power Valuation Stripping) -/

def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ x y : Nat, p ∣ x * y → p ∣ x ∨ p ∣ y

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
      · subst hdk; intro hdvd; exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact noDivUpTo_sound p (k + 1) d h.2 hd (by omega)

def isPrimeB (p : Nat) : Bool := (1 < p) && noDivUpTo p (p - 1)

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
    have hcop : Nat.Coprime p x := by unfold Nat.Coprime; omega
    exact hcop.dvd_of_dvd_mul_left hdvd

theorem IsPrime.not_dvd_of_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    ¬ (p ∣ q) := by
  intro hdvd
  have hq_pos : 0 < q := by have := hq.1; omega
  have hp_gt : 1 < p := hp.1
  rcases hdvd with ⟨k, hk⟩
  have hk_pos : 0 < k := by
    apply Nat.pos_of_ne_zero; intro hz; rw [hz, Nat.mul_zero] at hk; omega
  have h1 : q ∣ p * k := ⟨1, by omega⟩
  rcases hq.2 p k h1 with hqp | hqk
  · have hle1 : p ≤ q := Nat.le_of_dvd hq_pos ⟨k, hk⟩
    have hle2 : q ≤ p := Nat.le_of_dvd (by omega) hqp
    exact hne (by omega)
  · have hle : q ≤ k := Nat.le_of_dvd hk_pos hqk
    have : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp_gt
    omega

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
          have := padicVal_mul_left p (x / p) hp.1 hx'; rwa [hmul] at this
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
            have := padicVal_mul_left p (y / p) hp.1 hy'; rwa [hmul] at this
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
      intro h; have hle := Nat.le_of_dvd Nat.one_pos h; have := hp.1; omega
  | k + 1 => by
      have hpos : 0 < p ^ k := Nat.pow_pos (by have := hp.1; omega)
      rw [Nat.pow_succ, Nat.mul_comm, padicVal_mul_left p (p ^ k) hp.1 hpos, padicVal_pow p hp k]
      omega

theorem padicVal_pow_ne (p q : Nat) (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    ∀ (k : Nat), padicVal p (q ^ k) = 0
  | 0 => by
      apply padicVal_eq_zero_of_not_dvd
      intro h; have hle := Nat.le_of_dvd Nat.one_pos h; have := hp.1; omega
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
    apply Nat.pos_of_ne_zero; intro hz; rw [hz, Nat.mul_zero] at hy; omega
  rw [padicVal_mul p hp x k hx hk]; omega

def stripPrime (p a n : Nat) : Nat × Nat :=
  let r := padicVal p n % (a + 1)
  let d := p ^ r
  (n / d, d)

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
      rw [hmul] at hstep; rw [Nat.pow_add, Nat.pow_one]; exact hstep
    · have hcond : ¬ (1 < p ∧ 0 < n ∧ n % p = 0) := fun h => hmod h.2.2
      rw [dif_neg hcond]; simp

theorem pow_le_dvd_of_pow_dvd (p r v n : Nat) (hrv : r ≤ v) (hdvd : p ^ v ∣ n) : p ^ r ∣ n :=
  Nat.dvd_trans (Nat.pow_dvd_pow p hrv) hdvd

theorem stripPrime_spec (p a n : Nat) (hp : IsPrime p) (hn : 0 < n) :
    (stripPrime p a n).1 * (stripPrime p a n).2 = n ∧
    (stripPrime p a n).2 ∣ p ^ a ∧
    0 < (stripPrime p a n).1 ∧
    padicVal p (stripPrime p a n).1 % (a + 1) = 0 ∧
    (∀ q : Nat, IsPrime q → q ≠ p → padicVal q (stripPrime p a n).1 = padicVal q n) := by
  unfold stripPrime; dsimp only
  have hp1 : 1 < p := hp.1
  have hr_le_v : padicVal p n % (a + 1) ≤ padicVal p n := Nat.mod_le _ _
  have hr_le_a : padicVal p n % (a + 1) ≤ a := by
    have hlt := Nat.mod_lt (padicVal p n) (Nat.add_pos_right a Nat.one_pos); omega
  have hdvd : p ^ (padicVal p n % (a + 1)) ∣ n :=
    pow_le_dvd_of_pow_dvd p _ _ n hr_le_v (pow_padicVal_dvd p hp1 n hn)
  have hmul : (n / p ^ (padicVal p n % (a + 1))) * p ^ (padicVal p n % (a + 1)) = n :=
    Nat.div_mul_cancel hdvd
  have hpos : 0 < n / p ^ (padicVal p n % (a + 1)) := by
    apply Nat.pos_of_ne_zero; intro hz; rw [hz, Nat.zero_mul] at hmul; omega
  have hd_pos : 0 < p ^ (padicVal p n % (a + 1)) := Nat.pow_pos (by omega)
  have hval_p : padicVal p (n / p ^ (padicVal p n % (a + 1))) % (a + 1) = 0 := by
    have hadd := padicVal_mul p hp _ _ hpos hd_pos
    rw [hmul, padicVal_pow p hp] at hadd
    have hdivmod : (a + 1) * (padicVal p n / (a + 1)) + padicVal p n % (a + 1) = padicVal p n :=
      Nat.div_add_mod (padicVal p n) (a + 1)
    have hEq : padicVal p (n / p ^ (padicVal p n % (a + 1))) = (a + 1) * (padicVal p n / (a + 1)) := by omega
    rw [hEq]; exact Nat.mul_mod_right (a + 1) (padicVal p n / (a + 1))
  have hval_q : ∀ q : Nat, IsPrime q → q ≠ p →
      padicVal q (n / p ^ (padicVal p n % (a + 1))) = padicVal q n := by
    intro q hq hqp
    have hadd := padicVal_mul q hq _ _ hpos hd_pos
    rw [hmul, padicVal_pow_ne q p hq hp hqp] at hadd; omega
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

def InBaseSet (pps : List (Nat × Nat)) (m : Nat) : Prop :=
  ∀ pa ∈ pps, padicVal pa.1 m % (pa.2 + 1) = 0

def ValidPrimePowers (pps : List (Nat × Nat)) : Prop :=
  (∀ pa ∈ pps, IsPrime pa.1) ∧ (pps.map Prod.fst).Nodup

def validPrimePowersB (pps : List (Nat × Nat)) : Bool :=
  pps.all (fun pa => isPrimeB pa.1) && listNodupB (pps.map Prod.fst)

theorem validPrimePowersB_sound (pps : List (Nat × Nat)) (h : validPrimePowersB pps = true) :
    ValidPrimePowers pps := by
  unfold validPrimePowersB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun pa hpa => isPrimeB_sound pa.1 (h.1 pa hpa), (listNodupB_true_iff _).mp h.2⟩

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
      unfold factorByPrimes prodPrimePowers; dsimp only
      refine ⟨?_, Nat.mul_dvd_mul hs.2.1 ih.2.1, ih.2.2.1, ?_, ?_⟩
      · have h1 := hs.1; have h2 := ih.1; grind
      · intro pa hpa
        rcases List.mem_cons.mp hpa with rfl | hpa'
        · have hpres := ih.2.2.2.2 p hp hnd.1; rw [hpres]; exact hs.2.2.2.1
        · exact ih.2.2.2.1 pa hpa'
      · intro q hq hq_not
        rw [List.map_cons, List.mem_cons] at hq_not
        have hqp : q ≠ p := fun h => hq_not (Or.inl h)
        have hq_rest : q ∉ rest.map Prod.fst := fun h => hq_not (Or.inr h)
        rw [ih.2.2.2.2 q hq hq_rest, hs.2.2.2.2 q hq hqp]

def prodVal : List (Nat × Nat) → Nat → Nat
  | [], _ => 1
  | (p, _) :: rest, d => p ^ padicVal p d * prodVal rest d

theorem prodVal_eq_of_dvd :
    ∀ (pps : List (Nat × Nat)),
      ValidPrimePowers pps →
      ∀ (d : Nat), 0 < d → d ∣ prodPrimePowers pps → d = prodVal pps d
  | [], _, d, hd, hdvd => by
      unfold prodPrimePowers at hdvd; unfold prodVal
      have hle : d ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd; omega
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
        apply Nat.pos_of_ne_zero; intro hz; rw [hz, Nat.mul_zero] at hmul; omega
      have hndvd_p : ¬ (p ∣ d') := by
        intro hp_d'
        have hadd := padicVal_mul p hp (p ^ padicVal p d) d' hpow_pos hd'_pos
        rw [hmul, padicVal_pow p hp] at hadd
        have hpos_val : 0 < padicVal p d' := by
          rcases hp_d' with ⟨k, hk⟩
          have hk_pos : 0 < k := by
            apply Nat.pos_of_ne_zero; intro hz; rw [hz, Nat.mul_zero] at hk; omega
          rw [hk, padicVal_mul_left p k hp.1 hk_pos]; omega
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
          apply Nat.pos_of_ne_zero; intro hz; rw [hz, Nat.mul_zero] at hk; omega
        have h1 : p ∣ Nat.gcd p d' * k := ⟨1, by omega⟩
        rcases hp.2 (Nat.gcd p d') k h1 with hpg | hpk
        · have := Nat.le_of_dvd hg_pos hpg; exact absurd (by omega) hg_ne_p
        · have := Nat.le_of_dvd hk_pos hpk
          have hge : Nat.gcd p d' * p ≤ Nat.gcd p d' * k := Nat.mul_le_mul_left _ this
          unfold Nat.Coprime
          have : Nat.gcd p d' * p ≤ p := by omega
          by_cases hg1 : Nat.gcd p d' = 1
          · exact hg1
          · have : 2 * p ≤ Nat.gcd p d' * p := Nat.mul_le_mul_right p (by omega); omega
      have hcop_pow : Nat.Coprime (p ^ a) d' := Nat.Coprime.pow_left a hcop_p
      have hd'_dvd_prod : d' ∣ p ^ a * prodPrimePowers rest :=
        Nat.dvd_trans ⟨p ^ padicVal p d, by rw [Nat.mul_comm]; exact hmul.symm⟩ hdvd
      have hd'_dvd_rest : d' ∣ prodPrimePowers rest := hcop_pow.symm.dvd_of_dvd_mul_left hd'_dvd_prod
      have ih := prodVal_eq_of_dvd rest hv_rest d' hd'_pos hd'_dvd_rest
      have hprodVal_eq : ∀ (rs : List (Nat × Nat)),
          (∀ pa ∈ rs, IsPrime pa.1) → p ∉ rs.map Prod.fst →
          prodVal rs d' = prodVal rs d := by
        intro rs; induction rs with
        | nil => intro _ _; rfl
        | cons qa qs ihrs =>
            intro hpr_rs hp_not
            rw [List.map_cons, List.mem_cons] at hp_not
            have hq : IsPrime qa.1 := hpr_rs qa (by simp)
            have hqp : qa.1 ≠ p := fun h => hp_not (Or.inl h.symm)
            have hval_eq : padicVal qa.1 d' = padicVal qa.1 d := by
              have hadd := padicVal_mul qa.1 hq (p ^ padicVal p d) d' hpow_pos hd'_pos
              rw [hmul, padicVal_pow_ne qa.1 p hq hp hqp] at hadd; omega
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
      · injection hhead with hqp hab; subst hqp; subst hab
        rw [padicVal_mul p hq _ _ hqb_pos hrest_pos, padicVal_pow p hq a]
        have hzero : ∀ (rs : List (Nat × Nat)),
            (∀ pa ∈ rs, IsPrime pa.1) → p ∉ rs.map Prod.fst →
            padicVal p (prodPrimePowers rs) = 0 := by
          intro rs; induction rs with
          | nil =>
              intro _ _; unfold prodPrimePowers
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
          intro heq; subst heq; exact hnd.1 (List.mem_map.mpr ⟨(p, a), htail, rfl⟩)
        rw [padicVal_mul p hp _ _ hqb_pos hrest_pos,
            padicVal_pow_ne p q hp hq hpq b,
            padicVal_prodPrimePowers_mem rest hv_rest p a htail]
        omega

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
    rw [hL, hR] at hmod_eq; exact hmod_eq
  have hprod_eq : ∀ (rs : List (Nat × Nat)),
      (∀ pa ∈ rs, padicVal pa.1 d1 = padicVal pa.1 d2) → prodVal rs d1 = prodVal rs d2 := by
    intro rs; induction rs with
    | nil => intro _; rfl
    | cons pa rest ihrs =>
        intro h; unfold prodVal
        rw [h pa (by simp), ihrs (fun x hx => h x (by simp [hx]))]
  have hd_eq : d1 = d2 := by
    rw [prodVal_eq_of_dvd pps hv d1 hd1 hdvd1,
        prodVal_eq_of_dvd pps hv d2 hd2 hdvd2,
        hprod_eq pps hval_eq]
  subst hd_eq
  exact ⟨Nat.eq_of_mul_eq_mul_right hd1 heq, rfl⟩

/-! ## Binary-Halving Divisor Completeness, Witness & Rational Density -/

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
      · have hbeq : (lo == hi) = false := beq_false_of_ne hEq; simp [hbeq] at h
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

theorem checkDivsComplete_sound (M : Nat) (divs : List Nat)
    (h : checkDivsComplete M divs = true) (d : Nat) :
    d ∈ divs ↔ 0 < d ∧ d ∣ M := by
  unfold checkDivsComplete at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hM, _hnd⟩, hdivs⟩, htree⟩
  constructor
  · intro hd
    have h1 := hdivs d hd
    exact ⟨h1.1, Nat.dvd_of_mod_eq_zero h1.2⟩
  · rintro ⟨hd_pos, hd_dvd⟩
    have hd_le : d ≤ M := Nat.le_of_dvd hM hd_dvd
    exact allDivsTree_sound M divs 16 1 M d htree hd_pos (by omega) hd_le hd_dvd

def noSubsetSum (M target : Nat) : List Nat → Nat → Nat → Bool
  | [], acc, cnt => (cnt < 2) || (acc != target)
  | b :: rest, acc, cnt =>
      noSubsetSum M target rest (acc + M / b) (cnt + 1) &&
      noSubsetSum M target rest acc cnt

theorem noSubsetSum_sound (M target : Nat) (p : Nat → Bool) :
    ∀ (xs : List Nat) (acc cnt : Nat),
      noSubsetSum M target xs acc cnt = true →
      2 ≤ cnt + (xs.filter p).length →
      target ≠ acc + sumQuot M (xs.filter p)
  | [], acc, cnt, h, hlen => by
      unfold noSubsetSum at h
      simp only [List.filter_nil, List.length_nil, Nat.add_zero, sumQuot] at h hlen ⊢
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
      rcases h with hlt | hne
      · omega
      · exact fun heq => hne heq.symm
  | b :: rest, acc, cnt, h, hlen => by
      unfold noSubsetSum at h
      simp only [Bool.and_eq_true] at h
      cases hp : p b
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
        exact noSubsetSum_sound M target p rest acc cnt h.2 hlen
      · simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons, sumQuot] at hlen ⊢
        have ih := noSubsetSum_sound M target p rest (acc + M / b) (cnt + 1) h.1 (by omega)
        omega

def checkWitnessUFF (M : Nat) (W : List Nat) : Bool :=
  (0 < M) &&
  listNodupB W &&
  W.all (fun x => (0 < x) && (M % x == 0)) &&
  W.all (fun a => noSubsetSum M (M / a) (W.erase a) 0 0)

theorem sumQuot_perm_eq (M : Nat) :
    ∀ (xs ys : List Nat), xs.Nodup → ys.Nodup → (∀ z, z ∈ xs ↔ z ∈ ys) →
      sumQuot M xs = sumQuot M ys
  | [], ys, _, _, hiff => by
      cases ys with
      | nil => rfl
      | cons y _ => exact absurd ((hiff y).mpr (by simp)) (by simp)
  | x :: xs, ys, hndx, hndy, hiff => by
      rw [List.nodup_cons] at hndx
      have hxy : x ∈ ys := (hiff x).mp (by simp)
      have hnd_er : (ys.erase x).Nodup := List.Nodup.erase x hndy
      have hiff' : ∀ z, z ∈ xs ↔ z ∈ ys.erase x := by
        intro z; constructor
        · intro hz
          have hzx : z ≠ x := fun h => hndx.1 (h ▸ hz)
          exact (List.mem_erase_of_ne hzx).mpr ((hiff z).mp (by simp [hz]))
        · intro hz
          have hzx : z ≠ x := (List.Nodup.mem_erase_iff hndy).mp hz |>.1
          have hzy : z ∈ ys := List.mem_of_mem_erase hz
          rcases List.mem_cons.mp ((hiff z).mpr hzy) with rfl | hmem
          · exact absurd rfl hzx
          · exact hmem
      have ih := sumQuot_perm_eq M xs (ys.erase x) hndx.2 hnd_er hiff'
      have hsum_er : ∀ (zs : List Nat), x ∈ zs → sumQuot M zs = M / x + sumQuot M (zs.erase x) := by
        intro zs; induction zs with
        | nil => intro h; simp at h
        | cons z zs' ihz =>
            intro hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · simp [sumQuot, List.erase_cons_head]
            · by_cases hzx : z = x
              · subst hzx; simp [sumQuot, List.erase_cons_head]
              · have hne : (z == x) = false := beq_false_of_ne hzx
                simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, sumQuot]
                have := ihz hmem'
                omega
      rw [sumQuot, ih, hsum_er ys hxy]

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
    intro z; simp only [sub, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq]
    constructor
    · intro hz; have hza : z ≠ a := fun h => ha_not (h ▸ hz)
      exact ⟨(List.mem_erase_of_ne hza).mpr (hbs z hz), hz⟩
    · intro hz; exact hz.2
  have hlenEq := length_perm_eq bs sub hndBs hndSub hiff
  have hsumEq := sumQuot_perm_eq M bs sub hndBs hndSub hiff
  have hneq : M / a ≠ sumQuot M sub := by
    have hlen_sub : 2 ≤ 0 + ((W.erase a).filter (fun z => bs.contains z)).length := by
      change 2 ≤ 0 + sub.length; omega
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
    rw [h1, h2] at h3; exact h3
  have hEq : M / a = sumQuot M bs := Nat.eq_of_mul_eq_mul_right (sumUnits bs hbs_pos).den_pos hmul
  rw [hsumEq] at hEq
  exact hneq hEq

def prefixDivs (divs : List Nat) (d : Nat) : List Nat :=
  divs.filter (fun x => x ≤ d)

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

/-! ## Modulus M = 360 -/

def primePowers360 : List (Nat × Nat) := [(2, 3), (3, 2), (5, 1)]
def divs360 : List Nat := [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 60, 72, 90, 120, 180, 360]

theorem primePowers360_valid : ValidPrimePowers primePowers360 :=
  validPrimePowersB_sound primePowers360 (by decide)

theorem primePowers360_prod : prodPrimePowers primePowers360 = 360 := by
  decide

theorem divisor_block_decomp_M360 (n : Nat) (hn : 0 < n) :
    ∃ m d : Nat, m * d = n ∧ d ∣ 360 ∧ 0 < m ∧ InBaseSet primePowers360 m := by
  have h := factorByPrimes_spec primePowers360 primePowers360_valid n hn
  rw [primePowers360_prod] at h
  exact ⟨(factorByPrimes primePowers360 n).1, (factorByPrimes primePowers360 n).2, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem divisor_block_unique_M360 (m1 d1 m2 d2 : Nat)
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hdvd1 : d1 ∣ 360) (hdvd2 : d2 ∣ 360)
    (hb1 : InBaseSet primePowers360 m1) (hb2 : InBaseSet primePowers360 m2)
    (heq : m1 * d1 = m2 * d2) : m1 = m2 ∧ d1 = d2 := by
  rw [← primePowers360_prod] at hdvd1 hdvd2
  exact divisor_block_unique primePowers360 primePowers360_valid m1 d1 m2 d2 hm1 hm2 hd1 hd2 hdvd1 hdvd2 hb1 hb2 heq

def rels360 : RelTree := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (2, [3, 6])) (.leaf (8, [15, 36, 40, 180]))) (.leaf (15, [24, 60, 120]))) (.node (.leaf (4, [10, 12, 15])) (.leaf (4, [5, 45, 60, 90])))) (.node (.node (.node (.leaf (30, [45, 90])) (.leaf (12, [20, 72, 90, 120]))) (.leaf (45, [72, 180, 360]))) (.node (.leaf (8, [18, 24, 36])) (.leaf (5, [9, 20, 30, 180]))))) (.node (.node (.node (.node (.leaf (12, [18, 36])) (.leaf (9, [20, 30, 45, 180]))) (.leaf (24, [30, 180, 360]))) (.node (.leaf (6, [9, 30, 45])) (.leaf (5, [6, 40, 180, 360])))) (.node (.node (.node (.leaf (2, [3, 9, 18])) (.leaf (5, [15, 18, 30, 36, 60]))) (.leaf (3, [4, 20, 36, 180]))) (.node (.leaf (10, [18, 30, 90])) (.leaf (6, [10, 24, 45, 360])))))) (.node (.node (.node (.node (.node (.leaf (8, [9, 72])) (.leaf (8, [18, 36, 40, 60]))) (.leaf (18, [40, 45, 120]))) (.node (.leaf (5, [9, 15, 45])) (.leaf (4, [9, 10, 45, 60])))) (.node (.node (.node (.leaf (45, [72, 120])) (.leaf (20, [45, 60, 120, 360]))) (.leaf (2, [5, 6, 8, 120]))) (.node (.leaf (9, [15, 36, 60])) (.leaf (6, [8, 30, 180, 360]))))) (.node (.node (.node (.node (.leaf (20, [24, 120])) (.leaf (10, [18, 40, 90, 120]))) (.leaf (24, [60, 72, 90]))) (.node (.leaf (8, [10, 72, 90])) (.leaf (5, [8, 24, 45, 90])))) (.node (.node (.leaf (3, [5, 12, 20])) (.leaf (3, [5, 10, 45, 90]))) (.node (.leaf (12, [20, 36, 180])) (.leaf (8, [12, 36, 90, 360]))))))) (.node (.node (.node (.node (.node (.node (.leaf (5, [6, 30])) (.leaf (8, [18, 20, 90, 120]))) (.leaf (18, [24, 90, 360]))) (.node (.leaf (5, [8, 15, 120])) (.leaf (4, [6, 18, 60, 90])))) (.node (.node (.node (.leaf (40, [45, 360])) (.leaf (15, [24, 72, 120, 360]))) (.leaf (2, [3, 9, 24, 72]))) (.node (.leaf (9, [12, 45, 180])) (.leaf (5, [12, 15, 24, 120]))))) (.node (.node (.node (.node (.leaf (15, [24, 40])) (.leaf (10, [15, 45, 120, 360]))) (.leaf (24, [40, 90, 180]))) (.node (.leaf (8, [9, 90, 360])) (.leaf (5, [8, 18, 60, 360])))) (.node (.node (.node (.leaf (3, [4, 20, 30])) (.leaf (5, [8, 30, 36, 90, 360]))) (.leaf (3, [5, 8, 180, 360]))) (.node (.leaf (12, [15, 90, 180])) (.leaf (6, [15, 18, 36, 60])))))) (.node (.node (.node (.node (.node (.leaf (9, [12, 36])) (.leaf (9, [12, 60, 120, 360]))) (.leaf (20, [30, 90, 180]))) (.node (.leaf (6, [8, 36, 72])) (.leaf (4, [9, 15, 20, 45])))) (.node (.node (.node (.leaf (72, [120, 180])) (.leaf (2, [3, 8, 45, 90, 120]))) (.leaf (3, [4, 15, 90, 180]))) (.node (.leaf (10, [15, 36, 180])) (.leaf (6, [9, 30, 72, 120]))))) (.node (.node (.node (.node (.leaf (24, [36, 72])) (.leaf (10, [30, 36, 45, 60]))) (.leaf (36, [60, 120, 360]))) (.node (.leaf (8, [15, 18, 360])) (.leaf (5, [9, 15, 72, 120])))) (.node (.node (.leaf (4, [6, 15, 60])) (.leaf (4, [5, 30, 72, 360]))) (.node (.leaf (15, [18, 120, 360])) (.leaf (8, [15, 20, 180, 360])))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (4, [5, 20])) (.leaf (8, [15, 36, 60, 72]))) (.leaf (15, [36, 40, 72]))) (.node (.leaf (5, [6, 40, 120])) (.leaf (4, [6, 15, 90, 180])))) (.node (.node (.node (.leaf (36, [45, 180])) (.leaf (12, [36, 40, 45, 120]))) (.leaf (2, [3, 8, 40, 60]))) (.node (.leaf (9, [10, 120, 360])) (.leaf (5, [9, 24, 30, 72]))))) (.node (.node (.node (.node (.leaf (15, [18, 90])) (.leaf (9, [24, 30, 40, 90]))) (.leaf (24, [36, 120, 180]))) (.node (.leaf (6, [10, 20, 60])) (.leaf (5, [6, 72, 90, 120])))) (.node (.node (.node (.leaf (3, [4, 15, 60])) (.leaf (5, [12, 18, 40, 45, 72]))) (.leaf (3, [4, 20, 45, 90]))) (.node (.leaf (10, [24, 30, 40])) (.leaf (6, [10, 36, 45, 60])))))) (.node (.node (.node (.node (.node (.leaf (8, [12, 24])) (.leaf (8, [20, 24, 45, 90]))) (.leaf (20, [24, 180, 360]))) (.node (.leaf (5, [12, 15, 20])) (.leaf (4, [9, 12, 24, 72])))) (.node (.node (.node (.leaf (60, [90, 180])) (.leaf (2, [5, 8, 9, 18, 120]))) (.leaf (2, [5, 6, 12, 20]))) (.node (.leaf (10, [12, 72, 360])) (.leaf (6, [9, 24, 120, 180]))))) (.node (.node (.node (.node (.leaf (20, [36, 45])) (.leaf (10, [24, 40, 45, 90]))) (.leaf (30, [45, 120, 360]))) (.node (.leaf (8, [12, 36, 72])) (.leaf (5, [8, 36, 40, 45])))) (.node (.node (.leaf (4, [5, 30, 60])) (.leaf (3, [8, 9, 18, 24]))) (.node (.leaf (12, [20, 45, 90])) (.leaf (8, [12, 45, 72, 180]))))))) (.node (.node (.node (.node (.node (.node (.leaf (6, [9, 18])) (.leaf (8, [18, 30, 36, 120]))) (.leaf (18, [30, 60, 180]))) (.node (.leaf (5, [8, 24, 30])) (.leaf (4, [9, 10, 30, 180])))) (.node (.node (.node (.leaf (40, [72, 90])) (.leaf (15, [40, 45, 90, 120]))) (.leaf (2, [3, 10, 18, 90]))) (.node (.leaf (9, [15, 24, 360])) (.leaf (5, [12, 20, 24, 40]))))) (.node (.node (.node (.node (.leaf (18, [24, 72])) (.leaf (10, [18, 36, 90, 180]))) (.leaf (24, [45, 72, 180]))) (.node (.leaf (8, [10, 45, 360])) (.leaf (5, [8, 18, 90, 120])))) (.node (.node (.leaf (3, [5, 9, 45])) (.leaf (3, [5, 10, 36, 180]))) (.node (.leaf (12, [18, 45, 180])) (.leaf (8, [10, 90, 120, 180])))))) (.node (.node (.node (.node (.node (.leaf (10, [15, 30])) (.leaf (9, [15, 40, 72, 180]))) (.leaf (20, [36, 72, 120]))) (.node (.leaf (6, [9, 20, 180])) (.leaf (4, [10, 12, 18, 90])))) (.node (.node (.node (.leaf (120, [180, 360])) (.leaf (2, [3, 15, 18, 24, 360]))) (.leaf (3, [4, 18, 45, 180]))) (.node (.leaf (10, [15, 45, 90])) (.leaf (6, [10, 18, 120, 360]))))) (.node (.node (.node (.node (.leaf (30, [36, 180])) (.leaf (12, [20, 40, 180, 360]))) (.leaf (40, [72, 120, 360]))) (.node (.leaf (8, [15, 24, 60])) (.leaf (5, [9, 18, 40, 120])))) (.node (.node (.leaf (4, [6, 20, 30])) (.leaf (4, [5, 36, 60, 180]))) (.node (.leaf (15, [20, 90, 180])) (.leaf (8, [15, 24, 90, 180]))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (3, [4, 12])) (.leaf (8, [15, 36, 45, 120]))) (.leaf (15, [24, 72, 90]))) (.node (.leaf (5, [6, 36, 180])) (.leaf (4, [6, 15, 72, 360])))) (.node (.node (.node (.leaf (36, [40, 360])) (.leaf (12, [30, 36, 72, 120]))) (.leaf (2, [3, 8, 30, 120]))) (.node (.leaf (8, [20, 24, 30])) (.leaf (5, [9, 20, 45, 60]))))) (.node (.node (.node (.node (.leaf (12, [20, 30])) (.leaf (9, [20, 36, 40, 120]))) (.leaf (24, [36, 90, 360]))) (.node (.leaf (6, [10, 18, 90])) (.leaf (5, [6, 45, 120, 360])))) (.node (.node (.node (.leaf (2, [3, 10, 15])) (.leaf (2, [5, 8, 12, 15, 40]))) (.leaf (3, [4, 20, 40, 120]))) (.node (.leaf (10, [18, 36, 60])) (.leaf (6, [10, 24, 72, 90])))))) (.node (.node (.node (.node (.node (.leaf (8, [10, 40])) (.leaf (8, [20, 24, 36, 180]))) (.leaf (18, [40, 60, 72]))) (.node (.leaf (5, [9, 18, 30])) (.leaf (4, [9, 12, 20, 180])))) (.node (.node (.node (.leaf (60, [72, 360])) (.leaf (24, [45, 90, 180, 360]))) (.leaf (2, [5, 6, 9, 45]))) (.node (.leaf (9, [20, 30, 36])) (.leaf (6, [8, 45, 90, 120]))))) (.node (.node (.node (.node (.leaf (20, [30, 60])) (.leaf (10, [24, 36, 45, 120]))) (.leaf (30, [40, 180, 360]))) (.node (.leaf (8, [12, 30, 120])) (.leaf (5, [8, 30, 36, 72])))) (.node (.node (.leaf (4, [5, 24, 120])) (.leaf (3, [5, 12, 36, 45]))) (.node (.leaf (12, [20, 40, 120])) (.leaf (8, [12, 40, 90, 180]))))))) (.node (.node (.node (.node (.node (.node (.leaf (6, [8, 24])) (.leaf (8, [18, 24, 40, 360]))) (.leaf (18, [24, 120, 180]))) (.node (.leaf (5, [8, 20, 40])) (.leaf (4, [6, 30, 36, 45])))) (.node (.node (.node (.leaf (40, [60, 120])) (.leaf (15, [40, 45, 72, 180]))) (.leaf (2, [3, 9, 30, 45]))) (.node (.leaf (9, [12, 60, 90])) (.leaf (5, [12, 15, 36, 45]))))) (.node (.node (.node (.node (.leaf (18, [20, 180])) (.leaf (10, [18, 36, 72, 360]))) (.leaf (24, [45, 60, 360]))) (.node (.leaf (8, [9, 120, 180])) (.leaf (5, [8, 18, 72, 180])))) (.node (.node (.node (.leaf (3, [5, 8, 120])) (.leaf (2, [8, 9, 10, 15, 18, 24]))) (.leaf (3, [5, 9, 60, 180]))) (.node (.leaf (12, [18, 40, 360])) (.leaf (8, [10, 60, 180, 360])))))) (.node (.node (.node (.node (.node (.leaf (10, [12, 60])) (.leaf (9, [15, 36, 72, 360]))) (.leaf (20, [36, 60, 180]))) (.node (.leaf (6, [8, 40, 60])) (.leaf (4, [9, 18, 20, 30])))) (.node (.node (.node (.leaf (90, [120, 360])) (.leaf (2, [3, 9, 40, 45, 120]))) (.leaf (3, [4, 18, 40, 360]))) (.node (.leaf (10, [15, 40, 120])) (.leaf (6, [9, 40, 45, 120]))))) (.node (.node (.node (.node (.leaf (24, [40, 60])) (.leaf (12, [18, 60, 120, 360]))) (.leaf (40, [60, 180, 360]))) (.node (.leaf (8, [15, 20, 120])) (.leaf (5, [9, 18, 36, 180])))) (.node (.node (.leaf (4, [6, 18, 36])) (.leaf (4, [5, 30, 90, 180]))) (.node (.leaf (15, [20, 72, 360])) (.leaf (8, [15, 24, 72, 360])))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (4, [6, 12])) (.leaf (8, [15, 40, 45, 90]))) (.leaf (15, [36, 45, 60]))) (.node (.leaf (5, [6, 45, 90])) (.leaf (4, [6, 18, 45, 180])))) (.node (.node (.node (.leaf (36, [60, 90])) (.leaf (15, [24, 60, 180, 360]))) (.leaf (2, [3, 9, 20, 180]))) (.node (.leaf (9, [12, 40, 360])) (.leaf (5, [9, 24, 40, 45]))))) (.node (.node (.node (.node (.leaf (15, [20, 60])) (.leaf (10, [15, 40, 180, 360]))) (.leaf (24, [40, 72, 360]))) (.node (.leaf (6, [10, 24, 40])) (.leaf (5, [8, 15, 180, 360])))) (.node (.node (.node (.leaf (3, [4, 18, 36])) (.leaf (2, [3, 18, 20, 40, 45, 72]))) (.leaf (3, [4, 30, 36, 45]))) (.node (.leaf (12, [15, 72, 360])) (.leaf (6, [15, 18, 24, 360])))))) (.node (.node (.node (.node (.node (.leaf (9, [10, 90])) (.leaf (8, [24, 30, 36, 45]))) (.leaf (20, [30, 72, 360]))) (.node (.leaf (6, [8, 30, 120])) (.leaf (4, [9, 12, 30, 45])))) (.node (.node (.node (.leaf (72, [90, 360])) (.leaf (2, [5, 9, 12, 18, 20]))) (.leaf (3, [4, 15, 72, 360]))) (.node (.leaf (10, [12, 90, 180])) (.leaf (6, [9, 30, 60, 180]))))) (.node (.node (.node (.node (.leaf (24, [30, 120])) (.leaf (10, [30, 36, 40, 72]))) (.leaf (30, [72, 90, 120]))) (.node (.leaf (8, [12, 40, 60])) (.leaf (5, [9, 15, 60, 180])))) (.node (.node (.leaf (4, [5, 36, 45])) (.leaf (4, [5, 24, 180, 360]))) (.node (.leaf (12, [30, 36, 45])) (.leaf (8, [12, 45, 90, 120]))))))) (.node (.node (.node (.node (.node (.node (.leaf (6, [10, 15])) (.leaf (8, [18, 30, 40, 90]))) (.leaf (18, [30, 72, 120]))) (.node (.leaf (5, [9, 12, 180])) (.leaf (4, [9, 10, 40, 72])))) (.node (.node (.node (.leaf (45, [60, 180])) (.leaf (18, [30, 72, 180, 360]))) (.leaf (2, [3, 10, 20, 60]))) (.node (.leaf (9, [15, 30, 90])) (.leaf (5, [15, 18, 20, 36]))))) (.node (.node (.node (.node (.leaf (18, [30, 45])) (.leaf (10, [18, 40, 72, 180]))) (.leaf (24, [45, 90, 120]))) (.node (.leaf (8, [10, 60, 120])) (.leaf (5, [8, 24, 40, 120])))) (.node (.node (.leaf (3, [5, 10, 30])) (.leaf (3, [5, 10, 40, 120]))) (.node (.leaf (12, [18, 60, 90])) (.leaf (8, [12, 30, 180, 360])))))) (.node (.node (.node (.node (.node (.leaf (12, [15, 60])) (.leaf (9, [15, 40, 90, 120]))) (.leaf (20, [45, 60, 90]))) (.node (.leaf (6, [9, 24, 72])) (.leaf (4, [10, 15, 18, 36])))) (.node (.node (.node (.leaf (2, [3, 8, 24])) (.leaf (2, [3, 15, 18, 36, 60]))) (.leaf (3, [4, 18, 60, 90]))) (.node (.leaf (10, [18, 24, 360])) (.leaf (6, [10, 20, 90, 180]))))) (.node (.node (.node (.node (.leaf (30, [40, 120])) (.leaf (12, [20, 45, 120, 360]))) (.leaf (40, [90, 120, 180]))) (.node (.leaf (8, [15, 30, 40])) (.leaf (5, [9, 18, 45, 90])))) (.node (.node (.leaf (4, [9, 12, 18])) (.leaf (4, [5, 36, 72, 120]))) (.node (.leaf (15, [24, 45, 360])) (.leaf (8, [15, 30, 60, 120]))))))))))

theorem rels360_valid : rels360.valid 360 = true := by
  decide

def profile360 (d : Nat) : Nat :=
  match d with
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 5
  | 8 => 6
  | 9 => 7
  | 10 => 8
  | 12 => 8
  | 15 => 8
  | 18 => 9
  | 20 => 9
  | 24 => 9
  | 30 => 9
  | 36 => 10
  | 40 => 10
  | 45 => 10
  | 60 => 10
  | 72 => 11
  | 90 => 11
  | 120 => 11
  | 180 => 11
  | 360 => 11
  | _ => 11

def profileList360 : List (Nat × Nat) := divs360.map (fun d => (d, profile360 d))

theorem divs360_complete (d : Nat) : d ∈ divs360 ↔ 0 < d ∧ d ∣ 360 :=
  checkDivsComplete_sound 360 divs360 (by decide) d

def cert_M360_d1 : IndexedCert :=
  .triv

theorem cert_M360_d1_ok : checkIndexedCert rels360 [1] [] (some 1) cert_M360_d1 = true := by
  decide

theorem count_cert_M360_d1 (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1] ≤ 1 := by
  have hU : ([1] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 360 rels360 S rels360_valid huff cert_M360_d1 [1] [] (some 1) hU hA cert_M360_d1_ok

theorem bound_M360_d1 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs360 1) :
    S.length ≤ 1 := by
  have hpref : prefixDivs divs360 1 = [1] := by decide
  rw [hpref] at hsub
  have h1 := length_le_countP_of_subset S [1] hnd hsub
  have h2 := count_cert_M360_d1 S huff (by simp)
  exact Nat.le_trans h1 h2

theorem bound_M360_d2 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs360 2) :
    S.length ≤ 2 := by
  have hstep : ∀ y ∈ prefixDivs divs360 2, y ∈ prefixDivs divs360 1 ∨ y = 2 := by decide
  exact bound_add_one S (prefixDivs divs360 1) 2 1 huff hnd (fun y hy => hstep y (hsub y hy)) (bound_M360_d1)

theorem bound_M360_d3 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs360 3) :
    S.length ≤ 3 := by
  have hstep : ∀ y ∈ prefixDivs divs360 3, y ∈ prefixDivs divs360 2 ∨ y = 3 := by decide
  exact bound_add_one S (prefixDivs divs360 2) 3 2 huff hnd (fun y hy => hstep y (hsub y hy)) (bound_M360_d2)

theorem bound_M360_d4 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs360 4) :
    S.length ≤ 4 := by
  have hstep : ∀ y ∈ prefixDivs divs360 4, y ∈ prefixDivs divs360 3 ∨ y = 4 := by decide
  exact bound_add_one S (prefixDivs divs360 3) 4 3 huff hnd (fun y hy => hstep y (hsub y hy)) (bound_M360_d3)

def cert_M360_d6 : IndexedCert :=
  (.pack [0])

theorem cert_M360_d6_ok : checkIndexedCert rels360 [1, 2, 3, 4, 5, 6] [] (some 5) cert_M360_d6 = true := by
  decide

theorem count_cert_M360_d6 (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6] ≤ 5 := by
  have hU : ([1, 2, 3, 4, 5, 6] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 360 rels360 S rels360_valid huff cert_M360_d6 [1, 2, 3, 4, 5, 6] [] (some 5) hU hA cert_M360_d6_ok

theorem bound_M360_d6 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs360 6) :
    S.length ≤ 5 := by
  have hpref : prefixDivs divs360 6 = [1, 2, 3, 4, 5, 6] := by decide
  rw [hpref] at hsub
  have h1 := length_le_countP_of_subset S [1, 2, 3, 4, 5, 6] hnd hsub
  have h2 := count_cert_M360_d6 S huff (by simp)
  exact Nat.le_trans h1 h2

theorem bound_M360_d8 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs360 8) :
    S.length ≤ 6 := by
  have hstep : ∀ y ∈ prefixDivs divs360 8, y ∈ prefixDivs divs360 6 ∨ y = 8 := by decide
  exact bound_add_one S (prefixDivs divs360 6) 8 5 huff hnd (fun y hy => hstep y (hsub y hy)) (bound_M360_d6)

theorem bound_M360_d9 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs360 9) :
    S.length ≤ 7 := by
  have hstep : ∀ y ∈ prefixDivs divs360 9, y ∈ prefixDivs divs360 8 ∨ y = 9 := by decide
  exact bound_add_one S (prefixDivs divs360 8) 9 6 huff hnd (fun y hy => hstep y (hsub y hy)) (bound_M360_d8)

def cert_M360_d15 : IndexedCert :=
  (.branch 6 (.pack [0, 3, 7]) (.dual 2 [(1, 1), (1, 49), (1, 64)]))

theorem cert_M360_d15_ok : checkIndexedCert rels360 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15] [] (some 8) cert_M360_d15 = true := by
  decide

theorem count_cert_M360_d15 (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15] ≤ 8 := by
  have hU : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 360 rels360 S rels360_valid huff cert_M360_d15 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15] [] (some 8) hU hA cert_M360_d15_ok

theorem bound_M360_d15 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs360 15) :
    S.length ≤ 8 := by
  have hpref : prefixDivs divs360 15 = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15] := by decide
  rw [hpref] at hsub
  have h1 := length_le_countP_of_subset S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15] hnd hsub
  have h2 := count_cert_M360_d15 S huff (by simp)
  exact Nat.le_trans h1 h2

def cert_M360_d30 : IndexedCert :=
  (.branch 6 (.pack [5, 7, 0, 3, 6, 4]) (.branch 12 (.branch 3 (.branch 4 (.contra 1) (.dual 1 [(1, 10), (1, 14), (1, 48), (1, 56)])) (.dual 2 [(2, 10), (1, 14), (1, 17), (2, 63), (1, 74)])) (.dual 8 [(7, 2), (6, 14), (4, 47), (2, 48), (1, 73), (2, 186), (1, 205), (2, 309)])))

theorem cert_M360_d30_ok : checkIndexedCert rels360 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30] [] (some 9) cert_M360_d30 = true := by
  decide

theorem count_cert_M360_d30 (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30] ≤ 9 := by
  have hU : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 360 rels360 S rels360_valid huff cert_M360_d30 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30] [] (some 9) hU hA cert_M360_d30_ok

theorem bound_M360_d30 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs360 30) :
    S.length ≤ 9 := by
  have hpref : prefixDivs divs360 30 = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30] := by decide
  rw [hpref] at hsub
  have h1 := length_le_countP_of_subset S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30] hnd hsub
  have h2 := count_cert_M360_d30 S huff (by simp)
  exact Nat.le_trans h1 h2

def cert_M360_d60 : IndexedCert :=
  (.branch 30 (.branch 20 (.branch 12 (.contra 17) (.branch 60 (.contra 25) (.branch 5 (.branch 4 (.contra 2) (.branch 6 (.contra 4) (.dual 4 [(2, 20), (3, 26), (4, 55), (2, 69), (2, 70), (1, 72), (3, 73), (1, 231)]))) (.dual 2 [(1, 0), (2, 14), (2, 23), (1, 52), (1, 62), (2, 97), (2, 105)])))) (.branch 15 (.branch 10 (.contra 14) (.branch 60 (.branch 12 (.contra 15) (.dual 2 [(2, 4), (1, 20), (2, 23), (2, 50), (1, 94), (1, 95), (2, 104)])) (.branch 45 (.branch 18 (.contra 23) (.dual 4 [(3, 4), (1, 5), (2, 20), (1, 70), (2, 95), (2, 123), (2, 165), (2, 179), (2, 203)])) (.branch 8 (.branch 40 (.contra 95) (.dual 4 [(3, 0), (1, 6), (2, 12), (1, 16), (1, 51), (1, 63), (4, 70)])) (.dual 4 [(1, 1), (1, 3), (3, 4), (2, 12), (4, 20), (1, 48), (2, 51), (1, 73)]))))) (.branch 45 (.branch 18 (.contra 23) (.branch 5 (.branch 6 (.contra 4) (.dual 2 [(1, 9), (2, 54), (2, 58), (1, 70), (1, 114), (2, 123)])) (.branch 12 (.pack [123, 203, 10, 13, 0]) (.dual 2 [(1, 5), (1, 9), (1, 29), (2, 165), (1, 197), (1, 284)])))) (.branch 12 (.dual 4 [(1, 0), (3, 1), (1, 3), (2, 4), (2, 9), (2, 10), (2, 12), (2, 13), (2, 16), (2, 29), (2, 73)]) (.branch 5 (.pack [4, 58, 73, 55, 70]) (.branch 24 (.dual 4 [(3, 0), (1, 5), (2, 29), (1, 47), (2, 96), (2, 113), (2, 114)]) (.dual 2 [(2, 0), (1, 9), (1, 113), (1, 264)]))))))) (.branch 15 (.branch 60 (.branch 12 (.contra 15) (.branch 20 (.contra 19) (.branch 24 (.branch 40 (.contra 20) (.branch 8 (.contra 94) (.dual 2 [(1, 7), (2, 50), (2, 72), (1, 113), (1, 244)]))) (.branch 36 (.pack [131, 104, 7, 50, 264]) (.dual 2 [(1, 0), (2, 9), (1, 50), (1, 60), (2, 72)]))))) (.branch 12 (.branch 5 (.branch 20 (.contra 74) (.dual 2 [(2, 1), (2, 7), (1, 10), (2, 16), (1, 20), (2, 72), (1, 305)])) (.branch 4 (.branch 3 (.contra 1) (.branch 6 (.contra 3) (.branch 10 (.contra 64) (.pack [20, 63, 26])))) (.dual 4 [(1, 0), (3, 6), (2, 9), (2, 10), (2, 20), (4, 26), (1, 48), (2, 49)]))) (.branch 24 (.branch 40 (.contra 20) (.branch 6 (.pack [7, 5, 0, 6, 2]) (.dual 2 [(1, 2), (2, 49), (1, 72), (2, 96), (1, 204)]))) (.branch 5 (.dual 4 [(3, 0), (2, 2), (1, 6), (4, 9), (1, 48), (2, 59), (2, 72), (2, 231)]) (.dual 2 [(1, 0), (2, 9), (1, 26), (1, 48), (1, 61), (1, 204)]))))) (.branch 12 (.branch 36 (.branch 9 (.contra 12) (.branch 18 (.contra 16) (.dual 2 [(2, 3), (1, 9), (1, 10), (1, 13), (1, 26), (1, 29), (1, 56), (1, 185)]))) (.branch 8 (.branch 24 (.contra 10) (.branch 60 (.branch 10 (.contra 13) (.branch 40 (.contra 91) (.dual 2 [(2, 1), (1, 6), (1, 170), (1, 299)]))) (.dual 2 [(1, 0), (2, 9), (1, 56), (2, 63), (1, 170)]))) (.branch 4 (.pack [1, 3, 13, 63, 2]) (.dual 2 [(1, 0), (1, 6), (2, 13), (1, 48), (2, 230)])))) (.branch 6 (.dual 4 [(4, 0), (3, 2), (2, 5), (4, 6), (1, 26), (1, 59), (2, 77), (2, 83), (2, 242)]) (.branch 5 (.branch 20 (.branch 4 (.contra 2) (.dual 3 [(2, 9), (2, 26), (1, 29), (1, 47), (2, 48), (1, 113), (1, 225)])) (.dual 6 [(3, 9), (3, 29), (2, 47), (4, 48), (4, 59), (1, 96), (1, 113), (2, 200)])) (.dual 6 [(3, 9), (4, 26), (3, 29), (1, 47), (4, 48), (2, 96), (1, 167), (2, 200)]))))))

theorem cert_M360_d60_ok : checkIndexedCert rels360 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 60] [] (some 10) cert_M360_d60 = true := by
  decide

theorem count_cert_M360_d60 (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 60] ≤ 10 := by
  have hU : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 60] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 360 rels360 S rels360_valid huff cert_M360_d60 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 60] [] (some 10) hU hA cert_M360_d60_ok

theorem bound_M360_d60 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs360 60) :
    S.length ≤ 10 := by
  have hpref : prefixDivs divs360 60 = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 60] := by decide
  rw [hpref] at hsub
  have h1 := length_le_countP_of_subset S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 60] hnd hsub
  have h2 := count_cert_M360_d60 S huff (by simp)
  exact Nat.le_trans h1 h2

def cert_M360_d360 : IndexedCert :=
  (.branch 180 (.branch 360 (.branch 120 (.contra 46) (.branch 45 (.branch 36 (.contra 34) (.branch 40 (.contra 36) (.branch 60 (.contra 39) (.branch 72 (.contra 160) (.branch 30 (.branch 18 (.contra 23) (.branch 90 (.contra 32) (.branch 24 (.contra 144) (.dual 4 [(1, 0), (3, 2), (1, 4), (4, 14), (1, 17), (3, 165), (1, 203), (2, 232), (2, 247)])))) (.branch 90 (.branch 24 (.contra 297) (.branch 12 (.pack [107, 116, 118, 100, 122, 3, 180]) (.dual 2 [(2, 0), (2, 2), (1, 11), (2, 18), (1, 84), (1, 86)]))) (.dual 8 [(7, 0), (4, 2), (4, 21), (2, 72), (8, 86), (6, 100), (2, 118), (6, 127), (1, 174), (2, 187), (1, 195)]))))))) (.branch 40 (.branch 36 (.contra 33) (.branch 30 (.contra 153) (.branch 60 (.contra 157) (.branch 24 (.pack [138, 148, 147, 20, 187, 83, 99, 261]) (.branch 12 (.pack [99, 117, 286, 1, 208, 9, 38]) (.branch 72 (.branch 90 (.contra 38) (.dual 2 [(1, 0), (1, 2), (2, 9), (1, 21), (1, 173), (1, 208), (2, 270)])) (.dual 2 [(1, 0), (1, 2), (1, 21), (2, 84), (1, 173), (1, 208), (2, 275)]))))))) (.branch 20 (.branch 18 (.contra 21) (.branch 24 (.contra 138) (.branch 30 (.pack [17, 25, 139, 140, 30, 52, 78, 14]) (.branch 15 (.pack [252, 125, 19, 126, 2, 7, 120, 163]) (.dual 2 [(1, 0), (2, 2), (2, 43), (1, 78), (2, 120), (1, 163), (2, 245)]))))) (.branch 90 (.branch 60 (.contra 42) (.branch 72 (.contra 43) (.branch 18 (.branch 15 (.contra 18) (.branch 24 (.contra 132) (.dual 2 [(1, 0), (2, 16), (1, 81), (2, 84), (1, 166), (2, 189)]))) (.dual 6 [(5, 0), (2, 11), (1, 30), (4, 84), (4, 107), (2, 116), (1, 144), (5, 145), (1, 172), (4, 189), (1, 194), (2, 211)])))) (.branch 15 (.branch 24 (.branch 9 (.contra 102) (.branch 30 (.contra 144) (.branch 60 (.contra 291) (.dual 1 [(1, 5), (1, 108), (1, 115), (1, 187), (1, 302)])))) (.branch 36 (.branch 30 (.contra 30) (.branch 10 (.contra 108) (.dual 2 [(1, 0), (1, 3), (1, 16), (1, 41), (1, 51), (1, 104), (2, 211), (1, 269)]))) (.branch 60 (.pack [41, 15, 7, 92, 50, 219]) (.dual 2 [(1, 0), (1, 6), (2, 14), (1, 71), (1, 92), (1, 115), (1, 171), (1, 211)])))) (.branch 30 (.branch 36 (.contra 30) (.branch 24 (.contra 144) (.dual 12 [(6, 0), (2, 1), (6, 4), (7, 41), (2, 55), (2, 73), (5, 134), (2, 180), (10, 198), (10, 247), (5, 295)]))) (.branch 36 (.branch 18 (.branch 12 (.contra 16) (.dual 2 [(1, 0), (1, 41), (1, 51), (1, 61), (2, 96), (1, 113), (2, 221), (1, 277)])) (.dual 5 [(3, 0), (5, 12), (4, 28), (1, 41), (2, 65), (1, 180), (1, 182), (1, 187), (4, 245)])) (.dual 3 [(1, 0), (2, 3), (1, 8), (2, 41), (1, 48), (1, 71), (2, 111), (1, 180), (1, 187), (1, 245)]))))))))) (.branch 36 (.branch 30 (.contra 30) (.branch 45 (.contra 34) (.branch 60 (.branch 90 (.contra 35) (.branch 20 (.contra 141) (.branch 15 (.branch 12 (.contra 15) (.branch 9 (.contra 104) (.branch 10 (.contra 108) (.dual 2 [(1, 28), (1, 44), (1, 50), (1, 65), (1, 128), (1, 190), (1, 244), (2, 256), (1, 303)])))) (.branch 24 (.pack [28, 29, 146, 13, 190, 5, 48]) (.dual 2 [(1, 0), (2, 12), (1, 37), (1, 44), (1, 76), (2, 113), (1, 162), (2, 190)]))))) (.branch 120 (.branch 72 (.contra 44) (.branch 24 (.contra 146) (.branch 20 (.branch 18 (.contra 21) (.branch 12 (.contra 120) (.dual 1 [(1, 65), (1, 85), (1, 108), (1, 159), (1, 176)]))) (.dual 2 [(1, 1), (1, 16), (1, 51), (2, 65), (2, 85), (2, 108), (2, 159)])))) (.branch 18 (.branch 12 (.contra 16) (.branch 20 (.contra 21) (.dual 2 [(1, 6), (2, 51), (1, 65), (2, 96), (2, 130), (1, 221), (2, 278)]))) (.branch 12 (.pack [12, 120, 1, 65, 108, 90, 148]) (.branch 24 (.branch 72 (.contra 28) (.dual 2 [(1, 47), (2, 65), (2, 108), (2, 148), (1, 163), (1, 265)])) (.dual 2 [(2, 0), (2, 2), (1, 8), (1, 11), (1, 38), (1, 108), (1, 256)])))))))) (.branch 90 (.branch 60 (.contra 42) (.branch 120 (.branch 72 (.contra 44) (.branch 40 (.contra 159) (.branch 20 (.pack [24, 126, 21, 140, 239, 2, 122, 85]) (.branch 8 (.branch 9 (.contra 85) (.branch 10 (.contra 246) (.dual 2 [(1, 5), (1, 10), (1, 32), (1, 75), (2, 172), (2, 214), (1, 251)]))) (.dual 8 [(7, 0), (1, 1), (1, 3), (6, 11), (6, 18), (2, 32), (2, 71), (2, 107), (2, 116), (2, 133), (6, 151), (6, 189)]))))) (.branch 45 (.branch 30 (.contra 32) (.branch 12 (.pack [107, 116, 122, 118, 100, 3, 249, 150]) (.branch 24 (.branch 40 (.contra 148) (.branch 72 (.contra 150) (.dual 4 [(4, 11), (3, 18), (1, 47), (3, 67), (3, 178), (1, 195), (1, 216), (1, 254), (1, 266)]))) (.branch 15 (.pack [110, 18, 126, 194, 259, 72]) (.dual 2 [(1, 0), (1, 2), (2, 11), (1, 21), (2, 38), (1, 67), (1, 174)]))))) (.branch 15 (.branch 18 (.contra 18) (.pack [116, 126, 172, 7, 38, 103, 254])) (.branch 20 (.pack [21, 140, 2, 239, 38, 163, 10]) (.branch 10 (.branch 9 (.contra 11) (.pack [107, 81, 88, 148, 189])) (.dual 2 [(1, 0), (1, 6), (2, 10), (2, 38), (1, 48), (2, 189)]))))))) (.branch 9 (.branch 5 (.branch 12 (.contra 71) (.branch 30 (.branch 6 (.contra 4) (.branch 18 (.contra 73) (.branch 20 (.contra 224) (.dual 2 [(1, 8), (2, 31), (1, 70), (2, 165), (2, 198), (2, 219), (1, 226)])))) (.branch 120 (.branch 72 (.contra 44) (.branch 8 (.contra 85) (.branch 60 (.pack [39, 219, 181, 37, 133, 2]) (.dual 2 [(1, 0), (1, 2), (1, 57), (2, 72), (1, 163), (2, 222), (1, 234)])))) (.branch 45 (.pack [39, 72, 54, 2, 169, 227, 8]) (.branch 60 (.pack [219, 181, 2, 6, 8, 29]) (.dual 2 [(2, 2), (1, 7), (1, 8), (1, 9), (1, 20), (2, 48), (1, 79)])))))) (.branch 45 (.branch 60 (.contra 39) (.branch 12 (.contra 100) (.branch 72 (.branch 8 (.contra 8) (.branch 120 (.contra 40) (.branch 24 (.contra 150) (.dual 1 [(1, 48), (1, 78), (1, 198), (1, 270)])))) (.branch 30 (.pack [23, 80, 272, 198, 165, 31]) (.branch 18 (.pack [21, 6, 174, 85, 20]) (.dual 2 [(1, 0), (1, 9), (1, 20), (1, 24), (1, 49), (1, 78), (1, 85)])))))) (.branch 24 (.branch 120 (.pack [44, 133, 24, 234, 27, 85, 20, 1]) (.branch 6 (.pack [79, 5, 6, 78, 0, 3, 235, 20]) (.dual 4 [(3, 10), (1, 15), (2, 20), (4, 22), (2, 29), (1, 94), (4, 163), (4, 198)]))) (.branch 20 (.pack [21, 78, 163, 8, 201, 19, 31]) (.dual 8 [(3, 0), (2, 3), (3, 6), (4, 8), (2, 13), (4, 15), (2, 31), (2, 37), (5, 48), (4, 85), (6, 198), (4, 270)]))))) (.branch 120 (.branch 72 (.contra 44) (.branch 24 (.branch 20 (.contra 24) (.branch 30 (.contra 27) (.branch 18 (.contra 133) (.dual 2 [(1, 0), (2, 10), (1, 20), (2, 39), (1, 49), (2, 57), (1, 83)])))) (.branch 60 (.branch 40 (.contra 37) (.pack [39, 87, 21, 15, 0, 58])) (.branch 30 (.branch 40 (.contra 31) (.dual 1 [(1, 0), (1, 2), (1, 14), (1, 23), (1, 89)])) (.dual 8 [(7, 0), (6, 2), (1, 3), (4, 9), (2, 68), (2, 93), (4, 109), (7, 118), (1, 174)]))))) (.branch 60 (.branch 45 (.contra 39) (.branch 20 (.branch 15 (.contra 19) (.branch 18 (.contra 21) (.branch 30 (.contra 25) (.dual 2 [(1, 0), (2, 2), (1, 10), (1, 13), (1, 29), (1, 82), (1, 162)])))) (.branch 40 (.branch 24 (.contra 29) (.dual 1 [(1, 0), (1, 9), (1, 15), (1, 58), (1, 137)])) (.dual 6 [(5, 0), (6, 13), (2, 22), (1, 50), (4, 58), (1, 60), (4, 94), (2, 134), (2, 213)])))) (.branch 24 (.branch 8 (.branch 6 (.contra 5) (.branch 12 (.contra 10) (.pack [47, 21, 70, 9, 150]))) (.branch 18 (.branch 20 (.contra 21) (.branch 72 (.contra 22) (.dual 2 [(1, 1), (2, 4), (2, 20), (1, 118), (1, 174)]))) (.dual 2 [(2, 0), (1, 2), (1, 17), (1, 20), (1, 64), (1, 114), (2, 150)]))) (.branch 18 (.branch 20 (.contra 21) (.branch 45 (.branch 30 (.contra 23) (.branch 12 (.contra 118) (.pack [195, 213, 49]))) (.dual 2 [(1, 1), (1, 3), (1, 4), (1, 49), (1, 95), (1, 213), (1, 279)]))) (.dual 4 [(3, 0), (1, 1), (3, 2), (1, 4), (2, 9), (2, 14), (1, 17), (2, 250), (2, 293)]))))))))) (.branch 120 (.branch 40 (.branch 30 (.contra 31) (.branch 60 (.contra 37) (.branch 360 (.branch 36 (.contra 33) (.branch 45 (.contra 36) (.branch 90 (.contra 45) (.branch 72 (.contra 158) (.dual 2 [(2, 0), (1, 2), (2, 9), (1, 24), (1, 57), (2, 99), (2, 124)]))))) (.branch 5 (.branch 6 (.contra 66) (.branch 8 (.pack [9, 53, 68, 215, 69, 8, 214, 218]) (.branch 20 (.pack [2, 24, 121, 109, 38, 273, 136]) (.dual 3 [(1, 1), (2, 20), (3, 38), (1, 57), (1, 59), (1, 109), (2, 183), (3, 222), (2, 290)])))) (.branch 45 (.branch 72 (.contra 40) (.branch 18 (.contra 136) (.dual 2 [(1, 0), (2, 9), (1, 20), (1, 26), (1, 121), (1, 151), (1, 237), (1, 290), (1, 294), (1, 301)]))) (.branch 10 (.branch 8 (.contra 9) (.branch 15 (.contra 109) (.dual 4 [(3, 0), (1, 3), (2, 11), (3, 16), (3, 24), (1, 28), (1, 38), (1, 177), (2, 199), (1, 280)]))) (.branch 24 (.branch 15 (.contra 20) (.branch 20 (.contra 24) (.dual 4 [(1, 0), (1, 5), (2, 12), (4, 38), (3, 47), (2, 61), (2, 63)]))) (.dual 4 [(2, 0), (1, 3), (2, 8), (3, 16), (2, 38), (1, 61), (2, 93), (2, 177), (2, 271)])))))))) (.branch 30 (.branch 24 (.contra 27) (.branch 45 (.branch 18 (.contra 23) (.branch 90 (.contra 32) (.branch 72 (.contra 40) (.branch 360 (.contra 154) (.dual 2 [(2, 14), (1, 17), (1, 25), (1, 58), (1, 59), (2, 80), (1, 123), (2, 161)]))))) (.branch 72 (.branch 18 (.contra 135) (.branch 90 (.contra 155) (.branch 20 (.pack [139, 142, 17, 25, 236, 52, 14]) (.dual 2 [(1, 0), (1, 1), (1, 4), (2, 8), (2, 14), (2, 41), (1, 191), (1, 289)])))) (.branch 18 (.branch 60 (.branch 20 (.contra 25) (.branch 15 (.pack [15, 124, 14, 255, 18, 4, 50, 104]) (.dual 2 [(2, 6), (1, 13), (1, 16), (2, 45), (2, 58), (1, 113), (2, 161)]))) (.branch 8 (.pack [75, 89, 262, 161, 92, 112, 73]) (.dual 2 [(1, 0), (2, 17), (1, 51), (1, 61), (2, 73), (2, 112), (2, 124)]))) (.branch 60 (.branch 20 (.contra 25) (.dual 2 [(1, 0), (2, 15), (2, 35), (2, 58), (1, 75), (2, 98), (1, 161)])) (.dual 2 [(1, 0), (1, 2), (1, 4), (1, 12), (2, 14), (2, 45), (1, 89), (1, 105), (1, 161)])))))) (.branch 15 (.branch 60 (.branch 12 (.contra 15) (.branch 20 (.contra 19) (.branch 24 (.contra 128) (.dual 2 [(1, 18), (2, 40), (1, 45), (2, 49), (2, 60), (2, 68), (2, 104), (1, 124)])))) (.branch 360 (.branch 90 (.contra 45) (.branch 18 (.contra 124) (.branch 72 (.pack [125, 115, 292, 40, 193, 98, 68]) (.branch 45 (.branch 24 (.contra 127) (.pack [276, 257, 287, 72, 0])) (.dual 2 [(2, 0), (1, 12), (1, 24), (1, 57), (1, 64), (1, 68), (1, 93), (1, 98)]))))) (.branch 5 (.branch 8 (.contra 68) (.branch 12 (.pack [228, 74, 7, 1, 40, 12, 18]) (.dual 2 [(1, 0), (1, 7), (2, 18), (2, 24), (1, 49), (2, 59), (2, 220)]))) (.branch 90 (.branch 18 (.contra 18) (.branch 45 (.pack [110, 151, 40, 26, 233, 1]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 11), (2, 93), (2, 129)]))) (.branch 8 (.branch 20 (.contra 93) (.dual 2 [(2, 7), (1, 8), (1, 16), (1, 40), (2, 47), (1, 63), (1, 257)])) (.dual 4 [(1, 3), (1, 6), (2, 12), (4, 24), (4, 40), (1, 48), (3, 49), (2, 61), (1, 64)])))))) (.branch 90 (.branch 360 (.contra 45) (.branch 45 (.branch 72 (.contra 40) (.branch 24 (.contra 151) (.branch 5 (.branch 6 (.contra 67) (.dual 2 [(1, 11), (1, 35), (1, 59), (2, 122), (1, 184), (1, 192), (1, 214), (1, 223), (1, 300)])) (.dual 2 [(1, 1), (2, 11), (2, 26), (1, 119), (1, 175), (2, 233)])))) (.branch 72 (.branch 8 (.branch 9 (.contra 8) (.branch 10 (.contra 88) (.dual 2 [(2, 0), (1, 2), (2, 90), (2, 152), (1, 214), (1, 260)]))) (.dual 2 [(1, 0), (1, 1), (1, 2), (2, 11), (2, 22), (2, 35), (1, 210), (1, 288)])) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 11), (2, 24), (2, 35), (2, 214)])))) (.branch 24 (.branch 20 (.contra 24) (.branch 8 (.pack [5, 10, 47, 57, 87, 40, 96]) (.dual 3 [(3, 0), (2, 12), (1, 13), (3, 22), (3, 57), (1, 98), (2, 149), (1, 281)]))) (.branch 36 (.branch 12 (.branch 9 (.contra 12) (.branch 18 (.contra 16) (.dual 4 [(4, 1), (2, 13), (3, 26), (1, 40), (2, 106), (1, 142), (2, 156), (4, 168)]))) (.branch 72 (.pack [142, 40, 191, 8, 41, 0]) (.dual 4 [(1, 0), (1, 2), (1, 6), (3, 26), (1, 48), (2, 51), (1, 59), (2, 87), (2, 98), (2, 156), (2, 168)]))) (.branch 360 (.branch 60 (.branch 72 (.contra 41) (.dual 5 [(4, 0), (1, 2), (1, 53), (2, 87), (3, 98), (1, 209), (2, 212), (2, 268), (3, 285), (4, 296)])) (.dual 4 [(2, 1), (2, 2), (1, 6), (2, 8), (2, 40), (2, 53), (1, 98), (3, 238), (2, 287)])) (.dual 4 [(3, 0), (2, 2), (1, 6), (2, 13), (4, 40), (1, 53), (2, 63), (2, 87), (1, 298)])))))))) (.branch 60 (.branch 15 (.branch 12 (.contra 15) (.branch 20 (.contra 19) (.branch 24 (.branch 40 (.contra 20) (.branch 8 (.contra 94) (.branch 18 (.branch 90 (.contra 18) (.branch 72 (.contra 22) (.dual 2 [(1, 7), (2, 48), (2, 58), (1, 111), (2, 131), (1, 243)]))) (.dual 2 [(1, 0), (2, 14), (2, 35), (2, 41), (1, 50), (1, 60), (2, 72)])))) (.branch 36 (.pack [104, 131, 35, 50, 7, 33, 258, 304]) (.branch 90 (.branch 18 (.contra 18) (.branch 10 (.pack [7, 11, 14, 110, 49, 38]) (.dual 6 [(1, 0), (2, 32), (6, 41), (4, 50), (2, 58), (4, 72), (5, 77), (2, 103), (1, 162)]))) (.dual 4 [(1, 0), (2, 14), (2, 41), (2, 49), (1, 50), (3, 60), (4, 72), (2, 92), (2, 95), (2, 137)])))))) (.branch 90 (.branch 36 (.contra 35) (.branch 24 (.branch 40 (.contra 29) (.branch 72 (.contra 152) (.branch 45 (.pack [149, 32, 143, 13, 5, 192, 48]) (.dual 2 [(2, 0), (1, 2), (2, 10), (2, 11), (1, 25), (1, 58), (2, 132)])))) (.branch 12 (.branch 10 (.contra 13) (.pack [101, 119, 1, 41, 91, 32, 170])) (.branch 45 (.branch 30 (.contra 32) (.branch 20 (.contra 143) (.dual 2 [(1, 8), (1, 11), (1, 36), (1, 41), (1, 67), (1, 162), (1, 166), (1, 192), (1, 196)]))) (.dual 4 [(3, 0), (1, 2), (1, 9), (3, 11), (3, 25), (3, 38), (1, 41), (1, 58), (1, 84), (1, 175), (1, 196), (2, 212)]))))) (.branch 40 (.branch 24 (.contra 29) (.branch 8 (.pack [9, 77, 91, 162, 8, 36, 69, 264]) (.branch 30 (.branch 20 (.contra 25) (.dual 2 [(1, 0), (2, 13), (2, 33), (2, 58), (1, 80), (2, 137), (1, 165)])) (.dual 3 [(3, 0), (2, 2), (1, 12), (2, 13), (2, 33), (1, 36), (3, 137), (1, 200), (1, 225)])))) (.branch 30 (.branch 20 (.contra 25) (.branch 45 (.branch 18 (.contra 23) (.dual 2 [(2, 0), (2, 8), (1, 13), (2, 58), (1, 123), (2, 149), (1, 284)])) (.dual 4 [(1, 0), (1, 5), (2, 6), (2, 12), (2, 13), (4, 41), (3, 47), (4, 58), (2, 113)]))) (.branch 12 (.branch 10 (.contra 13) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 10), (2, 16), (2, 41), (2, 225)])) (.branch 24 (.branch 72 (.pack [22, 28, 41, 5, 2, 164]) (.dual 2 [(1, 0), (2, 2), (1, 5), (1, 47), (2, 113), (2, 149)])) (.dual 2 [(2, 0), (1, 2), (1, 8), (1, 26), (1, 41), (1, 113), (1, 200), (1, 212)]))))))) (.branch 24 (.branch 72 (.branch 18 (.contra 22) (.branch 36 (.contra 28) (.branch 8 (.branch 6 (.contra 5) (.branch 9 (.contra 8) (.branch 12 (.contra 10) (.dual 2 [(1, 2), (1, 9), (2, 47), (1, 70), (1, 88), (1, 97), (1, 129), (1, 147), (1, 253)])))) (.branch 360 (.branch 90 (.contra 43) (.branch 40 (.contra 147) (.dual 2 [(1, 0), (1, 2), (1, 79), (2, 106), (2, 127), (1, 139), (1, 164), (1, 188)]))) (.branch 9 (.pack [79, 164, 20, 202, 11, 226]) (.branch 90 (.pack [38, 129, 32, 241, 1]) (.dual 2 [(2, 0), (1, 2), (1, 17), (1, 20), (1, 64), (1, 114)]))))))) (.branch 18 (.branch 30 (.branch 45 (.contra 23) (.branch 8 (.pack [5, 96, 10, 97, 70, 47, 14, 263]) (.branch 10 (.pack [112, 114, 14, 111, 4, 16, 48]) (.dual 2 [(2, 0), (1, 2), (2, 16), (2, 20), (1, 73), (2, 132), (1, 205)])))) (.branch 360 (.branch 10 (.contra 111) (.branch 90 (.contra 132) (.dual 2 [(2, 2), (1, 6), (2, 16), (2, 36), (2, 47), (1, 102), (1, 243)]))) (.branch 12 (.branch 8 (.contra 10) (.branch 36 (.contra 16) (.branch 4 (.pack [3, 1, 63, 20, 2, 206]) (.dual 2 [(1, 7), (1, 20), (1, 48), (1, 56), (1, 83), (1, 122), (1, 223)])))) (.branch 8 (.pack [5, 96, 20, 47, 2, 11]) (.dual 2 [(1, 2), (2, 6), (2, 20), (1, 26), (1, 59), (2, 166)]))))) (.branch 45 (.branch 30 (.branch 90 (.contra 32) (.branch 8 (.pack [5, 267, 97, 10, 70, 47, 86, 20]) (.dual 2 [(1, 2), (1, 4), (1, 62), (2, 114), (2, 123), (2, 127), (2, 165)]))) (.branch 8 (.pack [5, 10, 47, 26, 86, 20, 216]) (.branch 15 (.pack [127, 20, 26, 7, 72, 1]) (.dual 8 [(6, 0), (1, 1), (5, 2), (3, 11), (5, 12), (1, 26), (6, 36), (2, 59), (2, 122), (1, 184), (2, 240), (2, 282)])))) (.branch 8 (.branch 6 (.contra 5) (.branch 12 (.contra 10) (.dual 2 [(1, 2), (1, 9), (1, 11), (1, 20), (2, 47), (1, 70), (1, 97), (1, 102), (1, 145)]))) (.branch 40 (.branch 15 (.contra 20) (.dual 4 [(3, 0), (1, 1), (2, 2), (1, 3), (2, 11), (4, 33), (2, 114), (2, 230), (2, 274)])) (.dual 1980 [(1188, 0), (660, 1), (1320, 2), (440, 4), (330, 7), (660, 11), (660, 12), (880, 14), (540, 17), (165, 55), (165, 74), (660, 102), (1320, 145)])))))) (.branch 30 (.branch 45 (.branch 18 (.contra 23) (.branch 90 (.contra 32) (.branch 36 (.pack [123, 26, 179, 14, 80, 33, 217]) (.dual 2 [(1, 1), (2, 4), (2, 8), (2, 14), (1, 17), (2, 36), (1, 52)])))) (.branch 72 (.branch 360 (.branch 90 (.contra 43) (.branch 20 (.contra 139) (.dual 2 [(2, 0), (2, 8), (2, 14), (1, 16), (1, 33), (1, 117), (2, 188)]))) (.branch 10 (.branch 15 (.contra 14) (.dual 2 [(1, 1), (2, 4), (2, 8), (1, 17), (1, 52), (2, 112), (2, 283)])) (.dual 4 [(1, 0), (1, 1), (1, 2), (3, 4), (4, 8), (3, 17), (2, 18), (2, 38), (2, 51), (2, 130)]))) (.branch 18 (.branch 9 (.pack [6, 73, 48, 14, 63, 105, 84]) (.dual 4 [(1, 1), (4, 4), (3, 17), (2, 33), (2, 51), (1, 52), (2, 92), (2, 95), (4, 112)])) (.branch 20 (.branch 12 (.contra 17) (.dual 4 [(4, 4), (1, 9), (3, 14), (2, 33), (4, 52), (2, 84), (1, 95), (2, 105)])) (.dual 4 [(1, 0), (3, 1), (3, 4), (2, 9), (1, 12), (2, 14), (2, 33), (1, 84), (2, 103), (1, 308)]))))) (.branch 12 (.branch 36 (.branch 9 (.contra 12) (.branch 18 (.contra 16) (.branch 72 (.branch 8 (.contra 90) (.dual 2 [(1, 0), (1, 1), (1, 3), (1, 26), (2, 38), (1, 74), (2, 106), (1, 229)])) (.dual 2 [(2, 1), (1, 7), (1, 9), (1, 26), (1, 33), (1, 67), (1, 74), (1, 248)])))) (.branch 90 (.branch 72 (.branch 40 (.contra 38) (.branch 360 (.contra 43) (.dual 2 [(1, 0), (1, 1), (1, 3), (1, 8), (1, 11), (2, 18), (1, 88), (2, 122)]))) (.dual 4 [(1, 1), (3, 3), (2, 9), (2, 11), (4, 18), (2, 36), (3, 56), (1, 67), (2, 84), (1, 122)])) (.branch 360 (.dual 4 [(4, 1), (1, 6), (4, 86), (2, 99), (4, 115), (2, 117), (3, 170), (1, 299)]) (.branch 4 (.pack [3, 1, 64, 63, 2]) (.dual 8 [(3, 0), (1, 6), (4, 7), (4, 8), (4, 9), (2, 48), (1, 56), (4, 74), (1, 299), (2, 306), (2, 307)]))))) (.branch 90 (.branch 72 (.branch 40 (.contra 38) (.branch 360 (.contra 43) (.dual 2 [(2, 0), (1, 2), (1, 8), (1, 11), (2, 18), (1, 26), (1, 59), (1, 88)]))) (.dual 8 [(8, 0), (5, 2), (4, 9), (4, 11), (8, 18), (3, 26), (2, 33), (2, 36), (3, 59), (4, 84)])) (.branch 36 (.dual 12 [(9, 0), (2, 2), (3, 7), (10, 8), (2, 9), (6, 26), (10, 33), (2, 48), (1, 49), (6, 59), (4, 207), (4, 231), (2, 277)]) (.dual 2 [(1, 0), (2, 2), (1, 7), (2, 8), (2, 36), (1, 49)])))))))))

theorem cert_M360_d360_ok : checkIndexedCert rels360 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 60, 72, 90, 120, 180, 360] [] (some 11) cert_M360_d360 = true := by
  decide

theorem count_cert_M360_d360 (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 60, 72, 90, 120, 180, 360] ≤ 11 := by
  have hU : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 60, 72, 90, 120, 180, 360] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 360 rels360 S rels360_valid huff cert_M360_d360 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 60, 72, 90, 120, 180, 360] [] (some 11) hU hA cert_M360_d360_ok

theorem bound_M360_d360 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs360 360) :
    S.length ≤ 11 := by
  have hpref : prefixDivs divs360 360 = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 60, 72, 90, 120, 180, 360] := by decide
  rw [hpref] at hsub
  have h1 := length_le_countP_of_subset S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 60, 72, 90, 120, 180, 360] hnd hsub
  have h2 := count_cert_M360_d360 S huff (by simp)
  exact Nat.le_trans h1 h2

theorem prefix_profile_bound_M360 (d : Nat) (hd : d ∈ divs360)
    (S : List Nat) (huff : UnitFractionFree S) (hnd : S.Nodup)
    (hsub : ∀ x ∈ S, x ∈ prefixDivs divs360 d) :
    S.length ≤ profile360 d := by
  unfold divs360 at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound_M360_d1 S huff hnd hsub
  · exact bound_M360_d2 S huff hnd hsub
  · exact bound_M360_d3 S huff hnd hsub
  · exact bound_M360_d4 S huff hnd hsub
  · exact bound_M360_d6 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M360_d6 S huff hnd hsub
  · exact bound_M360_d8 S huff hnd hsub
  · exact bound_M360_d9 S huff hnd hsub
  · exact bound_M360_d15 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M360_d15 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M360_d15 S huff hnd hsub
  · exact bound_M360_d30 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M360_d30 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M360_d30 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M360_d30 S huff hnd hsub
  · exact bound_M360_d60 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M360_d60 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M360_d60 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M360_d60 S huff hnd hsub
  · exact bound_M360_d360 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M360_d360 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M360_d360 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M360_d360 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M360_d360 S huff hnd hsub

def witnessM360 : List Nat := [1, 2, 4, 8, 9, 10, 24, 30, 36, 60, 360]

theorem witness_M360_valid :
    UnitFractionFree witnessM360 ∧ witnessM360.Nodup ∧ witnessM360.length = 11 ∧
    (∀ x ∈ witnessM360, x ∈ divs360) := by
  have hw := checkWitnessUFF_sound 360 witnessM360 (by decide)
  exact ⟨hw.1, hw.2, by decide, by decide⟩

def cM360 : PosRat := baseDensity primePowers360
theorem cM360_eq : PosRat.eqv cM360 ⟨4, 13, by decide⟩ := by
  unfold PosRat.eqv cM360 primePowers360
  decide

theorem density_norm_M360 :
    PosRat.eqv (PosRat.mul cM360 (weightedRecipDiffSum (divs360.map (fun d => (d, (prefixDivs divs360 d).length))))) ⟨1, 1, by decide⟩ := by
  unfold PosRat.eqv cM360 primePowers360 divs360
  decide

def densityM360 : PosRat := PosRat.mul cM360 (weightedRecipDiffSum profileList360)
theorem density_bound_M360 : PosRat.eqv densityM360 ⟨163, 195, by decide⟩ := by
  unfold PosRat.eqv densityM360 cM360 primePowers360 profileList360 divs360
  decide

/-! ## Modulus M = 720 -/

def primePowers720 : List (Nat × Nat) := [(2, 4), (3, 2), (5, 1)]
def divs720 : List Nat := [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 180, 240, 360, 720]

theorem primePowers720_valid : ValidPrimePowers primePowers720 :=
  validPrimePowersB_sound primePowers720 (by decide)

theorem primePowers720_prod : prodPrimePowers primePowers720 = 720 := by
  decide

theorem divisor_block_decomp_M720 (n : Nat) (hn : 0 < n) :
    ∃ m d : Nat, m * d = n ∧ d ∣ 720 ∧ 0 < m ∧ InBaseSet primePowers720 m := by
  have h := factorByPrimes_spec primePowers720 primePowers720_valid n hn
  rw [primePowers720_prod] at h
  exact ⟨(factorByPrimes primePowers720 n).1, (factorByPrimes primePowers720 n).2, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem divisor_block_unique_M720 (m1 d1 m2 d2 : Nat)
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hdvd1 : d1 ∣ 720) (hdvd2 : d2 ∣ 720)
    (hb1 : InBaseSet primePowers720 m1) (hb2 : InBaseSet primePowers720 m2)
    (heq : m1 * d1 = m2 * d2) : m1 = m2 ∧ d1 = d2 := by
  rw [← primePowers720_prod] at hdvd1 hdvd2
  exact divisor_block_unique primePowers720 primePowers720_valid m1 d1 m2 d2 hm1 hm2 hd1 hd2 hdvd1 hdvd2 hb1 hb2 heq

def rels720 : RelTree := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (2, [3, 6])) (.leaf (10, [18, 40, 80, 144]))) (.leaf (3, [4, 16, 80, 120]))) (.node (.node (.leaf (9, [15, 36, 60])) (.leaf (3, [4, 30, 36, 80, 144, 360]))) (.leaf (6, [10, 18, 120, 360])))) (.node (.node (.node (.leaf (2, [3, 9, 18])) (.leaf (16, [30, 72, 120, 144]))) (.leaf (5, [6, 40, 180, 360]))) (.node (.leaf (20, [24, 180, 360])) (.leaf (9, [12, 80, 90, 240]))))) (.node (.node (.node (.node (.leaf (24, [30, 120])) (.leaf (12, [30, 45, 48, 144]))) (.leaf (4, [5, 45, 60, 90]))) (.node (.node (.leaf (12, [30, 36, 45])) (.leaf (5, [15, 16, 30, 36, 144, 360]))) (.leaf (8, [12, 60, 72, 90])))) (.node (.node (.node (.leaf (6, [8, 36, 72])) (.leaf (20, [30, 144, 180, 240]))) (.leaf (5, [9, 18, 48, 80]))) (.node (.leaf (40, [60, 180, 360])) (.leaf (9, [20, 36, 40, 120])))))) (.node (.node (.node (.node (.node (.leaf (12, [16, 48])) (.leaf (12, [16, 90, 144, 360]))) (.leaf (3, [5, 10, 48, 80]))) (.node (.node (.leaf (10, [18, 36, 60])) (.leaf (4, [5, 48, 80, 90, 180]))) (.leaf (6, [16, 20, 30, 48])))) (.node (.node (.node (.leaf (4, [6, 20, 30])) (.leaf (16, [45, 48, 80, 144]))) (.leaf (5, [8, 20, 60, 120]))) (.node (.leaf (24, [45, 72, 180])) (.leaf (9, [16, 30, 120, 144]))))) (.node (.node (.node (.node (.leaf (45, [72, 120])) (.leaf (15, [40, 45, 80, 144]))) (.leaf (4, [6, 30, 36, 45]))) (.node (.node (.leaf (16, [24, 72, 144])) (.leaf (5, [16, 18, 40, 45, 48, 72]))) (.leaf (8, [18, 20, 90, 120])))) (.node (.node (.node (.leaf (8, [12, 36, 72])) (.leaf (24, [45, 80, 240, 360]))) (.leaf (6, [8, 36, 120, 180]))) (.node (.leaf (2, [3, 8, 40, 60])) (.leaf (10, [16, 45, 80, 360]))))))) (.node (.node (.node (.node (.node (.node (.leaf (8, [9, 72])) (.leaf (10, [24, 36, 45, 120]))) (.leaf (3, [4, 20, 48, 80]))) (.node (.node (.leaf (10, [15, 40, 120])) (.leaf (3, [5, 16, 30, 40, 80]))) (.leaf (6, [10, 24, 72, 90])))) (.node (.node (.node (.leaf (3, [5, 10, 30])) (.leaf (16, [36, 72, 80, 120]))) (.leaf (5, [8, 16, 120, 240]))) (.node (.leaf (20, [48, 60, 80])) (.leaf (9, [15, 40, 72, 180]))))) (.node (.node (.node (.node (.leaf (36, [45, 180])) (.leaf (15, [24, 90, 120, 180]))) (.leaf (4, [6, 18, 40, 360]))) (.node (.node (.leaf (15, [24, 60, 120])) (.leaf (2, [3, 15, 18, 36, 60]))) (.leaf (8, [15, 30, 72, 90])))) (.node (.node (.node (.leaf (6, [10, 24, 40])) (.leaf (20, [45, 80, 120, 144]))) (.leaf (5, [12, 16, 20, 240]))) (.node (.leaf (48, [80, 180, 360])) (.leaf (10, [15, 45, 144, 240])))))) (.node (.node (.node (.node (.node (.leaf (16, [20, 80])) (.leaf (12, [20, 40, 180, 360]))) (.leaf (3, [9, 10, 15, 18]))) (.node (.node (.leaf (12, [18, 40, 360])) (.leaf (2, [5, 9, 12, 18, 20]))) (.leaf (8, [12, 36, 120, 180])))) (.node (.node (.node (.leaf (5, [8, 16, 80])) (.leaf (18, [40, 60, 90, 360]))) (.leaf (5, [9, 15, 60, 180]))) (.node (.leaf (30, [48, 144, 180])) (.leaf (9, [16, 45, 72, 80]))))) (.node (.node (.node (.node (.leaf (72, [120, 180])) (.leaf (16, [24, 90, 180, 240]))) (.leaf (4, [9, 15, 20, 45]))) (.node (.node (.leaf (16, [40, 48, 60])) (.leaf (4, [12, 18, 20, 40, 45, 72]))) (.leaf (8, [20, 24, 36, 180])))) (.node (.node (.node (.leaf (9, [10, 120, 360])) (.leaf (30, [72, 120, 144, 240]))) (.leaf (6, [8, 60, 72, 90]))) (.node (.leaf (2, [5, 6, 8, 120])) (.leaf (10, [16, 72, 80, 90])))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (5, [6, 30])) (.leaf (10, [24, 30, 45, 360]))) (.leaf (3, [4, 18, 60, 90]))) (.node (.node (.leaf (10, [12, 72, 360])) (.leaf (4, [9, 10, 60, 80, 144, 360]))) (.leaf (6, [10, 20, 90, 180])))) (.node (.node (.node (.leaf (3, [4, 18, 36])) (.leaf (16, [36, 48, 90, 360]))) (.leaf (5, [6, 48, 144, 180]))) (.node (.leaf (20, [36, 60, 180])) (.leaf (9, [15, 36, 72, 360]))))) (.node (.node (.node (.node (.leaf (30, [40, 120])) (.leaf (15, [20, 144, 180, 240]))) (.leaf (4, [6, 15, 90, 180]))) (.node (.node (.leaf (15, [20, 80, 240])) (.leaf (3, [5, 16, 24, 60, 80]))) (.leaf (8, [15, 24, 90, 180])))) (.node (.node (.node (.leaf (6, [9, 30, 45])) (.leaf (20, [45, 48, 240, 360]))) (.leaf (5, [9, 24, 30, 72]))) (.node (.leaf (45, [72, 180, 360])) (.leaf (9, [24, 30, 45, 72])))))) (.node (.node (.node (.node (.node (.leaf (15, [18, 90])) (.leaf (12, [18, 60, 120, 360]))) (.leaf (3, [5, 16, 20, 48]))) (.node (.node (.leaf (12, [15, 90, 180])) (.leaf (3, [5, 24, 30, 36, 80, 90, 144]))) (.leaf (8, [10, 72, 144, 240])))) (.node (.node (.node (.leaf (5, [6, 40, 120])) (.leaf (18, [30, 72, 180, 360]))) (.leaf (5, [8, 24, 45, 90]))) (.node (.leaf (30, [40, 180, 360])) (.leaf (9, [16, 40, 48, 360]))))) (.node (.node (.node (.node (.leaf (60, [72, 360])) (.leaf (16, [20, 180, 240, 360]))) (.leaf (4, [9, 12, 20, 180]))) (.node (.node (.leaf (16, [30, 48, 120])) (.leaf (2, [3, 18, 20, 40, 45, 72]))) (.leaf (8, [18, 24, 60, 90])))) (.node (.node (.node (.leaf (8, [15, 24, 60])) (.leaf (24, [72, 80, 90, 240]))) (.leaf (6, [8, 45, 60, 360]))) (.node (.leaf (2, [3, 10, 16, 240])) (.leaf (10, [16, 48, 80, 240]))))))) (.node (.node (.node (.node (.node (.node (.leaf (9, [12, 36])) (.leaf (10, [30, 36, 45, 60]))) (.leaf (3, [5, 9, 72, 120]))) (.node (.node (.leaf (10, [16, 40, 80])) (.leaf (3, [4, 30, 36, 72, 120]))) (.leaf (6, [15, 16, 48, 60])))) (.node (.node (.node (.leaf (4, [5, 36, 45])) (.leaf (16, [40, 48, 90, 180]))) (.leaf (5, [8, 18, 80, 144]))) (.node (.leaf (24, [40, 72, 360])) (.leaf (9, [15, 48, 80, 90]))))) (.node (.node (.node (.node (.leaf (40, [48, 240])) (.leaf (15, [36, 48, 72, 240]))) (.leaf (4, [6, 20, 36, 180]))) (.node (.node (.leaf (16, [18, 240, 360])) (.leaf (5, [15, 18, 30, 36, 60]))) (.leaf (8, [15, 40, 45, 90])))) (.node (.node (.node (.leaf (8, [10, 48, 240])) (.leaf (20, [48, 80, 90, 180]))) (.leaf (5, [15, 16, 20, 48]))) (.node (.leaf (60, [144, 180, 240])) (.leaf (10, [15, 72, 90, 120])))))) (.node (.node (.node (.node (.node (.leaf (18, [30, 45])) (.leaf (12, [20, 48, 144, 180]))) (.leaf (4, [5, 30, 90, 180]))) (.node (.node (.leaf (12, [20, 36, 180])) (.leaf (2, [5, 8, 15, 16, 36, 90, 144]))) (.leaf (8, [12, 45, 60, 360])))) (.node (.node (.node (.leaf (5, [9, 15, 45])) (.leaf (18, [45, 48, 144, 180]))) (.leaf (5, [9, 16, 72, 80]))) (.node (.leaf (36, [60, 120, 360])) (.leaf (9, [20, 24, 80, 144]))))) (.node (.node (.node (.node (.leaf (90, [144, 240])) (.leaf (16, [30, 60, 120, 240]))) (.leaf (4, [10, 12, 18, 90]))) (.node (.node (.leaf (18, [30, 72, 120])) (.leaf (5, [9, 24, 45, 48, 240]))) (.leaf (8, [24, 30, 36, 45])))) (.node (.node (.node (.leaf (9, [12, 48, 144])) (.leaf (3, [4, 18, 60, 120, 360]))) (.leaf (6, [9, 30, 72, 120]))) (.node (.leaf (3, [4, 15, 80, 240])) (.leaf (10, [18, 36, 80, 240]))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (4, [5, 20])) (.leaf (10, [18, 48, 60, 144]))) (.leaf (3, [4, 18, 45, 180]))) (.node (.node (.leaf (9, [16, 36, 48])) (.leaf (4, [5, 36, 80, 144, 360]))) (.leaf (6, [10, 20, 72, 360])))) (.node (.node (.node (.leaf (3, [4, 15, 60])) (.leaf (16, [36, 40, 180, 240]))) (.leaf (5, [6, 45, 144, 240]))) (.node (.leaf (20, [30, 80, 240])) (.leaf (9, [15, 30, 120, 360]))))) (.node (.node (.node (.node (.leaf (24, [40, 60])) (.leaf (12, [36, 40, 60, 72]))) (.leaf (4, [6, 15, 72, 360]))) (.node (.node (.leaf (15, [18, 144, 240])) (.leaf (3, [8, 9, 16, 36, 144]))) (.leaf (8, [15, 24, 72, 360])))) (.node (.node (.node (.leaf (6, [9, 20, 180])) (.leaf (20, [36, 80, 144, 360]))) (.leaf (5, [9, 20, 40, 72]))) (.node (.leaf (40, [72, 144, 240])) (.leaf (9, [20, 40, 45, 72])))))) (.node (.node (.node (.node (.node (.leaf (12, [20, 30])) (.leaf (12, [16, 120, 144, 180]))) (.leaf (3, [5, 12, 30, 60]))) (.node (.node (.leaf (12, [15, 72, 360])) (.leaf (1, [3, 4, 5, 15, 16, 24, 30, 80]))) (.leaf (8, [10, 60, 180, 360])))) (.node (.node (.node (.leaf (4, [10, 12, 15])) (.leaf (16, [45, 60, 80, 90]))) (.leaf (5, [8, 24, 36, 180]))) (.node (.leaf (24, [45, 90, 120])) (.leaf (9, [16, 36, 72, 144]))))) (.node (.node (.node (.node (.leaf (48, [72, 144])) (.leaf (15, [45, 48, 60, 144]))) (.leaf (4, [9, 10, 40, 72]))) (.node (.node (.leaf (16, [30, 40, 240])) (.leaf (2, [5, 8, 12, 18, 45, 72]))) (.leaf (8, [18, 24, 45, 180])))) (.node (.node (.node (.leaf (8, [15, 18, 360])) (.leaf (24, [45, 120, 144, 240]))) (.leaf (6, [8, 40, 80, 240]))) (.node (.leaf (2, [3, 9, 24, 72])) (.leaf (10, [16, 45, 120, 144]))))))) (.node (.node (.node (.node (.node (.node (.leaf (8, [12, 24])) (.leaf (10, [24, 40, 48, 80]))) (.leaf (3, [5, 8, 180, 360]))) (.node (.node (.leaf (10, [15, 48, 80])) (.leaf (5, [15, 18, 30, 40, 72, 180]))) (.leaf (6, [10, 36, 45, 60])))) (.node (.node (.node (.leaf (4, [5, 24, 120])) (.leaf (16, [40, 45, 120, 144]))) (.leaf (5, [8, 18, 60, 360]))) (.node (.leaf (24, [36, 90, 360])) (.leaf (9, [15, 40, 90, 120]))))) (.node (.node (.node (.node (.leaf (36, [60, 90])) (.leaf (15, [36, 45, 72, 360]))) (.leaf (4, [6, 18, 48, 144]))) (.node (.node (.leaf (15, [36, 40, 72])) (.leaf (3, [5, 16, 30, 48, 60]))) (.leaf (8, [15, 36, 45, 120])))) (.node (.node (.node (.leaf (8, [9, 120, 180])) (.leaf (20, [48, 72, 80, 360]))) (.leaf (5, [12, 18, 20, 90]))) (.node (.leaf (48, [90, 180, 240])) (.leaf (10, [15, 48, 144, 180])))))) (.node (.node (.node (.node (.node (.leaf (18, [20, 180])) (.leaf (12, [20, 45, 144, 240]))) (.leaf (4, [5, 30, 72, 360]))) (.node (.node (.leaf (12, [18, 48, 144])) (.leaf (2, [3, 8, 36, 90, 360]))) (.leaf (8, [12, 40, 80, 240])))) (.node (.node (.node (.leaf (5, [8, 24, 30])) (.leaf (18, [40, 80, 90, 144]))) (.leaf (5, [9, 16, 45, 240]))) (.node (.leaf (30, [72, 90, 120])) (.leaf (9, [20, 24, 60, 360]))))) (.node (.node (.node (.node (.leaf (80, [144, 180])) (.leaf (16, [30, 45, 240, 360]))) (.leaf (4, [9, 18, 20, 30]))) (.node (.node (.leaf (18, [24, 120, 180])) (.leaf (5, [9, 20, 45, 80, 240]))) (.leaf (8, [20, 24, 48, 80])))) (.node (.node (.node (.leaf (9, [12, 40, 360])) (.leaf (30, [80, 90, 180, 240]))) (.leaf (6, [9, 24, 120, 180]))) (.node (.leaf (2, [5, 6, 12, 20])) (.leaf (10, [18, 30, 144, 240])))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (6, [9, 18])) (.leaf (10, [24, 30, 72, 90]))) (.leaf (3, [4, 20, 40, 120]))) (.node (.node (.leaf (10, [12, 90, 180])) (.leaf (9, [24, 30, 60, 80, 144]))) (.leaf (6, [10, 24, 48, 240])))) (.node (.node (.node (.leaf (3, [5, 8, 120])) (.leaf (16, [36, 60, 72, 240]))) (.leaf (5, [6, 72, 90, 120]))) (.node (.leaf (20, [45, 48, 144])) (.leaf (9, [15, 36, 90, 180]))))) (.node (.node (.node (.node (.leaf (30, [48, 80])) (.leaf (15, [24, 72, 120, 360]))) (.leaf (4, [6, 16, 72, 144]))) (.node (.node (.leaf (15, [24, 45, 360])) (.leaf (2, [8, 9, 10, 15, 18, 24]))) (.leaf (8, [15, 30, 48, 240])))) (.node (.node (.node (.leaf (6, [10, 18, 90])) (.leaf (20, [45, 60, 144, 240]))) (.leaf (5, [12, 15, 24, 120]))) (.node (.leaf (45, [80, 180, 240])) (.leaf (10, [15, 40, 180, 360])))))) (.node (.node (.node (.node (.node (.leaf (15, [24, 40])) (.leaf (12, [18, 80, 90, 240]))) (.leaf (3, [8, 9, 18, 24]))) (.node (.node (.leaf (12, [16, 72, 144])) (.leaf (5, [15, 24, 30, 36, 80, 90, 144]))) (.leaf (8, [12, 30, 180, 360])))) (.node (.node (.node (.leaf (5, [6, 48, 80])) (.leaf (18, [30, 80, 180, 240]))) (.leaf (5, [8, 30, 36, 72]))) (.node (.leaf (30, [45, 144, 240])) (.leaf (9, [16, 40, 80, 90]))))) (.node (.node (.node (.node (.leaf (60, [90, 180])) (.leaf (16, [24, 80, 180, 360]))) (.leaf (4, [9, 12, 30, 45]))) (.node (.node (.leaf (16, [36, 45, 80])) (.leaf (2, [6, 8, 15, 18, 20, 45, 72]))) (.leaf (8, [18, 30, 40, 90])))) (.node (.node (.node (.leaf (8, [18, 24, 36])) (.leaf (30, [48, 180, 240, 360]))) (.leaf (6, [8, 45, 80, 144]))) (.node (.leaf (2, [3, 10, 20, 60])) (.leaf (10, [16, 60, 72, 144]))))))) (.node (.node (.node (.node (.node (.node (.leaf (10, [15, 30])) (.leaf (12, [16, 72, 240, 360]))) (.leaf (3, [5, 10, 40, 120]))) (.node (.node (.leaf (10, [18, 24, 360])) (.leaf (2, [3, 8, 40, 90, 180]))) (.leaf (6, [15, 18, 36, 60])))) (.node (.node (.node (.leaf (4, [6, 16, 48])) (.leaf (16, [45, 48, 60, 360]))) (.leaf (5, [8, 20, 45, 360]))) (.node (.leaf (24, [40, 90, 180])) (.leaf (9, [16, 30, 80, 360]))))) (.node (.node (.node (.node (.leaf (40, [72, 90])) (.leaf (15, [36, 60, 72, 120]))) (.leaf (4, [6, 20, 45, 90]))) (.node (.node (.leaf (16, [20, 144, 180])) (.leaf (2, [5, 8, 15, 16, 40, 48]))) (.leaf (8, [18, 20, 60, 360])))) (.node (.node (.node (.leaf (8, [10, 72, 90])) (.leaf (20, [60, 72, 90, 120]))) (.leaf (6, [8, 30, 180, 360]))) (.node (.leaf (2, [3, 8, 30, 120])) (.leaf (10, [16, 36, 180, 240])))))) (.node (.node (.node (.node (.node (.leaf (20, [30, 60])) (.leaf (12, [20, 72, 90, 120]))) (.leaf (4, [5, 36, 72, 120]))) (.node (.node (.leaf (12, [20, 45, 90])) (.leaf (3, [8, 15, 16, 30, 36, 90, 144]))) (.leaf (8, [12, 45, 80, 144])))) (.node (.node (.node (.leaf (5, [12, 15, 20])) (.leaf (18, [48, 60, 80, 180]))) (.leaf (5, [9, 18, 40, 120]))) (.node (.leaf (36, [80, 90, 240])) (.leaf (9, [20, 30, 45, 180]))))) (.node (.node (.node (.node (.leaf (144, [240, 360])) (.leaf (16, [30, 72, 80, 360]))) (.leaf (4, [10, 15, 16, 48]))) (.node (.node (.leaf (18, [40, 60, 72])) (.leaf (9, [20, 45, 48, 72, 240]))) (.leaf (9, [12, 60, 120, 360])))) (.node (.node (.node (.leaf (9, [15, 24, 360])) (.leaf (2, [3, 9, 30, 80, 144, 360]))) (.leaf (6, [9, 40, 60, 72]))) (.node (.leaf (3, [4, 16, 60, 240])) (.leaf (10, [18, 40, 60, 360])))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (3, [4, 12])) (.leaf (10, [18, 40, 90, 120]))) (.leaf (3, [4, 18, 40, 360]))) (.node (.node (.leaf (9, [16, 24, 144])) (.leaf (3, [5, 9, 80, 144, 360]))) (.leaf (6, [10, 18, 144, 240])))) (.node (.node (.node (.leaf (2, [3, 10, 15])) (.leaf (16, [30, 80, 90, 180]))) (.leaf (5, [6, 45, 120, 360]))) (.node (.leaf (20, [30, 72, 360])) (.leaf (9, [12, 80, 120, 144]))))) (.node (.node (.node (.node (.leaf (24, [36, 72])) (.leaf (12, [36, 40, 45, 120]))) (.leaf (4, [5, 48, 60, 80]))) (.node (.node (.leaf (15, [18, 120, 360])) (.leaf (8, [20, 30, 36, 90, 360]))) (.leaf (8, [15, 20, 180, 360])))) (.node (.node (.node (.leaf (6, [8, 40, 60])) (.leaf (20, [36, 72, 180, 360]))) (.leaf (5, [9, 20, 30, 180]))) (.node (.leaf (40, [72, 120, 360])) (.leaf (9, [20, 36, 48, 80])))))) (.node (.node (.node (.node (.node (.leaf (12, [18, 36])) (.leaf (12, [16, 90, 180, 240]))) (.leaf (3, [5, 12, 24, 120]))) (.node (.node (.leaf (10, [24, 30, 40])) (.leaf (1, [3, 4, 5, 8, 15, 40]))) (.leaf (6, [18, 20, 30, 36])))) (.node (.node (.node (.leaf (4, [9, 12, 18])) (.leaf (16, [45, 48, 90, 120]))) (.leaf (5, [8, 20, 72, 90]))) (.node (.leaf (24, [45, 80, 144])) (.leaf (9, [16, 36, 60, 240]))))) (.node (.node (.node (.node (.leaf (48, [60, 240])) (.leaf (15, [40, 45, 90, 120]))) (.leaf (4, [9, 10, 30, 180]))) (.node (.node (.leaf (16, [24, 80, 120])) (.leaf (2, [5, 8, 12, 15, 40]))) (.leaf (8, [18, 24, 40, 360])))) (.node (.node (.node (.leaf (8, [12, 40, 60])) (.leaf (24, [45, 90, 180, 360]))) (.leaf (6, [8, 40, 72, 360]))) (.node (.leaf (2, [3, 9, 20, 180])) (.leaf (10, [16, 45, 90, 240]))))))) (.node (.node (.node (.node (.node (.node (.leaf (8, [10, 40])) (.leaf (10, [24, 40, 45, 90]))) (.leaf (3, [4, 30, 36, 45]))) (.node (.node (.leaf (10, [15, 45, 90])) (.leaf (5, [15, 16, 30, 40, 80]))) (.leaf (6, [10, 36, 40, 72])))) (.node (.node (.node (.leaf (3, [5, 12, 20])) (.leaf (16, [40, 45, 90, 240]))) (.leaf (5, [8, 16, 144, 180]))) (.node (.leaf (24, [30, 180, 360])) (.leaf (9, [15, 40, 80, 144]))))) (.node (.node (.node (.node (.leaf (36, [48, 144])) (.leaf (15, [36, 40, 120, 180]))) (.leaf (4, [6, 18, 45, 180]))) (.node (.node (.leaf (15, [24, 72, 90])) (.leaf (2, [3, 16, 18, 36, 48]))) (.leaf (8, [15, 36, 40, 180])))) (.node (.node (.node (.leaf (8, [9, 90, 360])) (.leaf (20, [48, 60, 144, 180]))) (.leaf (5, [12, 16, 24, 80]))) (.node (.leaf (48, [90, 144, 360])) (.leaf (10, [15, 48, 120, 240])))))) (.node (.node (.node (.node (.node (.leaf (16, [24, 48])) (.leaf (12, [20, 45, 120, 360]))) (.leaf (4, [5, 24, 180, 360]))) (.node (.node (.leaf (12, [18, 45, 180])) (.leaf (2, [8, 9, 10, 12, 20, 45, 120]))) (.leaf (8, [12, 40, 72, 360])))) (.node (.node (.node (.leaf (5, [8, 20, 40])) (.leaf (18, [40, 72, 80, 240]))) (.leaf (5, [9, 15, 72, 120]))) (.node (.leaf (30, [72, 80, 144])) (.leaf (9, [16, 48, 60, 90]))))) (.node (.node (.node (.node (.leaf (80, [120, 240])) (.leaf (16, [24, 120, 144, 180]))) (.leaf (4, [9, 16, 18, 48]))) (.node (.node (.leaf (18, [24, 90, 360])) (.leaf (2, [5, 8, 15, 18, 45, 60, 72]))) (.leaf (8, [20, 24, 45, 90])))) (.node (.node (.node (.leaf (9, [10, 144, 240])) (.leaf (30, [80, 90, 144, 360]))) (.leaf (6, [9, 24, 90, 360]))) (.node (.leaf (2, [5, 6, 9, 45])) (.leaf (10, [18, 30, 120, 360])))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (6, [8, 24])) (.leaf (10, [24, 30, 48, 240]))) (.leaf (3, [4, 20, 36, 180]))) (.node (.node (.leaf (10, [12, 80, 240])) (.leaf (8, [24, 30, 36, 80, 144, 360]))) (.leaf (6, [10, 24, 45, 360])))) (.node (.node (.node (.leaf (3, [4, 20, 30])) (.leaf (16, [36, 48, 120, 180]))) (.leaf (5, [6, 72, 80, 144]))) (.node (.leaf (20, [36, 72, 120])) (.leaf (9, [15, 36, 80, 240]))))) (.node (.node (.node (.node (.leaf (30, [45, 90])) (.leaf (15, [24, 60, 180, 360]))) (.leaf (4, [6, 16, 60, 240]))) (.node (.node (.leaf (15, [20, 90, 180])) (.leaf (5, [9, 24, 36, 60, 360]))) (.leaf (8, [15, 30, 45, 360])))) (.node (.node (.node (.leaf (6, [10, 16, 240])) (.leaf (20, [45, 60, 120, 360]))) (.leaf (5, [9, 24, 40, 45]))) (.node (.leaf (45, [80, 144, 360])) (.leaf (10, [12, 144, 180, 240])))))) (.node (.node (.node (.node (.node (.leaf (15, [20, 60])) (.leaf (12, [18, 60, 144, 240]))) (.leaf (3, [5, 18, 20, 36]))) (.node (.node (.leaf (12, [16, 60, 240])) (.leaf (4, [15, 16, 24, 30, 36, 90, 144]))) (.leaf (8, [10, 90, 120, 180])))) (.node (.node (.node (.leaf (5, [6, 45, 90])) (.leaf (18, [30, 80, 144, 360]))) (.leaf (5, [8, 24, 48, 80]))) (.node (.leaf (30, [45, 120, 360])) (.leaf (9, [16, 40, 60, 144]))))) (.node (.node (.node (.node (.leaf (60, [80, 240])) (.leaf (16, [24, 72, 240, 360]))) (.leaf (4, [9, 12, 24, 72]))) (.node (.node (.leaf (16, [30, 60, 80])) (.leaf (3, [8, 15, 18, 20, 45, 72]))) (.leaf (8, [18, 30, 36, 120])))) (.node (.node (.node (.leaf (8, [15, 30, 40])) (.leaf (24, [72, 80, 120, 144]))) (.leaf (6, [8, 45, 72, 180]))) (.node (.leaf (2, [3, 10, 18, 90])) (.leaf (10, [16, 48, 90, 180]))))))) (.node (.node (.node (.node (.node (.node (.leaf (10, [12, 60])) (.leaf (12, [15, 144, 180, 240]))) (.leaf (3, [5, 10, 36, 180]))) (.node (.node (.leaf (10, [16, 48, 60])) (.leaf (4, [9, 10, 60, 72, 120]))) (.leaf (6, [15, 18, 24, 360])))) (.node (.node (.node (.leaf (4, [6, 15, 60])) (.leaf (16, [40, 60, 72, 144]))) (.leaf (5, [8, 18, 90, 120]))) (.node (.leaf (24, [40, 80, 240])) (.leaf (9, [16, 24, 240, 360]))))) (.node (.node (.node (.node (.leaf (40, [60, 120])) (.leaf (15, [36, 48, 80, 180]))) (.leaf (4, [6, 20, 40, 120]))) (.node (.node (.leaf (16, [20, 120, 240])) (.leaf (5, [16, 18, 30, 36, 48]))) (.leaf (8, [15, 40, 48, 80])))) (.node (.node (.node (.leaf (8, [10, 60, 120])) (.leaf (20, [60, 72, 80, 144]))) (.leaf (5, [15, 18, 20, 36]))) (.node (.leaf (80, [180, 240, 360])) (.leaf (10, [16, 36, 144, 360])))))) (.node (.node (.node (.node (.node (.leaf (20, [24, 120])) (.leaf (12, [20, 72, 80, 144]))) (.leaf (4, [5, 36, 60, 180]))) (.node (.node (.leaf (12, [20, 40, 120])) (.leaf (3, [5, 16, 30, 36, 144, 360]))) (.leaf (8, [12, 45, 72, 180])))) (.node (.node (.node (.leaf (5, [9, 18, 30])) (.leaf (18, [45, 72, 80, 144]))) (.leaf (5, [9, 18, 36, 180]))) (.node (.leaf (36, [60, 144, 240])) (.leaf (9, [20, 30, 40, 360]))))) (.node (.node (.node (.node (.leaf (120, [180, 360])) (.leaf (16, [30, 60, 144, 180]))) (.leaf (4, [10, 12, 24, 40]))) (.node (.node (.leaf (18, [40, 45, 120])) (.leaf (5, [9, 24, 48, 72, 80]))) (.leaf (9, [12, 48, 240, 360])))) (.node (.node (.node (.leaf (9, [12, 60, 90])) (.leaf (4, [5, 45, 60, 120, 360]))) (.leaf (6, [9, 40, 45, 120]))) (.node (.leaf (3, [4, 15, 90, 180])) (.leaf (10, [18, 36, 90, 180]))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (4, [6, 12])) (.leaf (10, [18, 48, 80, 90]))) (.leaf (3, [4, 18, 48, 144]))) (.node (.node (.leaf (9, [20, 30, 36])) (.leaf (5, [9, 15, 80, 144, 360]))) (.leaf (6, [10, 20, 80, 240])))) (.node (.node (.node (.leaf (3, [4, 16, 48])) (.leaf (16, [36, 45, 120, 240]))) (.leaf (5, [6, 48, 120, 240]))) (.node (.leaf (20, [30, 90, 180])) (.leaf (9, [15, 30, 144, 240]))))) (.node (.node (.node (.node (.leaf (30, [36, 180])) (.leaf (12, [36, 45, 48, 80]))) (.leaf (4, [6, 15, 80, 240]))) (.node (.node (.leaf (15, [20, 72, 360])) (.leaf (4, [15, 16, 20, 36, 40, 90, 144]))) (.leaf (8, [15, 24, 80, 240])))) (.node (.node (.node (.leaf (6, [9, 24, 72])) (.leaf (20, [36, 80, 180, 240]))) (.leaf (5, [9, 20, 45, 60]))) (.node (.leaf (40, [90, 120, 180])) (.leaf (9, [24, 30, 40, 90])))))) (.node (.node (.node (.node (.node (.leaf (15, [16, 240])) (.leaf (12, [18, 48, 240, 360]))) (.leaf (3, [5, 12, 36, 45]))) (.node (.node (.leaf (12, [15, 80, 240])) (.leaf (2, [3, 15, 24, 36, 80, 90, 144]))) (.leaf (8, [10, 72, 120, 360])))) (.node (.node (.node (.leaf (5, [6, 36, 180])) (.leaf (16, [48, 60, 72, 90]))) (.leaf (5, [8, 24, 40, 120]))) (.node (.leaf (24, [60, 72, 90])) (.leaf (9, [16, 36, 80, 120]))))) (.node (.node (.node (.node (.leaf (48, [80, 120])) (.leaf (15, [45, 48, 80, 90]))) (.leaf (4, [9, 10, 45, 60]))) (.node (.node (.leaf (16, [30, 45, 144])) (.leaf (5, [12, 18, 40, 45, 72]))) (.leaf (8, [18, 24, 48, 144])))) (.node (.node (.node (.leaf (8, [15, 20, 120])) (.leaf (24, [60, 72, 144, 240]))) (.leaf (6, [8, 40, 90, 180]))) (.node (.leaf (2, [3, 9, 30, 45])) (.leaf (10, [16, 48, 72, 360]))))))) (.node (.node (.node (.node (.node (.node (.leaf (9, [10, 90])) (.leaf (10, [30, 36, 40, 72]))) (.leaf (3, [5, 9, 60, 180]))) (.node (.node (.leaf (10, [16, 30, 240])) (.leaf (2, [3, 9, 30, 72, 120]))) (.leaf (6, [15, 16, 40, 80])))) (.node (.node (.node (.leaf (4, [5, 30, 60])) (.leaf (16, [40, 48, 72, 360]))) (.leaf (5, [8, 18, 72, 180]))) (.node (.leaf (24, [36, 120, 180])) (.leaf (9, [15, 48, 60, 144]))))) (.node (.node (.node (.node (.leaf (40, [45, 360])) (.leaf (15, [36, 45, 80, 240]))) (.leaf (4, [6, 18, 60, 90]))) (.node (.node (.leaf (15, [36, 45, 60])) (.leaf (5, [15, 16, 30, 48, 60]))) (.leaf (8, [15, 36, 60, 72])))) (.node (.node (.node (.leaf (8, [10, 45, 360])) (.leaf (20, [48, 72, 90, 240]))) (.leaf (5, [12, 20, 24, 40]))) (.node (.leaf (48, [120, 144, 180])) (.leaf (10, [15, 72, 80, 144])))))) (.node (.node (.node (.node (.node (.leaf (18, [24, 72])) (.leaf (12, [20, 48, 120, 240]))) (.leaf (4, [5, 30, 80, 240]))) (.node (.node (.leaf (12, [18, 60, 90])) (.leaf (2, [3, 15, 16, 36, 144, 360]))) (.leaf (8, [12, 40, 90, 180])))) (.node (.node (.node (.leaf (5, [9, 12, 180])) (.leaf (18, [45, 48, 120, 240]))) (.leaf (5, [9, 16, 48, 180]))) (.node (.leaf (36, [48, 240, 360])) (.leaf (9, [20, 24, 72, 180]))))) (.node (.node (.node (.node (.leaf (90, [120, 360])) (.leaf (16, [30, 48, 180, 360]))) (.leaf (4, [10, 12, 16, 240]))) (.node (.node (.leaf (18, [30, 60, 180])) (.leaf (5, [9, 20, 48, 72, 240]))) (.leaf (8, [20, 30, 36, 72])))) (.node (.node (.node (.leaf (9, [12, 45, 180])) (.leaf (40, [120, 144, 180, 240]))) (.leaf (6, [9, 30, 60, 180]))) (.node (.leaf (3, [4, 15, 72, 360])) (.leaf (10, [18, 36, 72, 360])))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (6, [10, 15])) (.leaf (10, [24, 36, 40, 180]))) (.leaf (3, [4, 20, 45, 90]))) (.node (.node (.leaf (10, [15, 36, 180])) (.leaf (2, [3, 15, 16, 40, 80]))) (.leaf (6, [10, 24, 60, 120])))) (.node (.node (.node (.leaf (3, [5, 9, 45])) (.leaf (16, [36, 60, 80, 180]))) (.leaf (5, [8, 15, 180, 360]))) (.node (.leaf (20, [45, 60, 90])) (.leaf (9, [15, 40, 60, 360]))))) (.node (.node (.node (.node (.leaf (36, [40, 360])) (.leaf (15, [24, 72, 144, 240]))) (.leaf (4, [6, 16, 80, 120]))) (.node (.node (.leaf (15, [24, 48, 240])) (.leaf (2, [3, 15, 16, 48, 60]))) (.leaf (8, [15, 30, 60, 120])))) (.node (.node (.node (.leaf (6, [10, 20, 60])) (.leaf (20, [45, 80, 90, 240]))) (.leaf (5, [12, 15, 36, 45]))) (.node (.leaf (48, [72, 240, 360])) (.leaf (10, [15, 45, 120, 360])))))) (.node (.node (.node (.node (.node (.leaf (16, [18, 144])) (.leaf (12, [18, 80, 120, 144]))) (.leaf (3, [8, 10, 15, 24]))) (.node (.node (.leaf (12, [16, 80, 120])) (.leaf (2, [5, 8, 9, 18, 120]))) (.leaf (8, [12, 36, 90, 360])))) (.node (.node (.node (.leaf (5, [8, 15, 120])) (.leaf (18, [40, 48, 144, 360]))) (.leaf (5, [8, 36, 40, 45]))) (.node (.leaf (30, [48, 120, 240])) (.leaf (9, [16, 45, 48, 180]))))) (.node (.node (.node (.node (.leaf (72, [90, 360])) (.leaf (16, [24, 90, 144, 360]))) (.leaf (4, [9, 15, 18, 60]))) (.node (.node (.leaf (16, [36, 48, 72])) (.leaf (6, [18, 20, 40, 45, 72]))) (.leaf (8, [18, 36, 40, 60])))) (.node (.node (.node (.leaf (8, [20, 24, 30])) (.leaf (30, [72, 80, 240, 360]))) (.leaf (6, [8, 45, 90, 120]))) (.node (.leaf (2, [3, 10, 24, 40])) (.leaf (10, [16, 60, 80, 120]))))))) (.node (.node (.node (.node (.node (.node (.leaf (12, [15, 60])) (.leaf (12, [16, 80, 180, 360]))) (.leaf (3, [5, 10, 45, 90]))) (.node (.node (.leaf (10, [18, 30, 90])) (.leaf (2, [5, 8, 9, 36, 40, 90]))) (.leaf (6, [16, 18, 36, 48])))) (.node (.node (.node (.leaf (4, [6, 18, 36])) (.leaf (16, [45, 48, 72, 180]))) (.leaf (5, [8, 20, 48, 240]))) (.node (.leaf (24, [45, 60, 360])) (.leaf (9, [16, 30, 90, 240]))))) (.node (.node (.node (.node (.leaf (45, [60, 180])) (.leaf (15, [40, 45, 72, 180]))) (.leaf (4, [6, 20, 48, 80]))) (.node (.node (.leaf (16, [24, 60, 240])) (.leaf (2, [5, 8, 16, 18, 45, 48, 72]))) (.leaf (8, [18, 20, 80, 144])))) (.node (.node (.node (.leaf (8, [12, 30, 120])) (.leaf (24, [40, 144, 180, 240]))) (.leaf (6, [8, 36, 90, 360]))) (.node (.leaf (2, [3, 8, 36, 72])) (.leaf (10, [16, 40, 144, 180])))))) (.node (.node (.node (.node (.node (.leaf (20, [36, 45])) (.leaf (12, [30, 36, 72, 120]))) (.leaf (4, [5, 45, 48, 144]))) (.node (.node (.leaf (12, [20, 48, 80])) (.leaf (5, [8, 30, 36, 90, 360]))) (.leaf (8, [12, 45, 90, 120])))) (.node (.node (.node (.leaf (6, [8, 30, 120])) (.leaf (18, [48, 60, 90, 144]))) (.leaf (5, [9, 18, 45, 90]))) (.node (.leaf (36, [80, 120, 144])) (.leaf (9, [20, 30, 48, 144]))))) (.node (.node (.node (.node (.leaf (2, [3, 8, 24])) (.leaf (16, [30, 72, 90, 240]))) (.leaf (4, [10, 15, 18, 36]))) (.node (.node (.leaf (18, [45, 48, 80])) (.leaf (9, [24, 45, 48, 72, 80]))) (.leaf (9, [12, 60, 144, 240])))) (.node (.node (.node (.leaf (9, [15, 30, 90])) (.leaf (2, [5, 8, 9, 30, 36, 360]))) (.leaf (6, [9, 45, 48, 80]))) (.node (.leaf (3, [4, 16, 72, 144])) (.leaf (10, [18, 40, 72, 180])))))))))))

theorem rels720_valid : rels720.valid 720 = true := by
  decide

def profile720 (d : Nat) : Nat :=
  match d with
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 5
  | 8 => 6
  | 9 => 7
  | 10 => 8
  | 12 => 8
  | 15 => 8
  | 16 => 9
  | 18 => 10
  | 20 => 10
  | 24 => 10
  | 30 => 10
  | 36 => 11
  | 40 => 11
  | 45 => 11
  | 48 => 11
  | 60 => 11
  | 72 => 12
  | 80 => 12
  | 90 => 12
  | 120 => 12
  | 144 => 12
  | 180 => 12
  | 240 => 12
  | 360 => 12
  | 720 => 13
  | _ => 13

def profileList720 : List (Nat × Nat) := divs720.map (fun d => (d, profile720 d))

theorem divs720_complete (d : Nat) : d ∈ divs720 ↔ 0 < d ∧ d ∣ 720 :=
  checkDivsComplete_sound 720 divs720 (by decide) d

def cert_M720_d1 : IndexedCert :=
  .triv

theorem cert_M720_d1_ok : checkIndexedCert rels720 [1] [] (some 1) cert_M720_d1 = true := by
  decide

theorem count_cert_M720_d1 (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1] ≤ 1 := by
  have hU : ([1] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d1 [1] [] (some 1) hU hA cert_M720_d1_ok

theorem bound_M720_d1 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 1) :
    S.length ≤ 1 := by
  have hpref : prefixDivs divs720 1 = [1] := by decide
  rw [hpref] at hsub
  have h1 := length_le_countP_of_subset S [1] hnd hsub
  have h2 := count_cert_M720_d1 S huff (by simp)
  exact Nat.le_trans h1 h2

theorem bound_M720_d2 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 2) :
    S.length ≤ 2 := by
  have hstep : ∀ y ∈ prefixDivs divs720 2, y ∈ prefixDivs divs720 1 ∨ y = 2 := by decide
  exact bound_add_one S (prefixDivs divs720 1) 2 1 huff hnd (fun y hy => hstep y (hsub y hy)) (bound_M720_d1)

theorem bound_M720_d3 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 3) :
    S.length ≤ 3 := by
  have hstep : ∀ y ∈ prefixDivs divs720 3, y ∈ prefixDivs divs720 2 ∨ y = 3 := by decide
  exact bound_add_one S (prefixDivs divs720 2) 3 2 huff hnd (fun y hy => hstep y (hsub y hy)) (bound_M720_d2)

theorem bound_M720_d4 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 4) :
    S.length ≤ 4 := by
  have hstep : ∀ y ∈ prefixDivs divs720 4, y ∈ prefixDivs divs720 3 ∨ y = 4 := by decide
  exact bound_add_one S (prefixDivs divs720 3) 4 3 huff hnd (fun y hy => hstep y (hsub y hy)) (bound_M720_d3)

def cert_M720_d6 : IndexedCert :=
  (.pack [0])

theorem cert_M720_d6_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6] [] (some 5) cert_M720_d6 = true := by
  decide

theorem count_cert_M720_d6 (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6] ≤ 5 := by
  have hU : ([1, 2, 3, 4, 5, 6] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d6 [1, 2, 3, 4, 5, 6] [] (some 5) hU hA cert_M720_d6_ok

theorem bound_M720_d6 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 6) :
    S.length ≤ 5 := by
  have hpref : prefixDivs divs720 6 = [1, 2, 3, 4, 5, 6] := by decide
  rw [hpref] at hsub
  have h1 := length_le_countP_of_subset S [1, 2, 3, 4, 5, 6] hnd hsub
  have h2 := count_cert_M720_d6 S huff (by simp)
  exact Nat.le_trans h1 h2

theorem bound_M720_d8 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 8) :
    S.length ≤ 6 := by
  have hstep : ∀ y ∈ prefixDivs divs720 8, y ∈ prefixDivs divs720 6 ∨ y = 8 := by decide
  exact bound_add_one S (prefixDivs divs720 6) 8 5 huff hnd (fun y hy => hstep y (hsub y hy)) (bound_M720_d6)

theorem bound_M720_d9 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 9) :
    S.length ≤ 7 := by
  have hstep : ∀ y ∈ prefixDivs divs720 9, y ∈ prefixDivs divs720 8 ∨ y = 9 := by decide
  exact bound_add_one S (prefixDivs divs720 8) 9 6 huff hnd (fun y hy => hstep y (hsub y hy)) (bound_M720_d8)

def cert_M720_d15 : IndexedCert :=
  (.branch 6 (.pack [0, 3, 7]) (.dual 2 [(1, 1), (1, 65), (1, 82)]))

theorem cert_M720_d15_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15] [] (some 8) cert_M720_d15 = true := by
  decide

theorem count_cert_M720_d15 (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15] ≤ 8 := by
  have hU : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d15 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15] [] (some 8) hU hA cert_M720_d15_ok

theorem bound_M720_d15 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 15) :
    S.length ≤ 8 := by
  have hpref : prefixDivs divs720 15 = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15] := by decide
  rw [hpref] at hsub
  have h1 := length_le_countP_of_subset S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15] hnd hsub
  have h2 := count_cert_M720_d15 S huff (by simp)
  exact Nat.le_trans h1 h2

theorem bound_M720_d16 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 16) :
    S.length ≤ 9 := by
  have hstep : ∀ y ∈ prefixDivs divs720 16, y ∈ prefixDivs divs720 15 ∨ y = 16 := by decide
  exact bound_add_one S (prefixDivs divs720 15) 16 8 huff hnd (fun y hy => hstep y (hsub y hy)) (bound_M720_d15)

def cert_M720_d30 : IndexedCert :=
  (.branch 6 (.pack [5, 7, 0, 3, 6, 4]) (.branch 12 (.branch 3 (.branch 4 (.contra 1) (.dual 1 [(1, 10), (1, 14), (1, 64), (1, 73)])) (.dual 2 [(2, 10), (1, 14), (1, 18), (2, 81), (1, 94)])) (.dual 8 [(7, 2), (6, 14), (4, 63), (2, 64), (1, 93), (2, 278), (1, 314), (2, 678)])))

theorem cert_M720_d30_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30] [] (some 10) cert_M720_d30 = true := by
  decide

theorem count_cert_M720_d30 (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30] ≤ 10 := by
  have hU : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d30 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30] [] (some 10) hU hA cert_M720_d30_ok

theorem bound_M720_d30 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 30) :
    S.length ≤ 10 := by
  have hpref : prefixDivs divs720 30 = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30] := by decide
  rw [hpref] at hsub
  have h1 := length_le_countP_of_subset S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30] hnd hsub
  have h2 := count_cert_M720_d30 S huff (by simp)
  exact Nat.le_trans h1 h2

def cert_M720_d60 : IndexedCert :=
  (.branch 60 (.branch 15 (.branch 12 (.contra 15) (.branch 20 (.contra 21) (.branch 36 (.branch 9 (.contra 128) (.branch 45 (.contra 171) (.branch 6 (.pack [77, 7, 398, 0, 4, 5, 396]) (.dual 2 [(1, 14), (2, 66), (2, 116), (1, 144), (2, 184), (1, 684)])))) (.branch 24 (.branch 40 (.contra 22) (.branch 8 (.contra 116) (.dual 2 [(1, 0), (1, 14), (2, 25), (1, 28), (1, 65), (1, 77), (1, 92), (1, 311)]))) (.branch 6 (.pack [7, 77, 97, 6, 0, 396, 4]) (.branch 30 (.pack [14, 28, 117, 75, 679]) (.dual 2 [(1, 9), (2, 66), (2, 92), (1, 141), (1, 184)]))))))) (.branch 30 (.branch 20 (.contra 30) (.branch 36 (.branch 18 (.branch 12 (.contra 17) (.branch 45 (.contra 28) (.branch 10 (.contra 144) (.dual 2 [(1, 4), (2, 25), (2, 64), (1, 75), (1, 79), (2, 439)])))) (.branch 45 (.branch 12 (.contra 160) (.branch 10 (.contra 524) (.dual 2 [(1, 4), (1, 75), (1, 100), (2, 184), (1, 243), (1, 265), (2, 444)]))) (.branch 12 (.pack [12, 13, 3, 16, 274, 10]) (.dual 4 [(3, 0), (1, 5), (2, 9), (2, 34), (1, 63), (4, 75), (4, 130)])))) (.branch 40 (.branch 24 (.contra 34) (.dual 2 [(1, 0), (1, 6), (1, 9), (1, 13), (1, 28), (2, 75), (1, 113), (2, 184), (1, 243)])) (.branch 5 (.pack [4, 75, 90, 13, 28, 682]) (.branch 12 (.pack [13, 10, 28, 16, 3]) (.dual 2 [(1, 0), (1, 5), (1, 28), (1, 63), (1, 141), (1, 307), (1, 313)])))))) (.branch 12 (.branch 10 (.contra 13) (.branch 36 (.branch 9 (.contra 12) (.branch 18 (.contra 17) (.dual 2 [(2, 3), (1, 10), (2, 16), (1, 31), (1, 34), (1, 73), (1, 113), (1, 275)]))) (.branch 8 (.branch 24 (.contra 10) (.branch 40 (.contra 113) (.dual 2 [(2, 1), (1, 6), (2, 16), (1, 250), (1, 664)]))) (.dual 2 [(2, 1), (1, 6), (2, 16), (2, 34), (1, 250), (1, 664)])))) (.branch 40 (.branch 24 (.contra 34) (.branch 8 (.pack [9, 97, 240, 89, 184, 439]) (.dual 6 [(5, 0), (3, 2), (1, 6), (1, 31), (1, 64), (1, 76), (4, 144), (6, 184), (2, 307), (2, 355)]))) (.branch 6 (.dual 2 [(2, 0), (2, 5), (2, 6), (1, 31), (2, 78), (1, 103), (1, 394)]) (.branch 36 (.dual 2 [(1, 2), (1, 31), (2, 63), (1, 76), (2, 130), (2, 144)]) (.dual 3 [(2, 2), (1, 25), (2, 63), (1, 64), (2, 141), (1, 307), (1, 355)]))))))) (.branch 30 (.branch 5 (.branch 6 (.contra 4) (.branch 20 (.branch 4 (.contra 2) (.branch 12 (.contra 18) (.dual 3 [(2, 14), (1, 22), (1, 25), (3, 28), (1, 72), (2, 89), (1, 90), (3, 131), (2, 276)]))) (.branch 45 (.branch 18 (.contra 28) (.branch 3 (.branch 9 (.contra 71) (.branch 10 (.contra 72) (.dual 2 [(1, 1), (2, 25), (1, 76), (2, 117), (1, 160)]))) (.dual 2 [(1, 9), (2, 16), (2, 76), (1, 90), (2, 92), (1, 145)]))) (.branch 10 (.branch 15 (.contra 14) (.branch 3 (.contra 72) (.dual 2 [(1, 9), (1, 12), (1, 16), (1, 90), (1, 93), (1, 145), (1, 685)]))) (.branch 18 (.branch 9 (.contra 93) (.dual 2 [(2, 17), (1, 22), (2, 67), (1, 90), (1, 117)])) (.dual 2 [(2, 12), (1, 22), (2, 67), (1, 90), (1, 117)])))))) (.branch 12 (.branch 20 (.contra 18) (.dual 2 [(1, 0), (1, 1), (1, 3), (1, 10), (2, 12), (1, 14), (2, 16), (2, 28), (1, 117), (1, 145)])) (.branch 6 (.branch 18 (.pack [28, 6, 0, 80, 5, 7, 399]) (.dual 2 [(2, 0), (2, 5), (2, 7), (1, 78), (1, 80), (2, 100), (1, 400)])) (.branch 24 (.dual 2 [(1, 14), (1, 22), (2, 25), (2, 28), (2, 63), (2, 131), (1, 145)]) (.dual 2 [(1, 9), (1, 14), (2, 28), (2, 69), (1, 117), (2, 130)]))))) (.branch 12 (.branch 4 (.branch 3 (.contra 1) (.branch 6 (.contra 3) (.dual 2 [(1, 2), (1, 9), (1, 10), (2, 16), (1, 22), (1, 31), (1, 76), (2, 81), (1, 82)]))) (.branch 36 (.branch 9 (.contra 12) (.branch 18 (.contra 17) (.dual 8 [(5, 0), (4, 9), (4, 10), (8, 16), (1, 22), (4, 31), (1, 65), (4, 94), (3, 104), (2, 275), (2, 359)]))) (.branch 24 (.branch 8 (.contra 10) (.branch 5 (.branch 20 (.pack [363, 94, 73, 16, 250]) (.dual 2 [(1, 0), (2, 22), (2, 25), (1, 71), (1, 249)])) (.dual 2 [(1, 0), (1, 6), (2, 22), (2, 25), (1, 64)]))) (.dual 2 [(1, 0), (1, 6), (2, 9), (2, 16), (1, 64), (2, 94)])))) (.branch 3 (.branch 18 (.branch 9 (.branch 6 (.contra 6) (.branch 2 (.contra 64) (.dual 2 [(1, 9), (1, 22), (1, 31), (2, 67), (1, 71), (1, 277), (1, 278), (1, 280)]))) (.branch 36 (.branch 4 (.contra 68) (.dual 8 [(3, 0), (5, 7), (2, 9), (2, 22), (4, 25), (4, 31), (1, 65), (2, 118), (4, 277), (4, 343), (4, 681)])) (.branch 24 (.dual 2 [(2, 0), (2, 2), (1, 9), (1, 22), (2, 25), (1, 279)]) (.dual 2 [(2, 0), (1, 2), (2, 9), (1, 67), (1, 276)])))) (.branch 5 (.branch 45 (.branch 9 (.contra 71) (.dual 2 [(2, 0), (1, 9), (1, 22), (2, 31), (2, 67), (1, 279)])) (.dual 2 [(2, 0), (2, 2), (1, 9), (1, 22), (2, 130), (1, 279)])) (.dual 2 [(2, 0), (1, 9), (1, 22), (2, 31), (2, 67), (1, 279)]))) (.branch 6 (.branch 24 (.branch 8 (.contra 5) (.dual 2 [(1, 2), (1, 6), (1, 7), (1, 22), (2, 25), (1, 31), (1, 79), (1, 104), (1, 249)])) (.dual 2 [(2, 6), (2, 7), (1, 31), (2, 78), (1, 89), (1, 343)])) (.branch 5 (.dual 12 [(9, 2), (10, 9), (2, 22), (8, 25), (1, 31), (3, 76), (8, 92), (2, 118), (4, 130), (2, 365)]) (.dual 7 [(5, 9), (2, 22), (3, 25), (5, 31), (1, 118), (2, 312), (4, 313), (1, 319), (1, 678)])))))))

theorem cert_M720_d60_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60] [] (some 11) cert_M720_d60 = true := by
  decide

theorem count_cert_M720_d60 (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60] ≤ 11 := by
  have hU : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d60 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60] [] (some 11) hU hA cert_M720_d60_ok

theorem bound_M720_d60 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 60) :
    S.length ≤ 11 := by
  have hpref : prefixDivs divs720 60 = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60] := by decide
  rw [hpref] at hsub
  have h1 := length_le_countP_of_subset S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60] hnd hsub
  have h2 := count_cert_M720_d60 S huff (by simp)
  exact Nat.le_trans h1 h2

def cert_M720_d360_in_in : IndexedCert :=
  (.branch 120 (.contra 61) (.branch 60 (.branch 45 (.contra 47) (.branch 72 (.contra 52) (.branch 90 (.contra 54) (.branch 40 (.contra 224) (.branch 20 (.branch 15 (.contra 21) (.branch 18 (.contra 26) (.branch 30 (.contra 30) (.branch 24 (.contra 192) (.branch 36 (.contra 196) (.branch 240 (.pack [62, 53, 564, 49, 402, 98, 2]) (.dual 2 [(1, 0), (1, 2), (1, 13), (1, 98), (2, 174), (2, 200), (1, 266), (1, 308), (1, 402)]))))))) (.branch 240 (.branch 48 (.contra 49) (.branch 80 (.contra 53) (.branch 144 (.contra 62) (.branch 15 (.branch 12 (.contra 15) (.branch 16 (.contra 19) (.branch 24 (.contra 549) (.dual 1 [(1, 35), (1, 65), (1, 77), (1, 114), (1, 344)])))) (.branch 30 (.branch 36 (.contra 35) (.branch 18 (.contra 187) (.pack [201, 379, 402, 75, 149]))) (.branch 16 (.pack [149, 175, 172, 101, 254, 465]) (.dual 4 [(3, 0), (1, 6), (2, 12), (2, 17), (1, 64), (4, 281), (4, 402)]))))))) (.branch 30 (.branch 36 (.contra 35) (.branch 18 (.contra 187) (.branch 24 (.contra 201) (.dual 6 [(3, 0), (5, 15), (1, 66), (4, 75), (6, 181), (6, 216), (2, 267), (1, 305), (3, 379), (5, 402), (1, 406)])))) (.branch 15 (.branch 12 (.contra 15) (.branch 24 (.contra 549) (.branch 36 (.branch 9 (.contra 128) (.branch 10 (.contra 135) (.dual 1 [(1, 41), (1, 66), (1, 83), (1, 114), (1, 583)]))) (.dual 2 [(1, 0), (2, 23), (1, 66), (1, 77), (2, 232), (2, 344), (2, 402)])))) (.branch 48 (.branch 80 (.contra 232) (.branch 16 (.branch 12 (.contra 16) (.branch 24 (.contra 25) (.branch 10 (.contra 141) (.dual 2 [(1, 0), (1, 23), (1, 67), (1, 78), (2, 130), (1, 329), (1, 330)])))) (.branch 18 (.branch 36 (.pack [144, 41, 17, 79, 118, 349]) (.dual 2 [(1, 0), (1, 6), (1, 64), (2, 142), (2, 154), (2, 330)])) (.dual 2 [(2, 0), (1, 12), (1, 41), (1, 124), (2, 281), (2, 402)])))) (.branch 5 (.branch 36 (.branch 6 (.contra 83) (.branch 4 (.contra 285) (.dual 4 [(3, 13), (1, 17), (2, 23), (2, 58), (1, 144), (4, 266), (2, 583), (4, 677)]))) (.dual 6 [(4, 0), (2, 6), (4, 13), (3, 23), (3, 58), (3, 88), (2, 91), (2, 267), (6, 281), (1, 330), (2, 402)])) (.branch 12 (.branch 10 (.contra 13) (.dual 8 [(3, 0), (3, 1), (5, 3), (8, 10), (6, 12), (2, 17), (4, 23), (4, 58), (2, 64), (4, 527)])) (.branch 18 (.dual 8 [(8, 6), (4, 23), (4, 58), (1, 63), (7, 68), (1, 118), (2, 142), (6, 402), (4, 566)]) (.dual 2 [(2, 0), (1, 58), (1, 129), (2, 402), (1, 583)]))))))))))))) (.branch 30 (.branch 36 (.contra 35) (.branch 24 (.contra 201) (.branch 40 (.contra 212) (.branch 20 (.branch 12 (.contra 18) (.branch 18 (.contra 26) (.branch 72 (.contra 193) (.branch 90 (.contra 195) (.branch 240 (.pack [62, 564, 194, 630, 69, 366, 14, 353]) (.dual 3 [(1, 0), (2, 2), (3, 14), (3, 38), (1, 69), (3, 174), (1, 241), (1, 334), (2, 366), (2, 478)])))))) (.branch 80 (.branch 48 (.contra 38) (.branch 144 (.contra 58) (.branch 240 (.contra 237) (.branch 90 (.branch 45 (.contra 37) (.branch 72 (.contra 55) (.branch 16 (.contra 577) (.dual 1 [(1, 0), (1, 20), (1, 105), (1, 134), (1, 284)])))) (.branch 45 (.branch 18 (.contra 28) (.branch 72 (.contra 228) (.dual 4 [(3, 1), (4, 4), (1, 14), (1, 243), (1, 305), (1, 406), (3, 421), (2, 462), (2, 496)]))) (.dual 3 [(1, 0), (1, 1), (2, 4), (3, 14), (1, 266), (2, 406), (3, 462), (3, 596)])))))) (.branch 45 (.branch 18 (.contra 28) (.branch 90 (.contra 37) (.branch 72 (.contra 228) (.branch 240 (.branch 144 (.contra 62) (.branch 16 (.contra 570) (.pack [630, 4, 14, 406, 243]))) (.dual 2 [(1, 1), (2, 4), (1, 14), (1, 179), (1, 216), (1, 243), (1, 305), (1, 406), (1, 421), (1, 571)]))))) (.branch 48 (.branch 144 (.contra 216) (.branch 16 (.contra 571) (.branch 240 (.contra 630) (.dual 6 [(4, 0), (2, 4), (4, 14), (1, 55), (2, 64), (2, 127), (1, 282), (3, 284), (2, 305), (6, 406), (4, 596)])))) (.branch 10 (.branch 15 (.contra 14) (.dual 4 [(2, 23), (1, 55), (2, 62), (4, 72), (3, 132), (1, 134), (2, 139), (2, 143), (4, 305), (4, 366)])) (.branch 90 (.branch 72 (.contra 55) (.dual 2 [(2, 0), (2, 20), (1, 60), (1, 105), (2, 284), (1, 406), (1, 463), (1, 528)])) (.branch 8 (.pack [366, 406, 266, 62, 8, 114]) (.dual 8 [(5, 0), (3, 1), (3, 6), (4, 19), (4, 23), (2, 62), (3, 91), (2, 146), (5, 282), (2, 451), (1, 596)]))))))))))) (.branch 72 (.branch 90 (.contra 55) (.branch 45 (.contra 228) (.branch 36 (.branch 24 (.contra 33) (.branch 40 (.contra 39) (.branch 20 (.contra 609) (.branch 48 (.branch 144 (.contra 41) (.branch 16 (.contra 183) (.branch 240 (.contra 219) (.branch 80 (.contra 232) (.dual 2 [(1, 8), (1, 12), (2, 68), (2, 83), (1, 112), (2, 135)]))))) (.branch 12 (.pack [112, 12, 17, 132, 146, 3, 237, 150]) (.branch 15 (.branch 10 (.contra 135) (.branch 9 (.contra 452) (.pack [19, 83, 114, 251, 58]))) (.branch 144 (.branch 80 (.contra 58) (.pack [62, 83, 8, 507, 255])) (.dual 3 [(1, 0), (2, 8), (1, 68), (2, 83), (2, 237), (1, 239), (1, 348), (1, 494), (2, 507)])))))))) (.branch 24 (.branch 18 (.contra 27) (.branch 20 (.contra 192) (.branch 40 (.contra 204) (.branch 16 (.pack [176, 25, 566, 565, 5, 281, 126, 132]) (.dual 2 [(1, 0), (1, 5), (2, 50), (1, 63), (2, 126), (2, 132), (2, 237), (2, 281)]))))) (.branch 12 (.branch 10 (.contra 132) (.branch 15 (.contra 146) (.branch 48 (.pack [231, 16, 50, 232, 1, 409, 26, 91]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 26), (2, 91), (2, 150), (2, 237), (2, 409)])))) (.branch 48 (.branch 144 (.contra 50) (.branch 240 (.contra 231) (.branch 80 (.contra 232) (.branch 15 (.branch 20 (.contra 163) (.dual 2 [(1, 0), (2, 114), (1, 251), (1, 290), (2, 347), (2, 486)])) (.dual 12 [(11, 0), (10, 2), (1, 6), (10, 8), (2, 26), (1, 64), (2, 331), (6, 499), (6, 511), (6, 587)]))))) (.branch 15 (.branch 20 (.contra 163) (.branch 40 (.branch 9 (.contra 456) (.branch 10 (.contra 486) (.pack [251, 19, 320, 114, 58]))) (.branch 144 (.pack [58, 62, 290, 8, 23, 65]) (.dual 2 [(1, 8), (2, 65), (1, 172), (1, 237), (2, 290), (1, 327), (1, 348)])))) (.branch 144 (.branch 80 (.contra 58) (.branch 240 (.contra 62) (.dual 2 [(2, 0), (2, 2), (2, 8), (1, 23), (1, 495), (1, 511)]))) (.branch 20 (.branch 18 (.contra 26) (.dual 2 [(2, 2), (1, 9), (1, 24), (1, 237), (2, 241), (1, 369), (1, 386), (1, 564)])) (.branch 8 (.branch 9 (.contra 8) (.dual 1 [(1, 0), (1, 9), (1, 237), (1, 331)])) (.dual 2 [(2, 0), (1, 172), (1, 237), (1, 306), (1, 348), (1, 511)]))))))))))) (.branch 80 (.branch 144 (.contra 58) (.branch 48 (.contra 232) (.branch 240 (.contra 237) (.branch 24 (.branch 20 (.contra 192) (.branch 16 (.contra 566) (.branch 90 (.pack [625, 202, 206, 185, 281, 377, 134, 420]) (.dual 2 [(2, 0), (2, 10), (1, 39), (1, 40), (1, 43), (2, 126), (2, 142), (2, 281)])))) (.branch 12 (.branch 16 (.contra 527) (.branch 36 (.pack [39, 12, 40, 17, 156, 3, 135, 407]) (.branch 90 (.branch 10 (.contra 134) (.branch 15 (.contra 148) (.dual 2 [(1, 0), (1, 1), (1, 3), (1, 26), (2, 91), (1, 153), (1, 158), (2, 411)]))) (.dual 4 [(1, 0), (3, 1), (1, 3), (2, 7), (4, 91), (2, 107), (2, 114), (2, 153), (4, 536)])))) (.branch 36 (.branch 40 (.contra 39) (.branch 45 (.contra 40) (.branch 20 (.branch 16 (.contra 24) (.branch 18 (.contra 26) (.pack [2, 98, 135, 666]))) (.branch 15 (.branch 10 (.contra 135) (.dual 2 [(1, 0), (1, 68), (1, 79), (2, 327), (2, 454)])) (.dual 2 [(1, 0), (2, 11), (1, 68), (1, 79), (2, 88)]))))) (.branch 15 (.branch 90 (.branch 18 (.contra 20) (.branch 20 (.contra 165) (.dual 2 [(1, 0), (2, 11), (2, 43), (2, 88), (1, 253), (1, 292)]))) (.branch 8 (.branch 18 (.contra 114) (.branch 5 (.contra 327) (.branch 20 (.contra 417) (.dual 2 [(2, 0), (1, 9), (1, 43), (1, 107)])))) (.branch 40 (.pack [486, 43, 24, 320, 257]) (.dual 2 [(1, 2), (1, 6), (2, 24), (2, 65), (1, 92), (1, 297)])))) (.branch 45 (.branch 40 (.contra 43) (.dual 220 [(120, 0), (110, 2), (110, 26), (44, 71), (44, 85), (22, 88), (176, 105), (22, 107), (55, 258), (55, 297), (198, 496)])) (.dual 4 [(3, 0), (2, 2), (2, 11), (2, 26), (2, 88), (2, 105), (2, 140), (1, 257), (1, 296)]))))))))) (.branch 90 (.branch 24 (.branch 18 (.contra 185) (.branch 20 (.contra 192) (.branch 36 (.contra 202) (.branch 40 (.contra 206) (.branch 45 (.contra 625) (.dual 2 [(2, 0), (1, 10), (2, 11), (2, 25), (2, 60), (1, 148), (2, 281), (1, 420)])))))) (.branch 12 (.branch 10 (.contra 134) (.branch 15 (.contra 148) (.branch 36 (.pack [407, 39, 12, 40, 17, 156, 60, 3, 16]) (.branch 20 (.pack [536, 26, 158, 105, 1, 60, 16, 250]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 91), (2, 153), (2, 234), (2, 411), (2, 528)]))))) (.branch 36 (.branch 40 (.contra 39) (.branch 45 (.contra 40) (.branch 15 (.pack [454, 165, 135, 20, 367, 253, 60, 580]) (.branch 48 (.branch 144 (.contra 41) (.pack [219, 580, 105, 83, 509, 261])) (.branch 18 (.branch 20 (.contra 26) (.pack [509, 79, 349, 23, 666])) (.dual 2 [(1, 11), (1, 60), (2, 83), (1, 105), (1, 174), (1, 261), (1, 494), (1, 666)])))))) (.branch 15 (.branch 18 (.contra 20) (.branch 20 (.contra 165) (.dual 2 [(1, 0), (2, 11), (2, 19), (2, 43), (2, 233), (1, 253), (1, 292), (2, 327)]))) (.branch 48 (.branch 144 (.contra 233) (.branch 240 (.contra 234) (.branch 9 (.branch 10 (.contra 11) (.branch 8 (.contra 105) (.dual 1 [(1, 0), (1, 26), (1, 43), (1, 347)]))) (.dual 8 [(2, 0), (2, 2), (6, 26), (7, 43), (3, 78), (2, 102), (1, 107), (6, 266), (1, 371), (5, 501)])))) (.branch 6 (.branch 18 (.pack [6, 26, 102, 296, 0, 23, 85]) (.dual 2 [(2, 0), (1, 2), (1, 11), (1, 43), (2, 60), (1, 85), (1, 105), (1, 371), (1, 388)])) (.branch 240 (.branch 144 (.contra 60) (.dual 2 [(2, 2), (2, 43), (2, 105), (1, 172), (1, 244), (1, 245)])) (.dual 2 [(2, 11), (1, 23), (1, 26), (2, 43), (1, 174), (2, 266)])))))))) (.branch 36 (.branch 40 (.contra 39) (.branch 45 (.contra 40) (.branch 18 (.branch 12 (.contra 17) (.branch 20 (.contra 26) (.dual 2 [(2, 41), (1, 64), (1, 68), (1, 79), (1, 83), (2, 118), (2, 135), (2, 172), (1, 349)]))) (.branch 20 (.branch 12 (.contra 156) (.branch 24 (.contra 192) (.dual 2 [(1, 0), (2, 2), (1, 98), (2, 135), (2, 174), (2, 219), (1, 241)]))) (.branch 48 (.branch 144 (.contra 41) (.branch 240 (.contra 219) (.dual 6 [(2, 0), (4, 3), (1, 12), (1, 16), (2, 63), (5, 130), (6, 135), (2, 266), (2, 281), (2, 338)]))) (.branch 10 (.branch 15 (.contra 135) (.dual 2 [(2, 0), (2, 12), (1, 62), (2, 338), (1, 493), (1, 494)])) (.dual 8 [(5, 0), (3, 5), (8, 12), (4, 19), (4, 62), (1, 63), (4, 281), (2, 327), (2, 329), (2, 667)]))))))) (.branch 18 (.branch 20 (.contra 26) (.branch 40 (.branch 45 (.contra 43) (.branch 12 (.contra 152) (.dual 4 [(1, 9), (4, 64), (3, 114), (2, 142), (4, 172), (2, 281), (2, 296), (2, 320), (1, 486), (4, 599)]))) (.branch 144 (.branch 16 (.contra 23) (.branch 240 (.contra 62) (.branch 45 (.pack [604, 153, 297, 107, 166, 64]) (.dual 10 [(1, 3), (7, 6), (4, 65), (3, 81), (6, 114), (6, 142), (6, 154), (2, 259), (4, 266), (4, 281), (2, 324)])))) (.branch 9 (.branch 6 (.contra 6) (.dual 5 [(5, 64), (3, 81), (1, 91), (2, 92), (2, 107), (3, 114), (1, 123), (3, 142), (5, 172), (2, 281)])) (.branch 8 (.branch 15 (.contra 114) (.dual 2 [(2, 10), (1, 78), (1, 107), (1, 108), (1, 172), (2, 266), (1, 297)])) (.dual 2 [(1, 0), (1, 7), (1, 65), (2, 153), (2, 172), (2, 281)])))))) (.branch 20 (.branch 24 (.contra 192) (.branch 12 (.branch 40 (.contra 536) (.branch 5 (.pack [73, 2, 91, 94, 250, 334, 174]) (.dual 2 [(2, 0), (1, 82), (1, 107), (1, 123), (1, 308), (1, 417), (2, 540), (2, 564)]))) (.branch 5 (.branch 4 (.contra 2) (.branch 8 (.pack [266, 89, 327, 334, 98, 62]) (.dual 2 [(1, 0), (1, 98), (2, 198), (1, 241), (2, 486), (2, 564)]))) (.branch 240 (.branch 144 (.contra 62) (.branch 16 (.contra 564) (.dual 2 [(1, 0), (1, 44), (1, 98), (1, 107), (1, 241), (1, 417), (1, 486), (1, 612)]))) (.dual 2 [(1, 9), (1, 43), (1, 65), (1, 67), (2, 98), (1, 174), (1, 198), (1, 417)]))))) (.branch 24 (.branch 15 (.pack [166, 22, 126, 5, 281, 62, 25, 65]) (.branch 40 (.pack [43, 5, 281, 62, 122, 25, 247]) (.dual 2 [(2, 0), (1, 10), (2, 25), (1, 62), (1, 107), (1, 121), (1, 123), (2, 281)]))) (.branch 10 (.branch 15 (.pack [7, 486, 65, 107, 82, 62, 347]) (.branch 240 (.branch 144 (.contra 62) (.dual 2 [(1, 0), (2, 43), (2, 91), (1, 101), (2, 108), (1, 244)])) (.dual 8 [(5, 0), (3, 1), (1, 3), (2, 9), (2, 43), (2, 91), (6, 107), (2, 124), (2, 324), (4, 347), (4, 495)]))) (.branch 5 (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 43), (2, 62), (2, 327), (2, 347)]) (.branch 12 (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 16), (1, 43), (2, 62), (1, 122), (1, 123)]) (.dual 2 [(2, 0), (1, 43), (2, 62), (1, 468), (1, 471)]))))))))))))))

theorem cert_M720_d360_in_in_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] [360, 180] (some 10) cert_M720_d360_in_in = true := by
  decide

theorem count_cert_M720_d360_in_in (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([360, 180] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] ≤ 10 := by
  have hU : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d360_in_in [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] [360, 180] (some 10) hU hA cert_M720_d360_in_in_ok

def cert_M720_d360_in_out_in : IndexedCert :=
  (.branch 30 (.contra 35) (.branch 45 (.contra 40) (.branch 60 (.branch 90 (.contra 42) (.branch 20 (.contra 196) (.branch 15 (.branch 12 (.contra 15) (.branch 9 (.contra 128) (.branch 10 (.contra 135) (.branch 24 (.branch 40 (.contra 22) (.branch 72 (.contra 33) (.branch 8 (.contra 116) (.branch 120 (.contra 168) (.dual 2 [(2, 19), (1, 41), (1, 58), (1, 66), (1, 83), (1, 285), (1, 398), (1, 557), (1, 680)]))))) (.branch 48 (.branch 144 (.contra 41) (.pack [49, 557, 398, 56, 285, 425, 679])) (.dual 2 [(1, 0), (2, 19), (2, 56), (2, 58), (2, 285), (1, 398), (2, 425), (1, 680)])))))) (.branch 16 (.branch 80 (.contra 583) (.branch 240 (.pack [149, 49, 465, 494, 578, 175, 582, 221, 254, 83]) (.branch 48 (.pack [16, 141, 41, 184, 581, 130, 25, 183, 67, 83]) (.branch 24 (.branch 72 (.contra 33) (.branch 40 (.contra 34) (.branch 120 (.contra 203) (.dual 1 [(1, 0), (1, 10), (1, 129), (1, 144), (1, 285)])))) (.branch 72 (.branch 120 (.contra 56) (.dual 2 [(2, 0), (1, 8), (1, 12), (1, 112), (2, 190), (2, 285), (2, 502)])) (.dual 2 [(2, 0), (1, 9), (1, 12), (1, 13), (2, 23), (1, 45), (1, 106), (2, 285)])))))) (.branch 120 (.branch 40 (.contra 45) (.branch 72 (.contra 56) (.branch 24 (.contra 203) (.dual 2 [(2, 0), (1, 12), (2, 41), (2, 53), (1, 106), (2, 144), (2, 285), (1, 408)])))) (.branch 18 (.branch 12 (.contra 17) (.branch 10 (.contra 144) (.dual 2 [(2, 27), (2, 41), (2, 53), (1, 64), (1, 68), (1, 79), (1, 83), (1, 349), (2, 439)]))) (.branch 240 (.pack [53, 221, 49, 285, 12, 33, 0, 9]) (.branch 24 (.branch 72 (.contra 33) (.branch 40 (.contra 34) (.dual 2 [(1, 0), (1, 5), (2, 12), (2, 41), (1, 63), (2, 285)]))) (.dual 12 [(11, 0), (6, 8), (6, 9), (4, 12), (4, 13), (12, 41), (1, 267), (11, 285), (1, 306), (1, 393), (4, 546)]))))))))) (.branch 120 (.branch 72 (.contra 56) (.branch 24 (.contra 203) (.branch 80 (.branch 48 (.contra 51) (.branch 240 (.contra 57) (.branch 144 (.contra 58) (.branch 20 (.branch 16 (.contra 24) (.branch 18 (.contra 26) (.branch 12 (.contra 156) (.dual 1 [(1, 2), (1, 135), (1, 227), (1, 241), (1, 368)])))) (.branch 8 (.branch 9 (.contra 106) (.pack [408, 368, 88, 227, 135, 68])) (.dual 2 [(1, 12), (2, 68), (2, 83), (2, 135), (1, 151), (2, 227), (1, 467)])))))) (.branch 12 (.branch 9 (.contra 12) (.branch 18 (.contra 17) (.branch 20 (.contra 156) (.branch 8 (.contra 408) (.dual 2 [(2, 1), (1, 16), (1, 41), (1, 60), (2, 83), (2, 135), (1, 227), (1, 578)]))))) (.branch 15 (.branch 10 (.contra 135) (.branch 40 (.contra 553) (.branch 20 (.pack [165, 115, 26, 548, 261, 98, 581]) (.dual 2 [(2, 19), (1, 20), (2, 41), (1, 68), (2, 83), (2, 106), (1, 253)])))) (.branch 48 (.branch 144 (.contra 41) (.branch 16 (.contra 581) (.branch 6 (.pack [368, 83, 44, 0, 79, 98]) (.dual 2 [(1, 2), (1, 26), (1, 44), (1, 68), (2, 106), (1, 227), (1, 234), (1, 269)])))) (.branch 6 (.pack [368, 83, 0, 300, 6, 227, 101]) (.branch 40 (.branch 90 (.contra 227) (.dual 2 [(1, 2), (1, 26), (1, 68), (2, 106), (1, 269), (1, 495), (1, 578), (1, 635)])) (.dual 4 [(2, 2), (1, 23), (2, 60), (2, 68), (4, 106), (1, 173), (1, 174), (2, 269), (1, 494), (1, 509)]))))))))) (.branch 48 (.branch 144 (.contra 41) (.branch 90 (.branch 240 (.contra 234) (.branch 15 (.branch 18 (.contra 20) (.branch 10 (.contra 135) (.branch 12 (.contra 148) (.branch 20 (.contra 165) (.branch 9 (.contra 454) (.pack [557, 183, 253, 83, 22])))))) (.branch 20 (.branch 18 (.contra 26) (.branch 12 (.contra 156) (.branch 80 (.contra 620) (.dual 2 [(2, 0), (2, 2), (1, 11), (2, 46), (1, 130), (2, 440), (1, 501)])))) (.branch 10 (.branch 9 (.contra 11) (.branch 12 (.contra 134) (.branch 16 (.contra 501) (.branch 18 (.contra 509) (.dual 1 [(1, 0), (1, 110), (1, 206), (1, 656)]))))) (.branch 16 (.pack [16, 588, 183, 25, 130, 78, 681, 88]) (.branch 8 (.branch 24 (.pack [5, 10, 206, 33, 118, 338, 63]) (.dual 2 [(1, 0), (2, 8), (2, 17), (1, 371), (1, 654), (2, 656)])) (.dual 4 [(3, 0), (1, 6), (2, 12), (2, 17), (2, 33), (2, 46), (1, 64), (2, 206), (4, 656)]))))))) (.branch 16 (.branch 12 (.contra 16) (.branch 24 (.contra 25) (.branch 9 (.contra 130) (.branch 72 (.contra 183) (.dual 2 [(1, 0), (2, 26), (2, 44), (1, 67), (1, 78), (2, 88), (2, 135)]))))) (.branch 20 (.branch 18 (.contra 26) (.branch 12 (.contra 156) (.dual 4 [(1, 2), (2, 33), (4, 44), (3, 83), (1, 96), (4, 135), (1, 239), (3, 261), (2, 440), (4, 481)]))) (.branch 24 (.branch 72 (.contra 33) (.branch 10 (.branch 15 (.contra 135) (.branch 40 (.contra 519) (.branch 8 (.pack [108, 5, 10, 338, 118, 63]) (.dual 2 [(2, 12), (1, 79), (2, 269), (1, 390), (1, 508)])))) (.dual 2 [(1, 5), (2, 12), (2, 44), (2, 68), (1, 83), (1, 338), (2, 557)]))) (.branch 12 (.branch 9 (.contra 12) (.pack [17, 83, 1, 112, 44, 135])) (.branch 6 (.pack [83, 0, 79, 44, 96, 7]) (.dual 360 [(280, 8), (30, 9), (315, 44), (144, 68), (45, 135), (216, 269), (60, 331), (80, 349), (45, 508), (30, 511), (315, 557)])))))))) (.branch 12 (.branch 9 (.contra 12) (.branch 18 (.contra 17) (.branch 20 (.contra 156) (.branch 10 (.pack [134, 135, 83, 1, 58, 112, 494, 519]) (.dual 2 [(2, 1), (1, 10), (1, 33), (2, 58), (2, 83), (1, 112), (2, 148), (2, 578)]))))) (.branch 15 (.branch 10 (.contra 135) (.branch 20 (.branch 18 (.contra 26) (.branch 90 (.contra 165) (.dual 2 [(1, 0), (2, 2), (1, 98), (2, 164), (2, 170), (2, 174), (1, 241), (2, 440)]))) (.branch 24 (.branch 40 (.contra 22) (.branch 72 (.contra 33) (.dual 2 [(1, 0), (2, 19), (2, 58), (1, 68), (1, 79), (2, 338), (2, 454)]))) (.dual 4 [(1, 8), (4, 19), (1, 20), (4, 58), (3, 68), (4, 83), (2, 170), (1, 239), (2, 425), (3, 454)])))) (.branch 24 (.branch 72 (.contra 33) (.branch 18 (.branch 20 (.contra 26) (.branch 8 (.contra 118) (.dual 2 [(1, 0), (2, 58), (1, 68), (1, 79), (2, 349), (2, 519), (2, 568)]))) (.branch 40 (.branch 90 (.contra 206) (.branch 10 (.contra 519) (.dual 2 [(1, 63), (2, 83), (2, 129), (2, 205), (1, 261), (1, 440)]))) (.branch 20 (.branch 8 (.contra 440) (.dual 1 [(1, 0), (1, 2), (1, 11), (1, 174), (1, 611)])) (.dual 2 [(2, 0), (1, 11), (2, 58), (2, 338), (1, 494), (1, 568)]))))) (.branch 18 (.branch 20 (.contra 26) (.branch 10 (.branch 90 (.contra 509) (.dual 4 [(2, 9), (4, 58), (1, 64), (4, 79), (2, 239), (1, 269), (3, 349), (4, 494), (2, 511)])) (.dual 4 [(2, 23), (1, 46), (2, 58), (4, 79), (2, 222), (3, 239), (4, 349), (2, 578), (1, 654)]))) (.branch 20 (.branch 6 (.pack [300, 83, 98, 0, 611, 388, 174, 96]) (.dual 2 [(2, 2), (1, 9), (1, 11), (1, 46), (2, 174), (1, 239), (1, 241), (2, 611)])) (.branch 10 (.dual 2 [(1, 9), (2, 11), (2, 58), (1, 96), (2, 269), (1, 393), (2, 494)]) (.branch 144 (.branch 80 (.contra 58) (.dual 2 [(2, 60), (2, 83), (1, 239), (1, 466), (1, 674)])) (.dual 2 [(1, 8), (2, 83), (1, 222), (1, 239), (1, 470), (1, 578)])))))))))))))

theorem cert_M720_d360_in_out_in_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] [36, 180] (some 10) cert_M720_d360_in_out_in = true := by
  decide

theorem count_cert_M720_d360_in_out_in (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([36, 180] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] ≤ 10 := by
  have hU : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d360_in_out_in [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] [36, 180] (some 10) hU hA cert_M720_d360_in_out_in_ok

def cert_M720_d360_in_out_out_in : IndexedCert :=
  (.branch 60 (.contra 54) (.branch 120 (.branch 72 (.contra 56) (.branch 40 (.contra 227) (.branch 20 (.branch 18 (.contra 26) (.branch 24 (.contra 29) (.branch 15 (.contra 165) (.branch 30 (.contra 195) (.branch 48 (.branch 80 (.contra 51) (.branch 240 (.contra 234) (.branch 144 (.contra 235) (.dual 2 [(1, 0), (2, 2), (1, 16), (1, 98), (1, 158), (1, 241), (2, 405), (1, 593)])))) (.dual 2 [(2, 0), (2, 2), (1, 11), (2, 58), (1, 106), (2, 158), (2, 173), (1, 405)])))))) (.branch 48 (.branch 80 (.contra 51) (.branch 240 (.contra 234) (.branch 144 (.contra 235) (.branch 45 (.branch 30 (.contra 37) (.branch 24 (.contra 210) (.branch 16 (.contra 593) (.dual 2 [(1, 1), (2, 85), (2, 106), (2, 137), (1, 153), (1, 258)])))) (.branch 10 (.pack [501, 134, 11, 405, 102, 32, 65]) (.dual 2 [(2, 0), (1, 16), (1, 20), (1, 25), (2, 106), (1, 148), (1, 186), (2, 284)])))))) (.branch 12 (.branch 10 (.contra 134) (.branch 15 (.contra 148) (.branch 45 (.pack [153, 210, 37, 123, 415, 1, 60, 85, 151]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 58), (2, 91), (2, 111), (2, 186), (2, 529)])))) (.branch 30 (.branch 24 (.contra 32) (.branch 45 (.contra 37) (.dual 2 [(2, 0), (1, 20), (2, 60), (1, 106), (1, 127), (1, 143), (2, 284), (1, 405), (2, 577)]))) (.branch 24 (.pack [186, 552, 210, 58, 74, 378, 568, 405]) (.branch 10 (.branch 9 (.contra 11) (.branch 8 (.contra 405) (.branch 15 (.pack [20, 137, 7, 65, 58, 19]) (.dual 2 [(1, 58), (1, 60), (1, 85), (2, 245), (1, 295), (1, 497)])))) (.branch 8 (.branch 9 (.contra 106) (.dual 2 [(1, 23), (2, 57), (2, 253), (1, 329), (1, 333), (2, 375)])) (.branch 240 (.pack [60, 57, 19, 0, 351]) (.dual 2 [(1, 23), (1, 58), (1, 64), (1, 85), (1, 92), (1, 253), (1, 295)]))))))))))) (.branch 20 (.branch 18 (.contra 26) (.branch 15 (.contra 165) (.branch 30 (.contra 195) (.branch 48 (.branch 240 (.contra 234) (.branch 80 (.contra 620) (.branch 12 (.branch 16 (.contra 16) (.branch 10 (.contra 134) (.pack [540, 158, 1, 46, 10, 98]))) (.branch 16 (.pack [174, 501, 588, 25, 67, 98, 591]) (.dual 4 [(4, 2), (1, 5), (1, 9), (2, 46), (2, 50), (2, 198), (1, 206), (4, 241), (3, 388), (2, 441)]))))) (.branch 12 (.branch 10 (.contra 134) (.branch 45 (.contra 158) (.dual 2 [(1, 1), (1, 2), (2, 10), (2, 24), (2, 46), (2, 60), (1, 73), (2, 98)]))) (.branch 24 (.branch 40 (.contra 206) (.dual 2 [(1, 0), (2, 2), (1, 5), (2, 11), (2, 58), (1, 63), (2, 208), (2, 568)])) (.branch 6 (.branch 9 (.contra 98) (.branch 10 (.contra 388) (.pack [0, 2, 46, 24, 60]))) (.dual 2 [(2, 2), (1, 9), (1, 46), (1, 110), (2, 174), (2, 230), (2, 241)])))))))) (.branch 10 (.branch 9 (.contra 11) (.branch 12 (.contra 134) (.branch 40 (.branch 8 (.contra 9) (.branch 72 (.contra 46) (.branch 24 (.contra 206) (.branch 16 (.branch 80 (.contra 140) (.branch 144 (.contra 495) (.branch 48 (.contra 501) (.dual 1 [(1, 101), (1, 137), (1, 245), (1, 284)])))) (.dual 2 [(1, 0), (2, 44), (2, 58), (1, 102), (2, 137), (1, 245), (2, 284)]))))) (.branch 48 (.branch 240 (.contra 234) (.branch 16 (.contra 501) (.branch 15 (.pack [14, 7, 138, 490, 20, 137, 65, 169]) (.branch 18 (.pack [143, 102, 515, 245, 27, 604]) (.dual 2 [(1, 0), (1, 5), (2, 37), (2, 50), (1, 63), (2, 656)]))))) (.branch 30 (.pack [143, 14, 37, 284, 577, 110, 60, 0]) (.branch 15 (.pack [20, 7, 137, 65, 19, 420, 58]) (.branch 144 (.branch 80 (.contra 58) (.branch 240 (.contra 60) (.dual 2 [(1, 23), (1, 63), (2, 85), (1, 110), (1, 176), (1, 245)]))) (.branch 6 (.pack [102, 0, 101, 85, 110]) (.dual 2 [(1, 110), (1, 230), (2, 245), (1, 340), (1, 504), (1, 568)]))))))))) (.branch 45 (.branch 30 (.contra 37) (.branch 80 (.branch 144 (.contra 58) (.branch 240 (.contra 230) (.branch 9 (.branch 12 (.contra 123) (.branch 48 (.pack [383, 191, 471, 460, 656, 206, 8]) (.branch 72 (.pack [472, 46, 208, 8, 6, 71]) (.branch 5 (.pack [351, 85, 71, 92, 470, 340]) (.dual 2 [(1, 5), (1, 6), (1, 20), (1, 63), (1, 253), (2, 470)]))))) (.branch 15 (.pack [148, 20, 563, 253, 85, 169, 428]) (.branch 24 (.pack [206, 208, 153, 25, 85, 63]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 46), (2, 88), (2, 191)])))))) (.branch 24 (.branch 40 (.contra 206) (.branch 72 (.contra 208) (.branch 18 (.pack [434, 20, 153, 258, 568, 85, 604]) (.dual 2 [(1, 0), (2, 25), (2, 60), (2, 123), (1, 253), (1, 292), (2, 340)])))) (.branch 12 (.pack [148, 123, 153, 60, 1, 411, 85, 16]) (.branch 48 (.branch 240 (.contra 234) (.branch 16 (.pack [471, 588, 591, 20, 67, 85]) (.dual 4 [(2, 0), (2, 8), (3, 20), (2, 46), (1, 85), (3, 287), (1, 292), (1, 604), (2, 654)]))) (.branch 15 (.branch 18 (.contra 20) (.dual 6 [(3, 0), (2, 8), (2, 19), (4, 46), (4, 60), (4, 92), (3, 253), (3, 292), (2, 329), (2, 428)])) (.dual 8 [(1, 0), (6, 8), (4, 23), (2, 46), (4, 60), (1, 71), (7, 85), (4, 258), (4, 585), (2, 654)]))))))) (.branch 15 (.branch 18 (.contra 20) (.branch 12 (.contra 148) (.branch 24 (.branch 40 (.contra 22) (.branch 72 (.contra 169) (.branch 8 (.contra 420) (.dual 2 [(1, 0), (1, 19), (1, 25), (2, 58), (2, 127), (1, 167), (1, 253), (1, 292)])))) (.branch 80 (.branch 144 (.contra 58) (.dual 2 [(1, 0), (2, 46), (2, 88), (1, 253), (1, 292), (2, 460), (2, 634)])) (.dual 2 [(1, 0), (2, 46), (2, 127), (2, 234), (1, 253), (1, 292), (2, 329)]))))) (.branch 48 (.branch 240 (.contra 234) (.branch 16 (.branch 12 (.contra 16) (.branch 24 (.contra 25) (.branch 40 (.contra 588) (.dual 6 [(3, 0), (3, 8), (4, 23), (6, 38), (1, 50), (3, 67), (3, 78), (1, 329), (2, 331), (3, 347)])))) (.branch 144 (.pack [216, 50, 58, 124, 206, 324, 259]) (.branch 24 (.branch 40 (.contra 206) (.dual 8 [(2, 0), (2, 3), (4, 5), (4, 10), (5, 27), (5, 38), (3, 64), (2, 91), (3, 242), (3, 284), (3, 656)])) (.dual 770 [(350, 0), (308, 3), (110, 6), (154, 8), (539, 38), (385, 46), (420, 64), (77, 91), (231, 284), (231, 331), (385, 411), (231, 656)]))))) (.branch 40 (.branch 72 (.contra 46) (.branch 24 (.contra 206) (.branch 80 (.branch 144 (.contra 58) (.dual 2 [(1, 0), (2, 284), (1, 371), (2, 470), (2, 534), (1, 654)])) (.dual 2 [(1, 3), (1, 6), (1, 23), (1, 60), (1, 91), (1, 178), (1, 284), (2, 654)])))) (.branch 144 (.branch 80 (.contra 58) (.branch 240 (.contra 60) (.dual 9 [(8, 0), (1, 1), (1, 3), (5, 8), (4, 10), (6, 23), (3, 27), (2, 91), (2, 129), (1, 150), (7, 284)]))) (.branch 9 (.branch 12 (.branch 5 (.contra 91) (.dual 4 [(3, 0), (2, 8), (2, 10), (4, 81), (1, 99), (1, 242), (2, 529), (2, 577), (2, 634)])) (.dual 2 [(1, 0), (1, 6), (2, 8), (1, 64), (2, 284), (2, 568)])) (.dual 12 [(11, 0), (1, 1), (1, 3), (4, 10), (8, 27), (4, 88), (4, 284), (4, 331), (6, 529), (2, 577), (6, 634)])))))))))))

theorem cert_M720_d360_in_out_out_in_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 144, 240] [90, 180] (some 10) cert_M720_d360_in_out_out_in = true := by
  decide

theorem count_cert_M720_d360_in_out_out_in (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([90, 180] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 144, 240] ≤ 10 := by
  have hU : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 144, 240] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d360_in_out_out_in [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 144, 240] [90, 180] (some 10) hU hA cert_M720_d360_in_out_out_in_ok

def cert_M720_d360_in_out_out_out_in : IndexedCert :=
  (.branch 80 (.contra 58) (.branch 48 (.branch 72 (.contra 50) (.branch 30 (.contra 216) (.branch 120 (.contra 235) (.branch 60 (.branch 45 (.contra 47) (.branch 240 (.contra 49) (.branch 20 (.contra 617) (.branch 16 (.pack [16, 23, 25, 184, 141, 324, 67, 459]) (.branch 15 (.pack [459, 15, 490, 324, 22, 66]) (.dual 2 [(1, 34), (1, 63), (2, 124), (1, 240), (2, 324), (2, 514)])))))) (.branch 12 (.branch 16 (.contra 16) (.pack [540, 154, 124, 44, 1, 10, 324, 490])) (.branch 16 (.pack [174, 23, 25, 78, 44, 329, 471, 490]) (.branch 18 (.pack [26, 604, 259, 44, 324, 435, 490]) (.branch 240 (.branch 40 (.contra 44) (.dual 2 [(1, 0), (1, 5), (1, 63), (2, 121), (2, 287), (2, 548)])) (.dual 4 [(3, 0), (2, 2), (1, 5), (2, 9), (2, 22), (1, 63), (2, 198), (2, 287), (2, 490)]))))))))) (.branch 120 (.branch 72 (.contra 56) (.branch 30 (.branch 24 (.contra 32) (.branch 40 (.contra 36) (.branch 20 (.pack [26, 174, 18, 30, 608, 95, 69, 14, 478]) (.branch 60 (.branch 45 (.contra 47) (.branch 18 (.contra 187) (.pack [573, 236, 379, 75, 423, 13]))) (.branch 9 (.pack [106, 464, 305, 6, 91, 451, 243]) (.dual 2 [(1, 1), (2, 4), (2, 14), (2, 23), (1, 111), (2, 214), (1, 238)])))))) (.branch 60 (.branch 40 (.contra 45) (.branch 45 (.contra 47) (.branch 240 (.contra 236) (.branch 24 (.pack [569, 186, 29, 168, 391, 74, 10]) (.dual 8 [(7, 0), (6, 2), (6, 13), (2, 15), (2, 21), (8, 23), (1, 66), (1, 77), (6, 106), (2, 109), (2, 344)]))))) (.branch 24 (.branch 20 (.contra 29) (.branch 18 (.contra 186) (.branch 16 (.contra 569) (.dual 2 [(2, 10), (1, 22), (1, 65), (2, 74), (1, 247), (2, 378), (2, 626)])))) (.branch 20 (.branch 18 (.contra 26) (.branch 16 (.contra 174) (.branch 12 (.branch 40 (.contra 157) (.dual 1 [(1, 3), (1, 73), (1, 115), (1, 123), (1, 485)])) (.dual 2 [(2, 0), (2, 2), (2, 106), (1, 136), (1, 488), (1, 635)])))) (.branch 16 (.branch 18 (.contra 23) (.branch 12 (.contra 530) (.dual 2 [(2, 0), (1, 19), (1, 92), (1, 106), (1, 329), (1, 495), (1, 498), (1, 635)]))) (.branch 9 (.branch 8 (.contra 106) (.dual 2 [(1, 0), (1, 6), (1, 64), (1, 91), (1, 92), (1, 121), (1, 123), (1, 136), (1, 635)])) (.branch 40 (.pack [635, 189, 9, 84, 1]) (.dual 2 [(1, 0), (2, 87), (1, 258), (1, 297), (2, 485)]))))))))) (.branch 60 (.branch 45 (.contra 47) (.branch 240 (.contra 236) (.branch 20 (.branch 15 (.contra 21) (.branch 18 (.contra 26) (.branch 30 (.contra 30) (.branch 16 (.contra 174) (.dual 1 [(1, 0), (1, 2), (1, 8), (1, 13), (1, 34)]))))) (.branch 40 (.branch 24 (.contra 34) (.branch 16 (.pack [495, 23, 573, 589, 469, 97, 15]) (.branch 15 (.pack [15, 97, 190, 14, 66, 344]) (.dual 2 [(2, 0), (1, 9), (1, 75), (1, 91), (1, 113), (2, 190), (1, 305)])))) (.branch 9 (.branch 30 (.branch 18 (.contra 187) (.branch 6 (.contra 379) (.pack [573, 8, 305, 15, 267]))) (.dual 2 [(2, 6), (2, 8), (2, 13), (1, 66), (2, 129), (1, 267), (1, 344)])) (.branch 12 (.pack [13, 15, 23, 3, 10, 274]) (.dual 10 [(8, 0), (4, 23), (2, 27), (1, 63), (1, 65), (8, 75), (2, 77), (7, 116), (2, 187), (2, 331), (6, 502)]))))))) (.branch 9 (.branch 20 (.branch 18 (.contra 26) (.branch 6 (.contra 98) (.branch 16 (.contra 174) (.dual 2 [(1, 2), (2, 9), (1, 91), (2, 241), (1, 308), (2, 475), (2, 478), (2, 548)])))) (.branch 45 (.branch 12 (.contra 123) (.branch 30 (.pack [179, 100, 214, 28, 243, 305, 92, 8]) (.branch 72 (.branch 8 (.contra 8) (.branch 24 (.contra 208) (.dual 2 [(1, 6), (1, 23), (2, 71), (2, 121), (1, 294), (2, 456)]))) (.branch 18 (.pack [23, 6, 258, 92, 434, 121]) (.dual 5 [(5, 0), (3, 9), (1, 19), (4, 92), (2, 121), (3, 129), (1, 329), (2, 623)]))))) (.branch 10 (.branch 240 (.contra 121) (.dual 4 [(1, 0), (3, 6), (4, 8), (2, 22), (1, 64), (2, 65), (4, 91), (2, 129), (4, 305), (2, 495)])) (.branch 24 (.branch 16 (.contra 129) (.branch 72 (.pack [99, 8, 27, 309, 242, 226, 356]) (.dual 2 [(1, 4), (1, 6), (1, 22), (2, 63), (1, 81), (1, 91), (1, 451), (1, 623)]))) (.branch 18 (.pack [6, 23, 64, 81, 8, 93, 162]) (.dual 4 [(3, 0), (1, 1), (1, 4), (3, 8), (2, 19), (3, 91), (1, 117), (2, 178), (1, 456)])))))) (.branch 240 (.branch 15 (.branch 16 (.contra 19) (.branch 18 (.contra 162) (.branch 12 (.contra 525) (.branch 20 (.contra 548) (.branch 10 (.pack [488, 7, 14, 65, 404, 22]) (.dual 2 [(1, 0), (1, 5), (2, 214), (1, 226), (1, 551), (1, 657)])))))) (.branch 16 (.branch 18 (.contra 23) (.branch 20 (.contra 174) (.dual 2 [(2, 0), (1, 176), (2, 179), (1, 226), (2, 315), (2, 329), (1, 623)]))) (.branch 30 (.branch 45 (.contra 214) (.branch 20 (.contra 608) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 90), (2, 226), (2, 506)]))) (.branch 12 (.pack [485, 1, 10, 26, 226, 322]) (.dual 2 [(1, 0), (1, 2), (1, 26), (1, 258), (1, 322), (2, 404), (2, 623)]))))) (.branch 18 (.branch 16 (.contra 23) (.branch 20 (.contra 26) (.branch 45 (.branch 30 (.contra 28) (.branch 12 (.contra 153) (.dual 4 [(1, 0), (2, 7), (2, 22), (3, 258), (1, 297), (2, 331), (2, 434), (2, 511)]))) (.dual 4 [(1, 0), (3, 1), (1, 3), (2, 4), (2, 9), (2, 14), (2, 22), (2, 27), (2, 331)])))) (.branch 24 (.branch 8 (.pack [5, 10, 208, 63, 174, 90, 22]) (.branch 16 (.branch 20 (.contra 174) (.branch 72 (.contra 176) (.dual 4 [(3, 0), (1, 1), (1, 3), (2, 22), (2, 82), (4, 179), (2, 495)]))) (.dual 2 [(2, 0), (1, 2), (1, 18), (1, 22), (1, 82), (1, 145), (2, 208)]))) (.branch 20 (.branch 16 (.contra 174) (.dual 2 [(1, 0), (2, 2), (1, 9), (2, 18), (1, 65), (1, 373), (1, 559)])) (.branch 6 (.pack [0, 4, 3, 7, 373]) (.dual 2 [(2, 1), (1, 9), (1, 14), (1, 179), (1, 329), (1, 559)])))))))))))

theorem cert_M720_d360_in_out_out_out_in_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 240] [144, 180] (some 10) cert_M720_d360_in_out_out_out_in = true := by
  decide

theorem count_cert_M720_d360_in_out_out_out_in (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([144, 180] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 240] ≤ 10 := by
  have hU : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 240] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d360_in_out_out_out_in [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 240] [144, 180] (some 10) hU hA cert_M720_d360_in_out_out_out_in_ok

def cert_M720_d360_in_out_out_out_out : IndexedCert :=
  (.branch 120 (.branch 72 (.contra 56) (.branch 30 (.branch 24 (.contra 32) (.branch 40 (.contra 36) (.branch 20 (.branch 12 (.contra 18) (.branch 18 (.contra 26) (.branch 60 (.contra 30) (.dual 2 [(1, 2), (1, 4), (2, 14), (2, 24), (1, 80), (2, 215), (2, 238), (2, 478)])))) (.branch 48 (.branch 80 (.contra 38) (.branch 16 (.contra 180) (.branch 240 (.contra 215) (.dual 2 [(2, 1), (2, 4), (2, 14), (1, 28), (1, 47), (2, 106), (1, 187)])))) (.branch 60 (.branch 45 (.contra 47) (.branch 18 (.contra 187) (.dual 2 [(2, 0), (1, 13), (1, 14), (1, 15), (1, 53), (2, 75), (2, 106), (1, 181), (1, 572)]))) (.branch 9 (.branch 8 (.contra 106) (.dual 4 [(2, 14), (2, 19), (1, 28), (2, 57), (3, 64), (4, 91), (3, 100), (1, 256), (1, 295), (2, 305)])) (.dual 4 [(1, 1), (4, 4), (3, 14), (1, 19), (4, 28), (2, 57), (3, 111), (1, 139), (1, 238), (2, 256)]))))))) (.branch 80 (.branch 48 (.contra 51) (.branch 240 (.contra 57) (.branch 24 (.branch 20 (.contra 29) (.branch 16 (.contra 177) (.branch 18 (.contra 186) (.dual 2 [(2, 10), (1, 22), (2, 47), (1, 65), (2, 74), (1, 247), (2, 378)])))) (.branch 60 (.branch 40 (.contra 45) (.branch 45 (.contra 47) (.branch 12 (.pack [151, 13, 15, 3, 26, 106]) (.dual 2 [(1, 0), (2, 26), (1, 66), (1, 106), (1, 109), (1, 295), (1, 344), (1, 503)])))) (.branch 9 (.branch 8 (.contra 106) (.branch 12 (.pack [151, 123, 91, 6, 1, 157]) (.branch 6 (.pack [6, 98, 7, 295, 0, 84]) (.dual 2 [(1, 2), (1, 24), (2, 64), (1, 92), (1, 136), (1, 140)])))) (.branch 20 (.pack [26, 24, 115, 2, 157, 0]) (.branch 16 (.branch 12 (.contra 151) (.dual 1 [(1, 7), (1, 88), (1, 189), (1, 256)])) (.dual 2 [(1, 1), (2, 136), (1, 153), (2, 248), (1, 258)])))))))) (.branch 60 (.branch 40 (.contra 45) (.branch 45 (.contra 47) (.branch 15 (.branch 12 (.contra 15) (.branch 20 (.contra 21) (.branch 24 (.contra 168) (.dual 4 [(3, 6), (1, 7), (2, 19), (2, 49), (4, 66), (3, 87), (1, 109), (2, 141), (1, 344)])))) (.branch 12 (.branch 10 (.contra 13) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 10), (1, 16), (2, 26), (1, 49), (2, 91), (1, 149)])) (.dual 8 [(5, 0), (5, 2), (2, 26), (4, 49), (1, 103), (5, 106), (3, 109), (4, 141), (2, 175), (6, 186), (3, 267), (2, 293)]))))) (.branch 5 (.branch 20 (.branch 4 (.contra 2) (.branch 18 (.contra 26) (.branch 24 (.contra 29) (.branch 8 (.pack [70, 89, 87, 106, 248, 335]) (.branch 12 (.pack [157, 73, 94, 91, 250, 539]) (.dual 2 [(1, 0), (1, 44), (1, 84), (2, 92), (1, 173), (1, 276)])))))) (.branch 9 (.branch 12 (.contra 91) (.branch 8 (.contra 106) (.branch 6 (.pack [6, 378, 84, 0, 92, 323]) (.dual 2 [(1, 65), (1, 71), (2, 74), (1, 346), (1, 347), (2, 350), (1, 489)])))) (.branch 8 (.branch 3 (.contra 70) (.branch 15 (.contra 87) (.dual 1 [(1, 9), (1, 74), (1, 153), (1, 248), (1, 328)]))) (.branch 24 (.branch 4 (.contra 74) (.branch 18 (.contra 186) (.dual 2 [(1, 19), (1, 25), (2, 84), (2, 273), (1, 489)]))) (.branch 6 (.pack [84, 0, 3, 323, 7]) (.dual 4 [(1, 1), (1, 16), (2, 19), (1, 67), (2, 153), (2, 189), (2, 270), (2, 489)])))))) (.branch 24 (.branch 20 (.contra 29) (.branch 18 (.contra 186) (.branch 6 (.pack [378, 5, 0, 3, 22, 25]) (.branch 48 (.branch 16 (.contra 25) (.dual 2 [(1, 63), (1, 106), (1, 123), (2, 167), (1, 247), (1, 317)])) (.dual 2 [(1, 10), (2, 19), (1, 106), (1, 123), (2, 247)]))))) (.branch 9 (.branch 8 (.contra 106) (.branch 18 (.pack [6, 26, 64, 189, 81, 19]) (.dual 4 [(1, 0), (2, 3), (1, 7), (1, 19), (2, 44), (2, 123), (2, 136), (1, 173), (3, 241), (2, 471)]))) (.branch 10 (.branch 15 (.pack [7, 136, 65, 115, 82, 489]) (.dual 4 [(2, 0), (2, 1), (1, 3), (2, 9), (1, 16), (2, 26), (1, 78), (2, 108), (2, 173), (2, 189)])) (.dual 4 [(2, 0), (1, 1), (2, 3), (1, 16), (2, 19), (2, 26), (2, 44), (1, 67), (2, 115), (2, 189)]))))))))) (.branch 9 (.branch 5 (.branch 12 (.contra 91) (.branch 30 (.branch 6 (.contra 4) (.branch 18 (.contra 93) (.branch 20 (.contra 353) (.branch 60 (.pack [75, 47, 267, 344, 8, 53, 34, 347]) (.branch 24 (.branch 8 (.contra 90) (.branch 72 (.contra 356) (.dual 2 [(1, 19), (1, 22), (1, 25), (1, 38), (2, 71), (1, 205), (2, 305)]))) (.dual 4 [(3, 8), (2, 14), (2, 38), (4, 71), (1, 117), (2, 178), (2, 283), (2, 305), (2, 347), (1, 456)])))))) (.branch 48 (.branch 16 (.contra 347) (.branch 80 (.branch 6 (.contra 86) (.branch 18 (.contra 352) (.branch 60 (.pack [289, 47, 49, 267, 200, 344, 8, 34]) (.dual 2 [(2, 2), (1, 8), (2, 44), (2, 71), (2, 138), (1, 341), (1, 701)])))) (.branch 60 (.pack [49, 267, 344, 47, 2, 6, 34, 8]) (.branch 72 (.branch 8 (.contra 8) (.branch 20 (.pack [2, 699, 98, 26, 475, 354, 241, 92]) (.branch 24 (.pack [27, 99, 208, 167, 242, 306]) (.dual 4 [(1, 6), (2, 7), (4, 44), (3, 64), (1, 71), (2, 92), (1, 249)])))) (.branch 20 (.pack [2, 26, 98, 44, 92, 241]) (.branch 45 (.pack [92, 71, 44, 249, 434]) (.dual 2 [(1, 0), (1, 6), (2, 22), (1, 64), (2, 108)]))))))) (.branch 45 (.branch 60 (.contra 47) (.branch 3 (.contra 71) (.branch 15 (.contra 92) (.dual 4 [(4, 2), (4, 6), (3, 9), (1, 88), (3, 208), (2, 230), (2, 346), (1, 357), (1, 472)])))) (.branch 20 (.branch 4 (.contra 2) (.branch 18 (.contra 26) (.branch 6 (.contra 98) (.dual 1 [(1, 9), (1, 21), (1, 24), (1, 241), (1, 475)])))) (.branch 60 (.branch 3 (.contra 267) (.branch 15 (.contra 344) (.branch 40 (.branch 24 (.contra 34) (.dual 2 [(1, 6), (2, 9), (2, 53), (1, 190), (1, 382)])) (.dual 4 [(1, 5), (3, 6), (2, 8), (1, 27), (2, 53), (1, 88), (2, 175), (1, 348)])))) (.branch 72 (.branch 8 (.contra 8) (.dual 4 [(1, 7), (1, 19), (1, 27), (3, 64), (3, 99), (1, 252), (3, 306), (3, 348), (1, 456)])) (.branch 6 (.branch 18 (.contra 6) (.dual 4 [(4, 0), (3, 5), (2, 7), (2, 101), (1, 205), (1, 370), (2, 395)])) (.dual 6 [(2, 9), (3, 19), (2, 22), (6, 64), (3, 88), (2, 205), (1, 419)]))))))))) (.branch 60 (.branch 45 (.contra 47) (.branch 15 (.branch 12 (.contra 15) (.branch 20 (.contra 21) (.branch 40 (.branch 24 (.contra 22) (.branch 72 (.contra 456) (.dual 2 [(1, 0), (2, 9), (2, 53), (1, 66), (1, 77), (2, 184), (2, 187)]))) (.branch 240 (.pack [53, 19, 49, 8, 187, 77, 65]) (.dual 8 [(6, 6), (2, 7), (6, 8), (3, 14), (4, 25), (2, 27), (1, 38), (8, 66), (2, 116), (3, 138), (4, 181)]))))) (.branch 20 (.pack [26, 30, 98, 241, 8, 308, 24, 34, 49]) (.branch 40 (.branch 24 (.contra 34) (.branch 240 (.branch 48 (.contra 44) (.branch 80 (.contra 53) (.dual 6 [(2, 0), (1, 9), (1, 13), (4, 64), (5, 113), (4, 178), (2, 187), (2, 293), (4, 306), (2, 382)]))) (.branch 6 (.pack [97, 379, 382, 6, 0, 13, 184]) (.dual 2 [(2, 13), (1, 38), (1, 181), (1, 184), (2, 190), (2, 240)])))) (.branch 240 (.pack [53, 49, 8, 187, 13, 175, 0]) (.branch 18 (.pack [187, 6, 8, 13, 64, 606]) (.dual 2 [(1, 0), (1, 1), (2, 8), (1, 13), (2, 25), (1, 305), (1, 379)]))))))) (.branch 45 (.branch 12 (.contra 123) (.branch 72 (.branch 8 (.contra 8) (.branch 24 (.contra 208) (.branch 20 (.pack [478, 482, 98, 26, 241, 312, 702, 24]) (.dual 2 [(1, 0), (1, 6), (1, 64), (2, 230), (2, 305), (2, 456), (2, 471)])))) (.branch 30 (.pack [28, 478, 100, 243, 305, 471, 230, 117]) (.branch 6 (.pack [98, 6, 0, 5, 471, 7, 230]) (.branch 48 (.branch 16 (.contra 471) (.branch 80 (.branch 18 (.contra 191) (.branch 240 (.contra 230) (.dual 4 [(1, 63), (2, 138), (3, 241), (2, 429), (1, 442), (2, 522)]))) (.dual 2 [(2, 44), (1, 63), (1, 64), (2, 312), (1, 434)]))) (.branch 3 (.dual 4 [(3, 9), (2, 19), (1, 22), (2, 24), (1, 63), (1, 65), (2, 230), (2, 241), (4, 258)]) (.dual 2 [(1, 9), (1, 22), (1, 26), (2, 230), (1, 312), (1, 434)]))))))) (.branch 10 (.branch 15 (.pack [7, 14, 8, 65, 26, 82, 19, 22, 138]) (.branch 20 (.branch 18 (.contra 26) (.branch 6 (.contra 98) (.dual 2 [(1, 9), (1, 18), (2, 24), (1, 44), (1, 108), (2, 241), (1, 305), (1, 308), (2, 475)]))) (.branch 24 (.branch 40 (.pack [145, 9, 104, 247, 27, 317, 140, 44]) (.dual 2 [(1, 6), (2, 25), (1, 27), (2, 63), (1, 99), (2, 133), (2, 305)])) (.dual 2 [(1, 0), (1, 6), (2, 8), (1, 16), (1, 44), (1, 64), (1, 133), (1, 140), (2, 305)])))) (.branch 20 (.branch 18 (.contra 26) (.branch 6 (.contra 98) (.dual 8 [(6, 8), (4, 19), (4, 22), (3, 24), (5, 38), (3, 44), (2, 119), (1, 178), (8, 241), (8, 308), (2, 475)]))) (.branch 24 (.branch 8 (.pack [5, 8, 10, 63, 25, 22, 598]) (.branch 18 (.pack [6, 27, 64, 81, 25, 22, 598]) (.dual 2 [(2, 1), (1, 19), (1, 22), (1, 25), (1, 38), (2, 99), (1, 205)]))) (.branch 18 (.pack [6, 8, 64, 81, 38, 19]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 8), (2, 19), (2, 38)])))))))) (.branch 60 (.branch 45 (.contra 47) (.branch 15 (.branch 12 (.contra 15) (.branch 20 (.contra 21) (.branch 40 (.branch 24 (.contra 22) (.branch 48 (.branch 240 (.contra 44) (.branch 16 (.contra 184) (.dual 2 [(2, 0), (1, 9), (1, 75), (1, 117), (1, 138), (2, 190), (1, 289)]))) (.dual 4 [(3, 7), (2, 19), (2, 53), (3, 75), (1, 77), (1, 140), (1, 181), (4, 190), (4, 240)]))) (.branch 48 (.branch 240 (.contra 49) (.branch 16 (.pack [396, 141, 25, 187, 679, 88]) (.dual 2 [(1, 0), (1, 7), (1, 65), (2, 75), (2, 116), (2, 606)]))) (.dual 4 [(2, 0), (3, 14), (2, 19), (3, 27), (2, 53), (1, 65), (1, 66), (1, 75), (2, 77), (2, 88), (1, 116), (1, 331)]))))) (.branch 48 (.branch 240 (.contra 49) (.branch 20 (.branch 18 (.contra 26) (.branch 30 (.contra 30) (.branch 80 (.contra 200) (.dual 4 [(1, 0), (4, 2), (3, 5), (1, 13), (2, 16), (1, 34), (1, 113), (2, 184), (3, 246)])))) (.branch 16 (.pack [16, 141, 25, 184, 78, 187, 88]) (.branch 40 (.branch 24 (.contra 34) (.dual 2 [(2, 0), (1, 9), (1, 13), (1, 38), (1, 75), (1, 113), (2, 190), (1, 289)])) (.dual 2 [(1, 0), (1, 5), (2, 13), (1, 63), (2, 75), (2, 606)]))))) (.branch 30 (.branch 20 (.contra 30) (.branch 18 (.contra 187) (.dual 4 [(4, 0), (3, 13), (4, 34), (2, 53), (4, 75), (1, 139), (1, 149), (2, 181)]))) (.branch 40 (.branch 24 (.contra 34) (.dual 2 [(2, 0), (2, 2), (1, 9), (1, 13), (2, 53), (1, 113), (2, 190)])) (.branch 12 (.branch 10 (.contra 13) (.dual 4 [(2, 0), (2, 1), (2, 3), (3, 10), (4, 26), (2, 53), (1, 88), (2, 149), (1, 361)])) (.branch 20 (.pack [26, 2, 103, 53, 63]) (.dual 2 [(2, 0), (1, 27), (1, 53), (1, 88), (1, 175), (1, 331)])))))))) (.branch 80 (.branch 240 (.branch 45 (.contra 230) (.branch 15 (.branch 16 (.contra 19) (.branch 12 (.contra 147) (.branch 20 (.contra 164) (.branch 24 (.pack [167, 419, 22, 291, 27, 14]) (.dual 2 [(1, 0), (2, 14), (2, 44), (1, 252), (1, 291), (2, 331)]))))) (.branch 20 (.branch 16 (.contra 24) (.branch 18 (.contra 26) (.branch 30 (.contra 194) (.dual 2 [(2, 0), (2, 2), (1, 108), (1, 133), (1, 159), (2, 205)])))) (.branch 10 (.branch 12 (.contra 133) (.branch 40 (.pack [9, 140, 44, 205, 511, 0, 283]) (.dual 2 [(1, 0), (2, 27), (1, 101), (2, 108), (1, 244), (2, 283)]))) (.branch 48 (.branch 30 (.contra 38) (.branch 40 (.contra 44) (.dual 2 [(1, 0), (2, 16), (1, 27), (1, 63), (1, 86), (1, 331)]))) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 88), (2, 205), (2, 598)])))))) (.branch 48 (.branch 30 (.contra 38) (.branch 16 (.branch 12 (.contra 16) (.branch 20 (.contra 24) (.branch 24 (.contra 25) (.dual 4 [(1, 0), (1, 67), (3, 78), (4, 88), (2, 138), (2, 140), (4, 591), (2, 647)])))) (.branch 20 (.branch 18 (.contra 26) (.branch 12 (.contra 159) (.dual 2 [(1, 9), (2, 86), (1, 138), (1, 208), (2, 264), (1, 442), (1, 559)]))) (.branch 24 (.dual 2 [(1, 0), (1, 1), (1, 3), (1, 22), (1, 27), (1, 138), (1, 191), (1, 208), (2, 341), (1, 522)]) (.dual 2 [(2, 1), (1, 9), (2, 86), (1, 138), (2, 191), (1, 429)]))))) (.branch 20 (.branch 16 (.contra 24) (.branch 18 (.contra 26) (.branch 12 (.branch 30 (.contra 18) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 9), (2, 94), (2, 208)])) (.dual 2 [(2, 0), (2, 2), (1, 9), (1, 14), (1, 119), (1, 208), (1, 559)])))) (.branch 24 (.branch 8 (.branch 6 (.contra 5) (.branch 12 (.contra 10) (.dual 2 [(1, 9), (1, 14), (1, 22), (1, 27), (1, 28), (2, 63), (2, 88), (1, 208)]))) (.branch 40 (.branch 15 (.contra 22) (.dual 4 [(3, 1), (4, 4), (2, 27), (4, 140), (1, 153), (2, 208), (1, 258)])) (.dual 4 [(3, 0), (1, 7), (2, 14), (2, 27), (2, 28), (1, 65), (2, 208), (4, 361)]))) (.branch 15 (.branch 10 (.pack [7, 14, 82, 65, 140, 331]) (.branch 40 (.branch 45 (.branch 72 (.contra 559) (.dual 4 [(1, 0), (3, 3), (4, 28), (2, 88), (2, 647), (1, 689), (1, 657)])) (.dual 2 [(2, 1), (1, 117), (1, 331), (2, 395), (1, 650)])) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 28), (2, 88)]))) (.branch 18 (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 28), (2, 88), (2, 511)]) (.dual 3 [(1, 0), (2, 1), (2, 4), (1, 9), (1, 88), (2, 140), (1, 413)]))))))) (.branch 24 (.branch 8 (.branch 6 (.contra 5) (.branch 12 (.contra 10) (.dual 2 [(1, 2), (2, 9), (1, 19), (1, 25), (1, 27), (2, 63), (1, 90), (1, 119), (1, 167), (1, 208), (1, 434)]))) (.branch 40 (.branch 15 (.contra 22) (.branch 10 (.pack [104, 145, 247, 44, 208, 317, 26]) (.dual 72 [(32, 0), (40, 1), (27, 2), (6, 3), (36, 4), (36, 25), (36, 26), (18, 27), (36, 44), (18, 153), (36, 178), (54, 208), (9, 363)]))) (.branch 16 (.branch 48 (.contra 25) (.branch 18 (.branch 20 (.contra 26) (.branch 72 (.contra 27) (.dual 2 [(1, 1), (2, 4), (2, 19), (1, 153), (1, 258)]))) (.dual 2 [(2, 0), (1, 2), (1, 18), (1, 19), (1, 82), (1, 139), (2, 208)]))) (.branch 18 (.branch 20 (.contra 26) (.branch 72 (.contra 27) (.dual 8 [(1, 0), (5, 3), (2, 14), (2, 28), (4, 72), (3, 153), (6, 167), (3, 258), (2, 390)]))) (.dual 4 [(1, 0), (2, 1), (2, 2), (1, 4), (2, 7), (1, 18), (1, 73), (2, 167), (4, 208), (2, 517)]))))) (.branch 20 (.branch 18 (.contra 26) (.branch 12 (.branch 30 (.contra 18) (.branch 5 (.pack [73, 2, 94, 250, 89, 360]) (.dual 8 [(3, 0), (3, 1), (5, 3), (2, 9), (4, 16), (4, 19), (4, 44), (2, 65), (6, 413), (2, 559)]))) (.branch 30 (.branch 6 (.pack [80, 4, 0, 7, 400, 373]) (.branch 15 (.branch 10 (.contra 14) (.dual 2 [(2, 2), (1, 19), (1, 117), (1, 422), (1, 559), (1, 591)])) (.dual 12 [(2, 2), (1, 9), (3, 44), (10, 69), (2, 72), (8, 89), (3, 108), (6, 139), (6, 591)]))) (.dual 2 [(2, 0), (2, 2), (1, 9), (1, 19), (1, 108), (1, 559), (1, 591)])))) (.branch 10 (.branch 15 (.branch 6 (.contra 7) (.branch 30 (.contra 14) (.dual 4 [(1, 9), (2, 19), (4, 65), (2, 82), (2, 108), (2, 153), (2, 318), (1, 331), (1, 511), (2, 559)]))) (.branch 16 (.branch 240 (.branch 6 (.contra 101) (.pack [139, 244, 315, 9, 591])) (.dual 4 [(1, 0), (2, 1), (3, 4), (3, 9), (2, 16), (1, 28), (1, 258), (1, 331), (1, 511), (2, 591)])) (.branch 18 (.dual 4 [(1, 0), (3, 3), (2, 28), (2, 72), (4, 108), (1, 153), (1, 258), (4, 511)]) (.dual 2 [(2, 3), (1, 9), (1, 44), (2, 72), (1, 108)])))) (.branch 18 (.branch 45 (.branch 30 (.contra 28) (.branch 12 (.contra 153) (.dual 6 [(3, 0), (3, 19), (3, 44), (3, 258), (3, 297), (4, 331), (1, 559), (1, 591), (2, 686)]))) (.branch 16 (.dual 4 [(4, 0), (4, 16), (2, 19), (1, 117), (2, 178), (3, 331), (1, 650)]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 44), (2, 331)]))) (.branch 16 (.branch 48 (.pack [16, 591, 67, 19, 4]) (.dual 4 [(3, 0), (1, 1), (1, 4), (2, 19), (1, 117), (2, 178), (3, 413), (1, 559)])) (.dual 2 [(1, 0), (1, 1), (1, 4), (1, 44), (1, 413), (1, 422), (1, 559)]))))))))))

theorem cert_M720_d360_in_out_out_out_out_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 240] [180] (some 11) cert_M720_d360_in_out_out_out_out = true := by
  decide

theorem count_cert_M720_d360_in_out_out_out_out (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([180] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 240] ≤ 11 := by
  have hU : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 240] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d360_in_out_out_out_out [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 240] [180] (some 11) hU hA cert_M720_d360_in_out_out_out_out_ok

theorem count_cert_M720_d360_in_out_out_out (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([180] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 144, 240] ≤ 11 := by
  have hnd : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 144, 240] : List Nat).Nodup := by decide
  have hxU : 144 ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 144, 240] : List Nat) := by decide
  have hfilt : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 144, 240] : List Nat).filter (fun y => y != 144) = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 240] := by decide
  apply branch_combine S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 144, 240] 144 11 hnd hxU (by decide)
  · intro hxS
    rw [hfilt]
    apply count_cert_M720_d360_in_out_out_out_in S huff
    intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
    · exact hxS
    · exact hA a ha'
  · intro _hxNot
    rw [hfilt]
    exact count_cert_M720_d360_in_out_out_out_out S huff hA

theorem count_cert_M720_d360_in_out_out (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([180] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] ≤ 11 := by
  have hnd : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] : List Nat).Nodup := by decide
  have hxU : 90 ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] : List Nat) := by decide
  have hfilt : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] : List Nat).filter (fun y => y != 90) = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 144, 240] := by decide
  apply branch_combine S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] 90 11 hnd hxU (by decide)
  · intro hxS
    rw [hfilt]
    apply count_cert_M720_d360_in_out_out_in S huff
    intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
    · exact hxS
    · exact hA a ha'
  · intro _hxNot
    rw [hfilt]
    exact count_cert_M720_d360_in_out_out_out S huff hA

theorem count_cert_M720_d360_in_out (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([180] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] ≤ 11 := by
  have hnd : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] : List Nat).Nodup := by decide
  have hxU : 36 ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] : List Nat) := by decide
  have hfilt : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] : List Nat).filter (fun y => y != 36) = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] := by decide
  apply branch_combine S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] 36 11 hnd hxU (by decide)
  · intro hxS
    rw [hfilt]
    apply count_cert_M720_d360_in_out_in S huff
    intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
    · exact hxS
    · exact hA a ha'
  · intro _hxNot
    rw [hfilt]
    exact count_cert_M720_d360_in_out_out S huff hA

theorem count_cert_M720_d360_in (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([180] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240, 360] ≤ 11 := by
  have hnd : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240, 360] : List Nat).Nodup := by decide
  have hxU : 360 ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240, 360] : List Nat) := by decide
  have hfilt : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240, 360] : List Nat).filter (fun y => y != 360) = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] := by decide
  apply branch_combine S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240, 360] 360 11 hnd hxU (by decide)
  · intro hxS
    rw [hfilt]
    apply count_cert_M720_d360_in_in S huff
    intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
    · exact hxS
    · exact hA a ha'
  · intro _hxNot
    rw [hfilt]
    exact count_cert_M720_d360_in_out S huff hA

def cert_M720_d360_out_in_in : IndexedCert :=
  (.branch 60 (.contra 52) (.branch 90 (.contra 55) (.branch 120 (.branch 45 (.contra 48) (.branch 40 (.contra 225) (.branch 30 (.branch 24 (.contra 32) (.branch 18 (.contra 188) (.branch 20 (.contra 193) (.branch 80 (.branch 48 (.contra 38) (.branch 240 (.contra 57) (.branch 144 (.contra 217) (.branch 16 (.contra 574) (.dual 1 [(1, 14), (1, 95), (1, 282), (1, 543), (1, 651)]))))) (.branch 48 (.branch 144 (.contra 50) (.branch 16 (.contra 180) (.branch 240 (.contra 215) (.dual 1 [(1, 14), (1, 95), (1, 282), (1, 543), (1, 651)])))) (.dual 4 [(3, 14), (1, 19), (2, 62), (1, 139), (4, 238), (4, 282), (4, 380), (4, 543), (2, 576)])))))) (.branch 15 (.branch 12 (.contra 146) (.branch 18 (.contra 161) (.branch 20 (.contra 163) (.branch 24 (.contra 550) (.dual 4 [(1, 0), (2, 7), (4, 19), (2, 50), (2, 51), (2, 87), (2, 223), (3, 251), (1, 290), (2, 345), (2, 403), (2, 452)]))))) (.branch 48 (.branch 144 (.contra 50) (.branch 80 (.contra 51) (.branch 240 (.contra 231) (.branch 36 (.pack [197, 183, 33, 403, 286, 12, 0]) (.dual 2 [(2, 0), (2, 2), (2, 8), (1, 16), (2, 27), (1, 132), (1, 499)]))))) (.branch 24 (.pack [29, 27, 33, 5, 74, 132, 62, 177, 242]) (.branch 36 (.branch 20 (.contra 197) (.dual 2 [(1, 0), (2, 12), (2, 62), (1, 96), (1, 239), (2, 286), (2, 507), (2, 584)])) (.branch 10 (.branch 9 (.contra 120) (.branch 12 (.contra 132) (.branch 8 (.contra 403) (.dual 1 [(1, 0), (1, 2), (1, 23), (1, 57)])))) (.branch 16 (.dual 2 [(2, 0), (2, 2), (2, 8), (1, 23), (1, 57), (1, 150), (1, 151), (1, 172)]) (.dual 4 [(3, 0), (3, 2), (1, 3), (4, 8), (2, 57), (2, 62), (1, 73), (2, 535)])))))))))) (.branch 48 (.branch 144 (.contra 50) (.branch 240 (.contra 231) (.branch 40 (.branch 36 (.contra 39) (.branch 45 (.contra 43) (.branch 24 (.contra 204) (.branch 16 (.contra 587) (.branch 12 (.pack [409, 132, 152, 122, 146, 38, 1, 250]) (.branch 20 (.pack [618, 163, 193, 8, 386, 2]) (.dual 7 [(5, 0), (2, 6), (3, 8), (2, 9), (1, 38), (1, 64), (2, 114), (5, 138), (1, 257), (6, 282), (1, 352)]))))))) (.branch 36 (.branch 24 (.contra 33) (.branch 16 (.contra 183) (.branch 20 (.pack [618, 163, 193, 31, 386, 112, 2, 64]) (.branch 12 (.pack [112, 132, 17, 146, 12, 38, 3, 275]) (.dual 2 [(1, 0), (2, 38), (2, 76), (1, 96), (1, 239), (2, 452), (2, 507)]))))) (.branch 24 (.branch 16 (.contra 25) (.branch 18 (.contra 27) (.branch 15 (.pack [146, 418, 166, 126, 163, 138, 251, 4]) (.branch 30 (.pack [38, 193, 132, 5, 282, 484]) (.dual 2 [(1, 0), (2, 2), (1, 5), (1, 63), (2, 132), (2, 703)]))))) (.branch 20 (.branch 15 (.contra 163) (.branch 30 (.contra 193) (.branch 80 (.contra 618) (.dual 2 [(1, 0), (2, 2), (1, 6), (2, 16), (1, 64), (2, 107)])))) (.branch 10 (.branch 12 (.contra 132) (.branch 16 (.contra 499) (.dual 2 [(1, 0), (1, 7), (2, 8), (1, 65), (2, 191), (2, 282)]))) (.dual 6 [(5, 0), (4, 8), (4, 16), (2, 38), (1, 67), (1, 78), (2, 92), (2, 114), (2, 146), (4, 191), (4, 282)])))))))) (.branch 15 (.branch 12 (.contra 146) (.branch 20 (.contra 163) (.branch 24 (.branch 40 (.contra 22) (.branch 18 (.contra 27) (.branch 36 (.contra 33) (.branch 9 (.contra 126) (.pack [418, 166, 251, 7, 176, 631]))))) (.branch 36 (.branch 40 (.contra 39) (.branch 9 (.contra 452) (.branch 45 (.contra 554) (.branch 10 (.pack [7, 507, 14, 65, 19, 491]) (.dual 2 [(1, 4), (1, 19), (1, 62), (2, 114), (2, 251), (1, 325), (1, 574)]))))) (.branch 144 (.branch 240 (.contra 62) (.branch 80 (.branch 30 (.contra 217) (.branch 45 (.contra 229) (.pack [491, 8, 325, 23, 251]))) (.dual 2 [(1, 4), (1, 7), (2, 8), (1, 14), (2, 23), (2, 43), (2, 251)]))) (.branch 30 (.branch 10 (.contra 14) (.dual 4 [(3, 4), (1, 6), (2, 8), (2, 19), (2, 28), (2, 43), (1, 93), (2, 117), (4, 251), (2, 574), (2, 631)])) (.dual 3 [(3, 7), (1, 8), (2, 19), (2, 43), (1, 92), (2, 114), (3, 251), (1, 348), (1, 601)]))))))) (.branch 30 (.branch 20 (.contra 193) (.branch 24 (.branch 18 (.contra 27) (.branch 36 (.contra 33) (.branch 40 (.contra 204) (.dual 2 [(2, 0), (1, 8), (1, 10), (1, 132), (2, 176), (2, 282), (1, 484), (1, 516), (2, 631)])))) (.branch 144 (.branch 240 (.contra 62) (.branch 80 (.contra 217) (.dual 2 [(2, 0), (2, 8), (1, 23), (1, 28), (2, 39), (2, 132), (1, 179), (2, 282)]))) (.dual 4 [(4, 0), (4, 8), (4, 28), (4, 39), (3, 132), (1, 139), (4, 282), (1, 526), (2, 574), (2, 631)])))) (.branch 40 (.branch 36 (.contra 39) (.branch 45 (.contra 43) (.branch 24 (.contra 204) (.branch 12 (.pack [122, 409, 132, 152, 1, 150, 250]) (.dual 6 [(5, 0), (4, 2), (4, 8), (2, 9), (2, 23), (4, 62), (4, 140), (1, 257), (1, 296), (2, 354), (2, 601)]))))) (.branch 144 (.branch 240 (.contra 62) (.branch 24 (.pack [176, 27, 33, 132, 5, 209, 242, 2]) (.branch 80 (.branch 45 (.contra 229) (.dual 2 [(2, 0), (1, 2), (2, 8), (2, 23), (2, 132), (1, 610), (1, 642)])) (.dual 2 [(2, 0), (1, 2), (2, 8), (2, 23), (1, 31), (1, 76), (2, 132)])))) (.branch 24 (.branch 18 (.contra 27) (.branch 36 (.contra 33) (.dual 4 [(1, 0), (4, 2), (2, 5), (2, 10), (1, 99), (2, 132), (3, 242), (2, 496), (2, 565), (2, 624)]))) (.branch 12 (.branch 10 (.contra 132) (.branch 36 (.pack [112, 17, 12, 526, 3, 31]) (.branch 9 (.branch 8 (.contra 8) (.dual 4 [(3, 0), (1, 73), (4, 81), (1, 250), (2, 472), (2, 526), (2, 698)])) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 334), (2, 526)])))) (.branch 36 (.branch 45 (.branch 20 (.contra 31) (.dual 1 [(1, 0), (1, 8), (1, 76), (1, 182), (1, 507)])) (.dual 4 [(3, 0), (3, 2), (3, 8), (1, 24), (1, 101), (1, 172), (1, 239), (1, 348), (1, 507), (2, 508)])) (.dual 4 [(3, 0), (4, 2), (1, 6), (2, 8), (1, 64), (2, 107), (2, 172), (2, 496)]))))))))))))

theorem cert_M720_d360_out_in_in_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240] [360, 72] (some 10) cert_M720_d360_out_in_in = true := by
  decide

theorem count_cert_M720_d360_out_in_in (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([360, 72] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240] ≤ 10 := by
  have hU : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d360_out_in_in [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240] [360, 72] (some 10) hU hA cert_M720_d360_out_in_in_ok

def cert_M720_d360_out_in_out_in : IndexedCert :=
  (.branch 45 (.contra 48) (.branch 30 (.branch 24 (.contra 32) (.branch 40 (.contra 36) (.branch 18 (.contra 188) (.branch 90 (.contra 218) (.branch 16 (.branch 48 (.contra 180) (.branch 144 (.contra 576) (.branch 60 (.branch 20 (.contra 30) (.branch 80 (.contra 181) (.branch 240 (.contra 572) (.pack [380, 13, 75, 558, 238])))) (.branch 20 (.pack [197, 18, 24, 173, 380, 14, 69]) (.dual 2 [(1, 4), (2, 14), (2, 57), (2, 111), (1, 286), (1, 380), (1, 651), (1, 652)]))))) (.branch 20 (.branch 12 (.contra 18) (.branch 60 (.contra 30) (.branch 36 (.contra 197) (.pack [69, 8, 50, 14, 4, 57])))) (.branch 8 (.pack [95, 8, 111, 238, 50, 342, 109, 57]) (.dual 2 [(1, 0), (2, 14), (2, 38), (2, 75), (1, 380), (2, 543), (2, 632), (1, 651)])))))))) (.branch 60 (.branch 40 (.contra 45) (.branch 15 (.branch 12 (.contra 15) (.branch 20 (.contra 21) (.branch 24 (.contra 168) (.branch 36 (.contra 558) (.branch 10 (.branch 6 (.contra 7) (.branch 8 (.contra 109) (.branch 90 (.contra 492) (.dual 2 [(2, 23), (1, 49), (1, 53), (2, 65), (1, 289), (1, 345), (1, 653)])))) (.branch 4 (.branch 3 (.contra 66) (.branch 6 (.contra 77) (.dual 2 [(1, 8), (1, 19), (2, 20), (2, 50), (1, 53), (1, 88), (1, 345)]))) (.dual 2 [(2, 0), (1, 8), (2, 19), (2, 20), (2, 51), (1, 87), (1, 345)]))))))) (.branch 80 (.branch 48 (.contra 51) (.branch 240 (.contra 53) (.branch 24 (.pack [629, 29, 33, 177, 211, 27, 391, 74, 8]) (.branch 12 (.branch 10 (.contra 13) (.branch 16 (.contra 151) (.branch 90 (.pack [125, 42, 416, 542, 155, 1, 326]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 17), (2, 336), (2, 449)])))) (.branch 36 (.pack [223, 197, 42, 584, 286, 8, 144, 0]) (.branch 8 (.branch 9 (.contra 8) (.branch 10 (.contra 109) (.dual 2 [(1, 23), (1, 24), (2, 70), (2, 376), (1, 431)]))) (.dual 7 [(3, 0), (2, 2), (4, 23), (2, 64), (1, 260), (1, 268), (4, 326), (3, 503), (3, 621), (2, 622), (4, 653)]))))))) (.branch 90 (.branch 36 (.contra 42) (.branch 24 (.contra 211) (.branch 20 (.contra 622) (.branch 10 (.pack [109, 11, 13, 326, 49, 502, 245]) (.dual 2 [(1, 8), (2, 60), (1, 125), (2, 260), (2, 326), (1, 416), (2, 595)]))))) (.branch 36 (.branch 24 (.contra 33) (.branch 20 (.contra 197) (.dual 2 [(2, 0), (1, 8), (1, 12), (1, 17), (1, 109), (1, 144), (2, 183), (2, 221), (2, 286)]))) (.branch 24 (.pack [29, 27, 5, 74, 13, 50, 175, 242]) (.branch 16 (.branch 240 (.pack [173, 149, 49, 8, 101, 254, 23]) (.dual 2 [(2, 0), (2, 2), (2, 8), (1, 13), (1, 16), (2, 23), (1, 141)])) (.dual 4 [(3, 0), (4, 2), (1, 6), (2, 8), (2, 13), (2, 49), (2, 50), (1, 64), (2, 109), (2, 533)])))))))) (.branch 80 (.branch 48 (.contra 51) (.branch 240 (.contra 57) (.branch 24 (.branch 18 (.contra 27) (.branch 20 (.contra 29) (.pack [629, 33, 177, 10, 99, 46, 74, 65]))) (.branch 5 (.branch 9 (.branch 8 (.contra 8) (.branch 3 (.contra 268) (.pack [345, 348, 325, 2, 11, 12, 350]))) (.branch 20 (.branch 4 (.contra 2) (.branch 16 (.contra 24) (.branch 36 (.contra 197) (.branch 8 (.pack [70, 87, 89, 337, 248, 541]) (.dual 2 [(1, 0), (1, 20), (1, 46), (1, 73), (1, 250), (1, 491), (1, 512)]))))) (.branch 6 (.pack [325, 326, 84, 0, 3, 96, 7]) (.branch 8 (.pack [70, 88, 87, 112, 46, 332]) (.dual 2 [(1, 23), (2, 46), (2, 65), (1, 151), (2, 286), (1, 535)]))))) (.branch 16 (.pack [24, 151, 584, 8, 295, 23, 504, 647]) (.branch 36 (.branch 20 (.contra 197) (.branch 144 (.contra 223) (.dual 2 [(1, 8), (1, 12), (1, 17), (2, 46), (2, 65), (1, 79), (1, 96)]))) (.branch 90 (.branch 40 (.contra 46) (.dual 2 [(2, 0), (1, 8), (1, 11), (2, 20), (1, 110), (2, 541)])) (.branch 12 (.dual 1 [(1, 0), (1, 8), (1, 82), (1, 157), (1, 535)]) (.dual 2 [(1, 0), (2, 8), (1, 262), (1, 301), (2, 491)]))))))))) (.branch 24 (.branch 18 (.contra 27) (.branch 20 (.contra 29) (.branch 36 (.contra 33) (.branch 15 (.pack [169, 22, 50, 99, 10, 74, 19, 65]) (.branch 6 (.pack [99, 5, 326, 0, 3, 50, 104]) (.dual 2 [(2, 10), (1, 11), (1, 44), (1, 46), (1, 50), (2, 74), (1, 176), (1, 242), (1, 244)])))))) (.branch 5 (.branch 20 (.branch 4 (.contra 2) (.branch 36 (.contra 197) (.branch 8 (.pack [70, 8, 89, 87, 337, 248, 50, 173]) (.branch 12 (.pack [73, 157, 94, 542, 250, 50, 173]) (.branch 40 (.pack [84, 46, 354, 50, 173, 270]) (.dual 2 [(2, 50), (1, 64), (1, 65), (2, 173), (2, 326), (1, 345)])))))) (.branch 8 (.branch 9 (.contra 8) (.branch 3 (.contra 70) (.branch 15 (.contra 87) (.dual 2 [(1, 3), (2, 9), (2, 50), (1, 112), (1, 248), (1, 286), (2, 328), (2, 333)])))) (.branch 6 (.branch 40 (.contra 84) (.branch 90 (.contra 326) (.dual 1 [(1, 0), (1, 6), (1, 7), (1, 150), (1, 286), (1, 323)]))) (.branch 9 (.branch 3 (.contra 268) (.branch 15 (.contra 345) (.dual 2 [(2, 11), (1, 16), (1, 50), (1, 150), (2, 286), (2, 350)]))) (.branch 48 (.branch 144 (.contra 50) (.dual 2 [(2, 16), (1, 20), (2, 44), (1, 65), (1, 245), (2, 286)])) (.dual 4 [(2, 1), (2, 17), (2, 19), (2, 23), (1, 46), (1, 60), (1, 226), (2, 270), (2, 286), (2, 492)])))))) (.branch 36 (.branch 20 (.contra 197) (.branch 48 (.branch 144 (.contra 41) (.branch 16 (.contra 183) (.branch 15 (.pack [556, 170, 96, 12, 20, 65]) (.dual 2 [(2, 0), (1, 8), (1, 11), (2, 17), (1, 44), (1, 46), (1, 108)])))) (.branch 18 (.branch 12 (.contra 17) (.branch 6 (.pack [79, 96, 6, 0, 23, 46, 7]) (.dual 2 [(1, 8), (1, 9), (1, 19), (1, 23), (1, 46), (1, 60), (1, 64), (1, 68), (1, 319)]))) (.branch 8 (.pack [96, 112, 8, 239, 46, 19]) (.dual 4 [(1, 0), (3, 3), (1, 12), (1, 19), (3, 46), (1, 60), (2, 65), (1, 121), (1, 170), (1, 244), (2, 466)]))))) (.branch 90 (.branch 40 (.contra 46) (.branch 10 (.pack [110, 11, 492, 542, 102, 50, 244]) (.dual 2 [(2, 0), (2, 8), (1, 16), (2, 20), (1, 50), (1, 60), (1, 173), (1, 542)]))) (.branch 144 (.branch 48 (.contra 50) (.branch 240 (.branch 40 (.contra 226) (.dual 2 [(1, 0), (1, 1), (1, 3), (1, 8), (1, 121), (2, 162), (2, 173), (1, 404)])) (.dual 2 [(1, 1), (2, 7), (2, 8), (2, 23), (1, 157), (1, 262)]))) (.branch 16 (.branch 48 (.branch 12 (.contra 16) (.dual 2 [(1, 0), (2, 8), (1, 67), (1, 78), (2, 136), (2, 173)])) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 8), (2, 136), (2, 173)])) (.branch 40 (.pack [44, 8, 157, 136, 0]) (.dual 2 [(1, 1), (2, 6), (1, 65), (1, 108), (1, 115), (1, 539)]))))))))))))

theorem cert_M720_d360_out_in_out_in_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 144, 240] [120, 72] (some 10) cert_M720_d360_out_in_out_in = true := by
  decide

theorem count_cert_M720_d360_out_in_out_in (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([120, 72] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 144, 240] ≤ 10 := by
  have hU : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 144, 240] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d360_out_in_out_in [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 144, 240] [120, 72] (some 10) hU hA cert_M720_d360_out_in_out_in_ok

def cert_M720_d360_out_in_out_out_in : IndexedCert :=
  (.branch 15 (.branch 12 (.contra 15) (.branch 20 (.contra 21) (.branch 24 (.branch 40 (.contra 22) (.branch 18 (.contra 27) (.branch 36 (.contra 33) (.branch 8 (.contra 116) (.branch 90 (.contra 169) (.branch 16 (.pack [176, 19, 25, 66, 7, 181, 92]) (.dual 2 [(1, 0), (2, 14), (2, 50), (2, 53), (1, 66), (1, 77), (2, 92)]))))))) (.branch 16 (.branch 240 (.contra 19) (.branch 48 (.branch 144 (.contra 50) (.branch 10 (.contra 141) (.branch 36 (.contra 183) (.branch 40 (.contra 184) (.branch 6 (.contra 396) (.branch 90 (.contra 595) (.dual 1 [(1, 8), (1, 28), (1, 289), (1, 679)]))))))) (.branch 36 (.pack [128, 42, 427, 170, 171, 66, 502, 181, 398]) (.branch 40 (.branch 90 (.contra 46) (.branch 18 (.contra 190) (.branch 144 (.contra 589) (.dual 2 [(1, 9), (1, 14), (2, 77), (2, 92), (1, 117), (2, 647)])))) (.branch 10 (.branch 6 (.contra 7) (.branch 30 (.contra 14) (.branch 144 (.contra 502) (.dual 1 [(1, 65), (1, 88), (1, 137), (1, 311)])))) (.branch 30 (.branch 80 (.contra 181) (.dual 1 [(1, 4), (1, 8), (1, 23), (1, 37), (1, 66)])) (.dual 4 [(1, 0), (3, 8), (4, 23), (3, 66), (1, 77), (2, 85), (1, 88), (1, 348), (2, 594)]))))))) (.branch 36 (.branch 90 (.contra 42) (.branch 9 (.contra 128) (.branch 40 (.contra 170) (.branch 45 (.contra 171) (.pack [427, 66, 7, 41, 53, 684]))))) (.branch 10 (.branch 6 (.contra 7) (.branch 30 (.contra 14) (.branch 90 (.pack [110, 11, 46, 137, 20, 65, 49, 491]) (.dual 3 [(1, 8), (1, 9), (3, 49), (2, 65), (1, 66), (2, 92), (2, 190), (3, 491), (1, 697)])))) (.branch 18 (.branch 90 (.contra 20) (.branch 40 (.contra 190) (.dual 2 [(1, 0), (2, 8), (2, 28), (2, 50), (2, 53), (1, 66), (1, 77)]))) (.branch 48 (.branch 240 (.contra 49) (.branch 144 (.contra 50) (.dual 4 [(2, 0), (2, 8), (1, 37), (2, 38), (2, 46), (2, 66), (1, 75), (1, 77), (1, 85), (2, 92), (2, 429)]))) (.branch 6 (.pack [77, 0, 53, 376, 382, 4]) (.dual 2 [(2, 8), (1, 37), (1, 46), (1, 53), (2, 66), (1, 92), (1, 217), (1, 226)])))))))))) (.branch 90 (.branch 36 (.contra 42) (.branch 40 (.contra 46) (.branch 24 (.contra 211) (.branch 48 (.branch 240 (.contra 49) (.branch 144 (.contra 50) (.branch 16 (.contra 595) (.branch 20 (.pack [200, 30, 199, 110, 125, 2, 0]) (.dual 2 [(2, 0), (1, 8), (1, 11), (2, 37), (1, 110), (2, 155), (2, 289)]))))) (.branch 12 (.pack [416, 125, 13, 155, 1, 150, 18, 53, 85]) (.branch 45 (.branch 30 (.contra 37) (.branch 20 (.contra 199) (.dual 2 [(1, 8), (1, 11), (2, 60), (2, 85), (1, 110), (2, 260), (2, 594)]))) (.branch 10 (.branch 9 (.contra 11) (.branch 8 (.contra 110) (.dual 2 [(1, 0), (1, 2), (1, 30), (2, 53), (1, 75), (1, 102), (1, 245), (2, 502)]))) (.dual 2 [(2, 0), (1, 2), (2, 8), (2, 23), (1, 30), (2, 53), (1, 75)])))))))) (.branch 48 (.branch 240 (.contra 49) (.branch 144 (.contra 50) (.branch 36 (.branch 24 (.contra 33) (.branch 16 (.contra 183) (.branch 20 (.branch 30 (.contra 30) (.branch 45 (.contra 31) (.branch 80 (.contra 200) (.dual 1 [(1, 2), (1, 12), (1, 103), (1, 190), (1, 239)])))) (.branch 12 (.pack [13, 546, 112, 12, 17, 38, 1]) (.dual 8 [(6, 0), (7, 8), (7, 38), (7, 76), (3, 144), (5, 190), (1, 239), (1, 272), (1, 306), (2, 393), (1, 524)]))))) (.branch 24 (.branch 16 (.contra 25) (.branch 18 (.contra 27) (.branch 40 (.contra 34) (.branch 30 (.pack [38, 30, 13, 5, 484, 75]) (.dual 2 [(1, 0), (2, 2), (1, 5), (2, 13), (1, 63), (2, 703)]))))) (.branch 20 (.branch 30 (.contra 30) (.branch 80 (.contra 200) (.dual 2 [(2, 0), (2, 2), (2, 8), (1, 13), (1, 16), (1, 141), (2, 190)]))) (.branch 16 (.branch 12 (.contra 16) (.branch 10 (.contra 141) (.branch 40 (.contra 184) (.dual 2 [(1, 0), (1, 8), (1, 28), (1, 38), (1, 67), (1, 78), (1, 348), (1, 687)])))) (.dual 2 [(2, 0), (2, 8), (2, 13), (1, 38), (1, 75), (2, 190), (1, 289)]))))))) (.branch 30 (.branch 20 (.contra 30) (.branch 24 (.branch 18 (.contra 27) (.branch 36 (.contra 33) (.branch 40 (.contra 34) (.dual 2 [(1, 0), (1, 5), (2, 13), (1, 63), (2, 75), (2, 181), (2, 484), (2, 627)])))) (.branch 36 (.branch 12 (.pack [12, 112, 13, 546, 17, 160, 1, 4, 217, 149]) (.branch 16 (.branch 80 (.contra 181) (.branch 240 (.contra 582) (.dual 2 [(1, 0), (2, 75), (1, 96), (2, 190), (1, 239), (2, 466), (2, 524)]))) (.dual 2 [(2, 0), (2, 8), (1, 53), (2, 75), (2, 190), (1, 217), (1, 221), (2, 524)]))) (.branch 16 (.branch 80 (.contra 181) (.dual 2 [(2, 0), (2, 8), (2, 13), (1, 23), (1, 28), (2, 75), (2, 178), (1, 179)])) (.dual 2 [(2, 0), (2, 8), (2, 13), (2, 28), (1, 53), (2, 75), (1, 217), (1, 226)]))))) (.branch 40 (.branch 24 (.contra 34) (.branch 18 (.contra 190) (.branch 12 (.branch 10 (.contra 13) (.branch 8 (.contra 113) (.branch 36 (.contra 546) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 53), (2, 150), (2, 482)])))) (.branch 16 (.branch 144 (.contra 589) (.branch 9 (.pack [8, 382, 306, 24, 465, 71]) (.dual 2 [(2, 0), (1, 2), (2, 9), (1, 31), (2, 53), (1, 76)]))) (.dual 16 [(15, 0), (5, 8), (11, 9), (4, 31), (8, 53), (1, 71), (11, 76), (1, 221), (7, 226), (5, 306), (4, 354), (1, 382), (8, 621)]))))) (.branch 144 (.branch 16 (.branch 18 (.contra 23) (.branch 12 (.contra 150) (.branch 24 (.contra 176) (.branch 10 (.contra 502) (.dual 6 [(5, 0), (4, 2), (4, 8), (2, 24), (2, 88), (6, 221), (1, 255), (1, 294), (2, 472)]))))) (.branch 240 (.branch 80 (.contra 53) (.branch 36 (.contra 221) (.branch 24 (.contra 627) (.dual 8 [(4, 0), (2, 1), (4, 2), (3, 8), (2, 64), (3, 121), (4, 322), (5, 404), (6, 533), (4, 614)])))) (.branch 12 (.branch 10 (.contra 13) (.branch 36 (.pack [33, 12, 112, 17, 3, 541, 275]) (.dual 2 [(2, 3), (2, 8), (1, 27), (2, 73), (1, 209), (1, 605)]))) (.branch 24 (.branch 18 (.contra 27) (.branch 36 (.contra 33) (.pack [5, 209, 2, 242]))) (.dual 2 [(2, 0), (1, 2), (2, 8), (1, 76), (1, 144), (1, 605), (1, 621)]))))) (.branch 36 (.branch 24 (.contra 33) (.dual 4 [(4, 0), (1, 2), (4, 8), (2, 13), (2, 17), (2, 24), (1, 31), (2, 53), (3, 76), (2, 144), (2, 582)])) (.branch 9 (.branch 8 (.contra 8) (.dual 8 [(7, 0), (6, 2), (1, 6), (6, 13), (6, 27), (4, 53), (1, 64), (2, 149), (2, 175), (2, 307), (2, 355), (4, 472)])) (.branch 12 (.branch 10 (.contra 13) (.dual 4 [(1, 0), (2, 1), (2, 3), (2, 10), (2, 24), (2, 27), (2, 53), (1, 73), (2, 149), (1, 250), (2, 690)])) (.branch 240 (.branch 80 (.contra 53) (.dual 2 [(1, 0), (2, 2), (2, 27), (1, 101), (1, 244)])) (.dual 2 [(2, 0), (1, 2), (1, 24), (2, 27), (1, 88)])))))))))))

theorem cert_M720_d360_out_in_out_out_in_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 80, 90, 144, 240] [60, 72] (some 10) cert_M720_d360_out_in_out_out_in = true := by
  decide

theorem count_cert_M720_d360_out_in_out_out_in (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([60, 72] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 80, 90, 144, 240] ≤ 10 := by
  have hU : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 80, 90, 144, 240] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d360_out_in_out_out_in [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 80, 90, 144, 240] [60, 72] (some 10) hU hA cert_M720_d360_out_in_out_out_in_ok

def cert_M720_d360_out_in_out_out_out : IndexedCert :=
  (.branch 80 (.branch 48 (.branch 30 (.contra 38) (.branch 144 (.contra 50) (.branch 16 (.branch 12 (.contra 16) (.branch 20 (.contra 24) (.branch 24 (.contra 25) (.branch 36 (.contra 183) (.dual 2 [(1, 0), (1, 8), (2, 19), (1, 46), (1, 67), (1, 78), (1, 88), (1, 140), (2, 191), (1, 348), (1, 504)]))))) (.branch 24 (.branch 18 (.contra 27) (.branch 36 (.contra 33) (.branch 240 (.branch 40 (.contra 44) (.branch 15 (.contra 167) (.branch 90 (.contra 628) (.dual 4 [(1, 0), (3, 2), (1, 3), (3, 63), (1, 86), (3, 133), (1, 390), (1, 442), (4, 703)])))) (.branch 8 (.pack [10, 5, 8, 442, 341, 63, 22, 110]) (.dual 2 [(1, 0), (1, 1), (1, 2), (1, 86), (1, 159), (2, 169), (2, 522), (2, 703)]))))) (.branch 20 (.branch 12 (.contra 159) (.branch 240 (.branch 40 (.contra 44) (.branch 15 (.contra 164) (.pack [619, 108, 264, 481, 191, 86]))) (.dual 4 [(1, 2), (2, 8), (4, 46), (3, 86), (1, 96), (4, 138), (4, 191), (1, 239), (3, 264), (2, 481)]))) (.branch 18 (.branch 45 (.contra 191) (.branch 10 (.branch 15 (.contra 138) (.branch 90 (.contra 515) (.dual 2 [(2, 9), (1, 64), (1, 68), (1, 79), (1, 86), (2, 133), (1, 352)]))) (.dual 2 [(1, 1), (2, 8), (1, 17), (2, 20), (2, 44), (1, 68), (2, 86)]))) (.branch 15 (.branch 10 (.contra 138) (.dual 2 [(1, 1), (2, 8), (2, 86), (1, 147), (2, 170), (1, 252), (2, 563)])) (.branch 8 (.branch 9 (.contra 8) (.dual 2 [(1, 1), (2, 46), (2, 86), (2, 108), (1, 112), (1, 239)])) (.dual 2 [(1, 0), (1, 1), (2, 11), (2, 44), (1, 76), (1, 86), (1, 547)]))))))))) (.branch 30 (.branch 144 (.contra 217) (.branch 90 (.branch 45 (.contra 37) (.branch 40 (.contra 46) (.branch 10 (.pack [504, 110, 14, 11, 518, 143, 4, 222, 18]) (.branch 20 (.branch 12 (.contra 18) (.branch 16 (.contra 24) (.pack [194, 69, 4, 20, 8, 33]))) (.branch 9 (.branch 8 (.contra 8) (.branch 15 (.contra 127) (.dual 2 [(1, 3), (2, 64), (1, 99), (2, 222), (1, 309), (2, 348)]))) (.dual 4 [(3, 1), (4, 4), (2, 20), (2, 27), (2, 33), (1, 112), (1, 239), (2, 424), (4, 575)])))))) (.branch 36 (.branch 24 (.contra 33) (.branch 20 (.pack [24, 443, 194, 18, 131, 31, 523, 80, 277]) (.branch 45 (.branch 18 (.contra 28) (.branch 12 (.contra 160) (.branch 16 (.contra 182) (.pack [8, 265, 523, 555, 4])))) (.branch 10 (.branch 15 (.contra 14) (.branch 40 (.contra 523) (.dual 2 [(1, 8), (1, 12), (1, 17), (2, 72), (1, 79), (1, 96), (2, 139)]))) (.branch 8 (.pack [8, 96, 112, 342, 239, 117]) (.dual 2 [(2, 4), (2, 12), (1, 19), (2, 68), (1, 170), (1, 178)])))))) (.branch 9 (.branch 8 (.contra 8) (.branch 5 (.pack [93, 4, 356, 348, 92, 72, 283, 18]) (.branch 6 (.pack [6, 99, 100, 0, 24, 3, 7]) (.dual 6 [(3, 1), (3, 14), (2, 18), (2, 22), (4, 27), (2, 64), (1, 147), (1, 178), (4, 194), (1, 243), (3, 306), (5, 472)])))) (.branch 20 (.branch 12 (.contra 18) (.pack [24, 194, 28, 2, 119, 14, 0])) (.branch 10 (.branch 15 (.contra 14) (.dual 4 [(4, 3), (2, 9), (4, 28), (1, 63), (3, 72), (1, 90), (4, 139), (2, 145)])) (.branch 24 (.branch 18 (.contra 27) (.branch 8 (.pack [5, 10, 90, 63, 205]) (.dual 2 [(2, 1), (2, 4), (1, 19), (1, 22), (1, 178)]))) (.dual 5 [(2, 0), (3, 1), (1, 3), (2, 4), (1, 19), (5, 28), (2, 88), (3, 117), (1, 147), (2, 178), (1, 283)])))))))) (.branch 24 (.branch 18 (.contra 27) (.branch 36 (.contra 33) (.branch 240 (.branch 40 (.contra 205) (.branch 90 (.contra 628) (.branch 15 (.pack [419, 164, 19, 147, 551, 252, 7, 92]) (.dual 4 [(4, 0), (3, 2), (3, 8), (1, 24), (1, 88), (4, 133), (1, 176), (3, 209), (1, 472)])))) (.branch 9 (.branch 8 (.contra 8) (.branch 6 (.contra 99) (.pack [242, 309, 11, 209, 348, 22]))) (.branch 8 (.pack [5, 10, 63, 176, 22, 110, 2]) (.dual 4 [(3, 0), (2, 2), (2, 24), (1, 46), (1, 65), (1, 104), (3, 169), (4, 209), (2, 317), (2, 361)])))))) (.branch 240 (.branch 15 (.branch 16 (.contra 19) (.branch 12 (.contra 147) (.branch 20 (.contra 164) (.branch 144 (.pack [60, 226, 162, 491, 252, 8, 325, 555]) (.dual 2 [(2, 8), (1, 20), (1, 46), (2, 65), (2, 291), (2, 555), (1, 601)]))))) (.branch 90 (.branch 40 (.contra 46) (.branch 144 (.contra 60) (.branch 36 (.contra 222) (.dual 9 [(7, 0), (4, 2), (7, 8), (2, 71), (2, 85), (1, 88), (1, 110), (8, 504), (9, 534), (5, 615)])))) (.branch 144 (.branch 40 (.contra 226) (.branch 16 (.pack [24, 23, 150, 404, 255, 466, 325]) (.branch 12 (.pack [133, 541, 1, 8, 17, 325]) (.dual 2 [(2, 0), (2, 2), (1, 8), (1, 121), (1, 404), (2, 605)])))) (.branch 12 (.branch 10 (.contra 133) (.branch 36 (.pack [112, 12, 17, 3, 24, 275]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 8), (2, 24), (2, 691)]))) (.branch 9 (.branch 8 (.contra 8) (.dual 2 [(2, 0), (1, 2), (1, 31), (1, 306), (1, 348), (1, 472), (1, 508), (1, 601)])) (.dual 4 [(4, 0), (3, 2), (2, 9), (1, 24), (1, 88), (2, 182), (2, 508), (2, 601)])))))) (.branch 9 (.branch 8 (.contra 8) (.branch 16 (.branch 20 (.contra 24) (.branch 5 (.contra 348) (.branch 45 (.contra 472) (.dual 2 [(2, 6), (2, 11), (2, 12), (1, 255), (1, 457), (1, 647)])))) (.branch 18 (.branch 6 (.contra 6) (.dual 10 [(4, 2), (8, 11), (4, 12), (2, 20), (1, 31), (10, 64), (6, 81), (1, 92), (5, 170), (5, 354), (2, 491), (8, 605)])) (.branch 5 (.dual 6 [(3, 0), (5, 2), (5, 11), (6, 12), (1, 46), (3, 71), (3, 92), (1, 306), (3, 325), (1, 354), (3, 457)]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 31), (2, 46), (2, 491)]))))) (.branch 20 (.branch 16 (.contra 24) (.branch 5 (.branch 4 (.contra 2) (.branch 12 (.pack [73, 541, 94, 250, 46, 112]) (.dual 2 [(1, 7), (1, 31), (1, 46), (1, 65), (1, 89), (1, 277), (1, 325), (1, 337), (1, 605)]))) (.branch 45 (.branch 36 (.contra 31) (.branch 90 (.pack [158, 46, 263, 110, 605]) (.dual 6 [(1, 0), (3, 1), (3, 3), (4, 9), (2, 65), (2, 560), (4, 605), (2, 694)]))) (.dual 4 [(2, 1), (3, 7), (4, 46), (1, 79), (2, 239), (1, 319), (2, 431), (2, 541)])))) (.branch 10 (.branch 40 (.branch 8 (.contra 9) (.branch 90 (.contra 46) (.branch 16 (.contra 140) (.dual 4 [(3, 0), (1, 1), (2, 76), (1, 82), (1, 170), (1, 393), (2, 491), (2, 512), (2, 691)])))) (.branch 90 (.branch 8 (.contra 110) (.branch 16 (.contra 504) (.dual 4 [(3, 0), (2, 17), (2, 76), (1, 137), (1, 271), (2, 316), (1, 325), (3, 491)]))) (.dual 10 [(8, 0), (1, 1), (2, 17), (1, 65), (2, 76), (2, 79), (5, 82), (8, 88), (2, 112), (2, 182), (4, 491), (6, 605)]))) (.branch 36 (.dual 4 [(1, 1), (2, 17), (2, 20), (2, 46), (2, 76), (2, 96), (1, 150), (2, 170), (2, 182), (2, 239), (1, 255), (2, 325)]) (.dual 2 [(1, 0), (1, 1), (1, 3), (1, 20), (1, 46), (2, 88), (1, 560), (1, 605)]))))))))) (.branch 24 (.branch 18 (.contra 27) (.branch 36 (.contra 33) (.branch 9 (.branch 8 (.contra 8) (.branch 6 (.contra 99) (.branch 30 (.branch 5 (.contra 356) (.branch 45 (.contra 484) (.dual 2 [(1, 22), (2, 25), (1, 46), (2, 121), (1, 127), (2, 242), (2, 309)]))) (.dual 4 [(4, 11), (3, 25), (1, 92), (1, 129), (4, 242), (4, 309), (1, 354), (1, 357), (2, 482), (3, 551), (1, 699)])))) (.branch 90 (.branch 40 (.contra 46) (.branch 15 (.contra 169) (.dual 7 [(5, 0), (1, 1), (6, 2), (5, 10), (7, 25), (5, 37), (7, 60), (2, 110), (1, 158), (1, 271), (2, 392), (2, 518)]))) (.branch 16 (.branch 48 (.contra 25) (.branch 144 (.contra 176) (.branch 10 (.branch 30 (.pack [139, 14, 145, 5, 72, 18]) (.dual 2 [(1, 0), (2, 2), (2, 10), (2, 19), (1, 104), (1, 247)])) (.dual 4 [(3, 0), (3, 2), (1, 4), (3, 10), (1, 18), (2, 19), (2, 22), (1, 63), (2, 178)])))) (.branch 8 (.branch 6 (.contra 5) (.branch 12 (.contra 10) (.dual 2 [(1, 2), (1, 9), (1, 22), (1, 50), (2, 63), (1, 90), (1, 119), (1, 167), (1, 404)]))) (.branch 15 (.branch 40 (.contra 22) (.dual 4 [(3, 0), (1, 1), (2, 2), (1, 3), (4, 14), (2, 50), (2, 94), (2, 167), (2, 551)])) (.branch 30 (.dual 4 [(2, 1), (4, 4), (2, 18), (1, 44), (2, 50), (2, 69), (3, 145), (2, 214), (1, 517)]) (.dual 2 [(1, 0), (2, 2), (2, 50), (1, 104), (1, 247)]))))))))) (.branch 30 (.branch 45 (.branch 18 (.contra 28) (.branch 90 (.contra 37) (.branch 36 (.branch 20 (.contra 31) (.branch 12 (.contra 160) (.dual 2 [(2, 0), (2, 8), (1, 14), (2, 76), (1, 170), (2, 183), (2, 214), (1, 523)]))) (.branch 144 (.branch 48 (.contra 50) (.branch 16 (.contra 179) (.branch 240 (.contra 214) (.dual 6 [(2, 0), (2, 1), (2, 2), (4, 4), (2, 8), (1, 9), (3, 14), (4, 18), (3, 117), (2, 243), (2, 306)])))) (.branch 9 (.pack [8, 100, 243, 310, 14, 482, 346]) (.branch 10 (.branch 15 (.contra 14) (.dual 2 [(1, 0), (1, 1), (1, 2), (1, 4), (2, 9), (1, 18), (2, 139)])) (.dual 4 [(1, 1), (4, 4), (2, 16), (1, 18), (2, 19), (2, 44), (3, 69), (2, 117)]))))))) (.branch 36 (.branch 8 (.branch 9 (.contra 8) (.branch 6 (.contra 96) (.branch 12 (.contra 112) (.branch 5 (.contra 342) (.branch 20 (.contra 443) (.dual 2 [(1, 9), (1, 23), (1, 41), (1, 44), (1, 68), (1, 139), (2, 239), (2, 424)])))))) (.branch 18 (.branch 12 (.contra 17) (.branch 10 (.pack [523, 143, 14, 4, 68, 506, 131, 183]) (.branch 48 (.pack [41, 183, 46, 4, 556, 68, 131]) (.dual 2 [(2, 4), (1, 19), (1, 23), (2, 46), (2, 68), (2, 131), (1, 162)])))) (.branch 16 (.branch 48 (.contra 183) (.branch 240 (.pack [575, 178, 19, 139, 4, 150, 131]) (.dual 2 [(2, 4), (1, 12), (2, 14), (2, 46), (2, 69), (1, 150), (1, 466)]))) (.branch 20 (.pack [18, 131, 69, 46, 4, 41, 14]) (.dual 4 [(2, 0), (2, 4), (4, 12), (1, 14), (2, 41), (2, 46), (2, 60), (2, 72), (1, 170), (1, 523), (2, 556)]))))) (.branch 10 (.branch 15 (.contra 14) (.branch 90 (.pack [46, 110, 11, 143, 72, 50, 18, 139]) (.branch 240 (.branch 16 (.contra 139) (.dual 2 [(1, 0), (1, 4), (2, 18), (1, 72), (2, 108), (2, 306), (2, 506)])) (.dual 8 [(3, 0), (3, 4), (2, 8), (6, 9), (7, 18), (4, 23), (4, 50), (5, 72), (1, 78), (1, 80), (1, 81), (2, 306), (3, 313)])))) (.branch 20 (.branch 12 (.contra 18) (.branch 48 (.branch 144 (.contra 50) (.dual 3 [(1, 0), (2, 2), (3, 8), (3, 20), (3, 44), (1, 69), (1, 276), (2, 400)])) (.dual 2 [(2, 0), (2, 2), (2, 8), (1, 19), (1, 23), (2, 46), (1, 162)]))) (.branch 144 (.branch 48 (.contra 50) (.dual 2 [(2, 1), (2, 4), (1, 8), (2, 23), (1, 46), (1, 60), (1, 117), (1, 451)])) (.dual 4 [(3, 1), (4, 4), (4, 8), (1, 16), (4, 20), (2, 44), (1, 67), (2, 178)])))))) (.branch 36 (.branch 48 (.branch 144 (.contra 41) (.branch 16 (.contra 183) (.branch 12 (.branch 9 (.contra 12) (.branch 18 (.contra 17) (.branch 8 (.contra 112) (.dual 2 [(1, 0), (1, 3), (1, 31), (2, 46), (1, 73), (1, 76), (2, 556)])))) (.branch 40 (.pack [44, 170, 46, 393, 8, 31, 68]) (.branch 20 (.branch 45 (.contra 31) (.dual 6 [(5, 0), (6, 2), (1, 6), (2, 8), (2, 11), (4, 20), (1, 64), (4, 108), (2, 556)])) (.dual 2 [(1, 6), (1, 11), (2, 76), (1, 102), (2, 239), (2, 556)])))))) (.branch 12 (.branch 9 (.contra 12) (.branch 18 (.contra 17) (.branch 8 (.contra 112) (.branch 45 (.branch 20 (.contra 31) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 46), (2, 150), (2, 359)])) (.dual 2 [(1, 3), (1, 46), (1, 60), (2, 73), (1, 82), (1, 101), (1, 150), (1, 170)]))))) (.branch 90 (.branch 40 (.contra 46) (.branch 10 (.branch 9 (.contra 11) (.branch 8 (.contra 110) (.dual 2 [(1, 0), (2, 2), (1, 7), (1, 23), (1, 60), (1, 137), (1, 245), (1, 497)]))) (.dual 2 [(2, 0), (1, 2), (2, 8), (1, 19), (1, 20), (1, 23), (1, 31), (1, 60), (1, 76)]))) (.branch 6 (.branch 8 (.contra 96) (.dual 4 [(4, 0), (2, 2), (2, 6), (1, 7), (2, 19), (2, 31), (2, 79), (1, 170), (2, 322), (3, 393), (2, 466)])) (.branch 9 (.branch 8 (.contra 8) (.dual 4 [(2, 2), (1, 19), (2, 31), (4, 64), (1, 76), (2, 121), (3, 170), (1, 306), (1, 346), (2, 466)])) (.dual 2 [(1, 2), (2, 23), (1, 31), (1, 76), (2, 170), (2, 239)])))))) (.branch 144 (.branch 48 (.contra 50) (.branch 90 (.branch 40 (.contra 46) (.branch 240 (.contra 60) (.dual 2 [(1, 0), (1, 2), (1, 8), (1, 11), (2, 20), (1, 85), (1, 110), (1, 150), (1, 158), (1, 255)]))) (.branch 240 (.branch 40 (.contra 226) (.dual 2 [(1, 0), (1, 2), (1, 8), (1, 121), (1, 150), (2, 162), (1, 255), (1, 322), (1, 404), (1, 538)])) (.branch 9 (.branch 8 (.contra 8) (.dual 4 [(1, 0), (2, 2), (3, 6), (1, 64), (2, 65), (2, 92), (4, 150), (2, 306), (2, 482)])) (.dual 4 [(3, 0), (1, 1), (2, 2), (1, 3), (4, 9), (4, 23), (2, 94)]))))) (.branch 90 (.branch 40 (.contra 46) (.branch 10 (.branch 9 (.contra 11) (.branch 8 (.contra 110) (.dual 2 [(1, 2), (1, 3), (1, 16), (1, 19), (1, 85), (1, 137), (2, 245), (1, 619)]))) (.branch 20 (.pack [619, 20, 8, 158, 2, 0]) (.dual 2 [(1, 1), (2, 8), (1, 16), (2, 20), (1, 67), (2, 85)])))) (.branch 9 (.branch 8 (.contra 8) (.branch 5 (.branch 20 (.pack [354, 2, 6, 699, 92, 73]) (.dual 2 [(1, 0), (1, 6), (1, 16), (1, 44), (1, 81), (2, 92), (1, 244), (1, 306)])) (.dual 2 [(1, 0), (1, 6), (1, 16), (1, 19), (1, 65), (1, 81), (1, 306), (1, 482), (1, 702)]))) (.branch 12 (.branch 4 (.branch 3 (.contra 1) (.branch 6 (.contra 3) (.dual 4 [(2, 2), (2, 16), (1, 19), (2, 44), (3, 82), (1, 315), (2, 690), (2, 696)]))) (.branch 5 (.dual 2 [(1, 0), (1, 7), (1, 9), (2, 16), (1, 73), (1, 94), (1, 691), (1, 690)]) (.dual 8 [(3, 0), (2, 9), (4, 16), (4, 19), (2, 65), (4, 108), (4, 695), (2, 692), (1, 693), (1, 694)]))) (.branch 16 (.branch 15 (.branch 240 (.contra 19) (.dual 4 [(1, 0), (2, 2), (2, 9), (2, 65), (2, 78), (2, 688), (1, 693), (1, 694)])) (.dual 2 [(2, 0), (2, 2), (1, 9), (1, 44), (1, 108)])) (.dual 2 [(2, 0), (2, 2), (1, 9), (1, 44), (1, 108)]))))))))))

theorem cert_M720_d360_out_in_out_out_out_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 80, 90, 144, 240] [72] (some 11) cert_M720_d360_out_in_out_out_out = true := by
  decide

theorem count_cert_M720_d360_out_in_out_out_out (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([72] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 80, 90, 144, 240] ≤ 11 := by
  have hU : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 80, 90, 144, 240] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d360_out_in_out_out_out [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 80, 90, 144, 240] [72] (some 11) hU hA cert_M720_d360_out_in_out_out_out_ok

theorem count_cert_M720_d360_out_in_out_out (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([72] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 144, 240] ≤ 11 := by
  have hnd : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 144, 240] : List Nat).Nodup := by decide
  have hxU : 60 ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 144, 240] : List Nat) := by decide
  have hfilt : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 144, 240] : List Nat).filter (fun y => y != 60) = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 80, 90, 144, 240] := by decide
  apply branch_combine S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 144, 240] 60 11 hnd hxU (by decide)
  · intro hxS
    rw [hfilt]
    apply count_cert_M720_d360_out_in_out_out_in S huff
    intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
    · exact hxS
    · exact hA a ha'
  · intro _hxNot
    rw [hfilt]
    exact count_cert_M720_d360_out_in_out_out_out S huff hA

theorem count_cert_M720_d360_out_in_out (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([72] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240] ≤ 11 := by
  have hnd : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240] : List Nat).Nodup := by decide
  have hxU : 120 ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240] : List Nat) := by decide
  have hfilt : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240] : List Nat).filter (fun y => y != 120) = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 144, 240] := by decide
  apply branch_combine S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240] 120 11 hnd hxU (by decide)
  · intro hxS
    rw [hfilt]
    apply count_cert_M720_d360_out_in_out_in S huff
    intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
    · exact hxS
    · exact hA a ha'
  · intro _hxNot
    rw [hfilt]
    exact count_cert_M720_d360_out_in_out_out S huff hA

theorem count_cert_M720_d360_out_in (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([72] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240, 360] ≤ 11 := by
  have hnd : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240, 360] : List Nat).Nodup := by decide
  have hxU : 360 ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240, 360] : List Nat) := by decide
  have hfilt : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240, 360] : List Nat).filter (fun y => y != 360) = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240] := by decide
  apply branch_combine S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240, 360] 360 11 hnd hxU (by decide)
  · intro hxS
    rw [hfilt]
    apply count_cert_M720_d360_out_in_in S huff
    intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
    · exact hxS
    · exact hA a ha'
  · intro _hxNot
    rw [hfilt]
    exact count_cert_M720_d360_out_in_out S huff hA

def cert_M720_d360_out_out_in_in : IndexedCert :=
  (.branch 18 (.contra 28) (.branch 90 (.contra 37) (.branch 120 (.branch 24 (.contra 32) (.branch 40 (.contra 36) (.branch 360 (.contra 213) (.branch 240 (.branch 80 (.contra 57) (.branch 144 (.contra 214) (.branch 48 (.contra 215) (.branch 60 (.pack [572, 30, 95, 524, 15, 75, 243]) (.dual 2 [(2, 4), (2, 14), (1, 31), (1, 173), (2, 238), (2, 310), (1, 579)]))))) (.branch 48 (.branch 80 (.contra 38) (.branch 16 (.contra 180) (.branch 20 (.pack [198, 31, 18, 30, 95, 69, 14]) (.dual 2 [(2, 14), (1, 41), (2, 75), (2, 95), (1, 160), (2, 243), (1, 544)])))) (.branch 20 (.branch 12 (.contra 18) (.branch 60 (.contra 30) (.pack [31, 14, 616, 2, 95, 243]))) (.branch 12 (.branch 8 (.contra 111) (.branch 36 (.contra 160) (.dual 4 [(3, 1), (4, 4), (2, 13), (2, 14), (2, 15), (2, 151), (2, 179), (1, 243), (1, 310), (2, 449)]))) (.dual 2 [(2, 14), (2, 75), (2, 100), (1, 179), (1, 182), (1, 223), (2, 238)])))))))) (.branch 80 (.branch 48 (.contra 38) (.branch 240 (.branch 60 (.contra 53) (.branch 20 (.contra 194) (.branch 144 (.contra 214) (.branch 15 (.pack [555, 147, 14, 19, 291, 421, 92, 22]) (.branch 16 (.pack [182, 570, 178, 139, 100, 283, 10]) (.dual 2 [(1, 0), (2, 9), (1, 100), (2, 160), (1, 243), (2, 283), (2, 624)])))))) (.branch 60 (.branch 20 (.contra 30) (.branch 16 (.contra 181) (.branch 15 (.branch 10 (.contra 14) (.branch 12 (.contra 15) (.branch 36 (.contra 171) (.dual 2 [(1, 4), (1, 22), (2, 66), (1, 92), (1, 100), (1, 209), (2, 421), (1, 560)])))) (.branch 24 (.pack [209, 34, 207, 75, 100, 13, 444]) (.dual 2 [(1, 0), (2, 75), (1, 100), (2, 113), (2, 229), (1, 243), (2, 524)]))))) (.branch 5 (.branch 6 (.contra 4) (.branch 36 (.pack [76, 31, 160, 182, 14, 209, 343, 71]) (.dual 4 [(1, 1), (2, 2), (4, 14), (2, 18), (4, 43), (3, 71), (4, 88), (4, 209), (1, 310)]))) (.branch 360 (.branch 40 (.contra 43) (.branch 144 (.contra 229) (.dual 2 [(1, 3), (1, 18), (1, 80), (2, 182), (2, 243), (2, 421), (2, 516)]))) (.branch 36 (.pack [182, 31, 160, 100, 265, 14, 209]) (.dual 2 [(2, 0), (1, 9), (1, 14), (2, 24), (1, 117), (2, 209), (2, 310)]))))))) (.branch 60 (.branch 20 (.contra 30) (.branch 15 (.branch 10 (.contra 14) (.branch 12 (.contra 15) (.branch 36 (.contra 171) (.dual 2 [(1, 0), (2, 22), (2, 49), (2, 75), (1, 100), (2, 179), (1, 243), (2, 421)])))) (.branch 240 (.branch 48 (.contra 49) (.branch 144 (.contra 214) (.branch 16 (.pack [570, 149, 178, 139, 175, 254, 100]) (.dual 2 [(1, 13), (2, 75), (2, 100), (1, 160), (2, 207), (2, 240), (1, 524)])))) (.branch 12 (.branch 10 (.contra 13) (.branch 36 (.contra 160) (.dual 2 [(1, 3), (1, 16), (2, 34), (1, 100), (1, 179), (2, 274), (1, 310), (2, 412), (1, 544)]))) (.branch 24 (.pack [207, 34, 75, 179, 5, 524, 243]) (.dual 4 [(1, 0), (1, 9), (2, 41), (1, 43), (4, 75), (2, 97), (1, 100), (1, 107), (2, 179), (3, 243), (2, 524), (2, 590)])))))) (.branch 5 (.branch 6 (.contra 4) (.branch 20 (.branch 4 (.contra 2) (.branch 12 (.contra 18) (.branch 36 (.contra 31) (.dual 2 [(2, 14), (2, 25), (1, 43), (2, 71), (1, 89), (2, 214), (1, 334)])))) (.branch 15 (.branch 10 (.contra 14) (.branch 9 (.contra 92) (.branch 36 (.branch 4 (.contra 76) (.pack [160, 22, 41, 19, 421])) (.dual 2 [(2, 1), (1, 19), (2, 22), (1, 179), (1, 214), (2, 421)])))) (.branch 36 (.branch 4 (.contra 76) (.branch 12 (.contra 160) (.dual 1 [(1, 39), (1, 41), (1, 90), (1, 139), (1, 243)]))) (.dual 2 [(1, 16), (2, 43), (1, 72), (2, 90), (1, 139), (1, 214), (1, 243), (1, 287), (1, 310)]))))) (.branch 240 (.branch 144 (.contra 214) (.branch 10 (.branch 15 (.contra 14) (.branch 16 (.contra 139) (.dual 2 [(2, 18), (1, 43), (2, 108), (1, 145), (2, 243), (2, 304), (1, 516)]))) (.branch 360 (.branch 40 (.contra 43) (.branch 16 (.contra 570) (.dual 4 [(1, 3), (2, 10), (3, 69), (3, 100), (1, 160), (2, 166), (3, 219), (1, 243), (2, 421), (1, 612)]))) (.dual 2 [(2, 5), (2, 19), (1, 31), (2, 44), (1, 69), (1, 160), (1, 243), (1, 310)])))) (.branch 12 (.pack [18, 160, 179, 3, 43, 10, 14, 243]) (.branch 24 (.dual 4 [(2, 25), (3, 31), (1, 41), (4, 63), (4, 100), (4, 145), (4, 166), (2, 179), (1, 198)]) (.dual 2 [(1, 14), (1, 31), (1, 41), (1, 43), (1, 67), (1, 69), (2, 100), (1, 107), (1, 117), (1, 179)]))))))))))

theorem cert_M720_d360_out_out_in_in_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [30, 45] (some 10) cert_M720_d360_out_out_in_in = true := by
  decide

theorem count_cert_M720_d360_out_out_in_in (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([30, 45] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] ≤ 10 := by
  have hU : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d360_out_out_in_in [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [30, 45] (some 10) hU hA cert_M720_d360_out_out_in_in_ok

def cert_M720_d360_out_out_in_out_in : IndexedCert :=
  (.branch 15 (.branch 12 (.contra 15) (.branch 20 (.contra 21) (.branch 36 (.contra 171) (.branch 24 (.branch 40 (.contra 22) (.branch 8 (.contra 116) (.branch 360 (.contra 166) (.branch 120 (.contra 168) (.dual 2 [(1, 19), (2, 20), (1, 25), (1, 53), (2, 65), (2, 77), (2, 92), (1, 209), (1, 562)]))))) (.branch 10 (.branch 6 (.contra 7) (.branch 90 (.contra 137) (.branch 48 (.pack [49, 562, 138, 141, 65, 307, 107, 45]) (.branch 120 (.pack [109, 45, 487, 65, 307, 488, 503]) (.dual 2 [(1, 9), (2, 23), (1, 43), (2, 53), (2, 65), (2, 92), (1, 107), (2, 307)]))))) (.branch 48 (.branch 240 (.contra 49) (.branch 144 (.contra 562) (.branch 40 (.pack [43, 184, 45, 66, 429, 20, 92]) (.dual 2 [(2, 20), (2, 51), (1, 66), (1, 77), (2, 92), (1, 372), (1, 590), (1, 679)])))) (.branch 40 (.branch 360 (.contra 43) (.pack [45, 66, 560, 19, 20, 97, 92])) (.branch 18 (.branch 90 (.contra 20) (.dual 4 [(3, 0), (4, 23), (4, 53), (1, 66), (1, 77), (2, 87), (2, 92), (2, 114), (2, 161), (2, 311)])) (.branch 5 (.pack [92, 288, 87, 19, 0, 229]) (.branch 80 (.branch 240 (.contra 53) (.dual 2 [(1, 0), (1, 66), (1, 77), (2, 229), (2, 594)])) (.dual 2 [(2, 19), (1, 59), (2, 66), (1, 372), (1, 375)]))))))))))) (.branch 360 (.branch 40 (.contra 43) (.branch 24 (.contra 207) (.branch 48 (.branch 240 (.contra 49) (.branch 16 (.contra 590) (.branch 20 (.pack [31, 198, 200, 613, 199, 103, 412, 2, 64]) (.branch 18 (.branch 80 (.contra 191) (.branch 90 (.pack [233, 42, 155, 59, 105, 260, 102]) (.branch 12 (.pack [154, 412, 17, 13, 532, 6, 1]) (.dual 2 [(2, 6), (1, 41), (1, 144), (2, 330), (1, 514), (2, 636)])))) (.branch 120 (.branch 80 (.contra 51) (.branch 90 (.contra 59) (.pack [220, 107, 446, 637, 0]))) (.dual 4 [(3, 0), (1, 13), (1, 41), (3, 42), (1, 71), (1, 107), (2, 229), (1, 233), (1, 249), (2, 289), (2, 307), (3, 412)])))))) (.branch 90 (.branch 36 (.contra 42) (.branch 120 (.contra 59) (.branch 20 (.contra 199) (.dual 2 [(2, 0), (1, 11), (2, 60), (1, 105), (1, 107), (2, 155), (2, 288), (2, 594)])))) (.branch 120 (.branch 36 (.contra 220) (.branch 20 (.contra 613) (.branch 10 (.branch 12 (.contra 13) (.pack [107, 120, 229, 637, 384, 244])) (.dual 4 [(2, 0), (2, 23), (3, 53), (1, 62), (2, 64), (1, 229), (2, 372), (2, 412), (2, 446), (4, 637)])))) (.branch 240 (.branch 80 (.contra 53) (.branch 144 (.contra 62) (.dual 4 [(4, 0), (1, 13), (2, 31), (2, 76), (1, 107), (4, 172), (2, 307), (2, 355), (3, 412)]))) (.branch 36 (.branch 20 (.contra 31) (.dual 6 [(5, 0), (5, 12), (3, 23), (1, 64), (6, 76), (4, 107), (2, 144), (3, 182), (3, 229), (1, 372), (1, 412)])) (.dual 8 [(5, 0), (6, 2), (3, 6), (2, 13), (4, 23), (2, 24), (1, 64), (2, 71), (2, 107), (4, 229), (2, 307), (6, 412), (2, 496)])))))))) (.branch 80 (.branch 240 (.contra 53) (.branch 48 (.branch 120 (.contra 51) (.branch 18 (.contra 191) (.branch 20 (.contra 200) (.branch 16 (.pack [592, 182, 594, 16, 141, 25, 184, 78, 88]) (.branch 5 (.branch 6 (.contra 86) (.branch 4 (.contra 289) (.dual 2 [(1, 9), (1, 13), (2, 42), (2, 71), (1, 113), (2, 209)]))) (.branch 12 (.branch 10 (.contra 13) (.pack [547, 1, 125, 34, 414])) (.dual 2 [(1, 0), (1, 34), (2, 42), (1, 209), (1, 240), (2, 307), (1, 374)]))))))) (.branch 120 (.branch 40 (.contra 45) (.branch 90 (.branch 36 (.contra 42) (.branch 20 (.contra 199) (.branch 24 (.contra 210) (.branch 16 (.contra 594) (.dual 3 [(2, 0), (1, 11), (1, 64), (2, 109), (1, 125), (2, 155), (3, 288), (1, 374)]))))) (.branch 16 (.pack [503, 24, 182, 177, 151, 295, 23, 88]) (.branch 20 (.branch 24 (.contra 29) (.branch 36 (.contra 31) (.branch 144 (.contra 616) (.dual 4 [(1, 0), (2, 1), (2, 2), (3, 6), (2, 13), (1, 64), (2, 109), (2, 336)])))) (.branch 12 (.branch 10 (.contra 13) (.dual 2 [(2, 3), (2, 10), (1, 17), (2, 71), (1, 223), (1, 535)])) (.dual 2 [(1, 0), (1, 6), (1, 64), (2, 74), (2, 109), (2, 223)])))))) (.branch 90 (.branch 36 (.contra 42) (.branch 20 (.contra 199) (.branch 16 (.contra 594) (.dual 2 [(1, 0), (2, 11), (1, 97), (2, 155), (2, 209), (1, 240), (2, 288)])))) (.branch 36 (.branch 20 (.contra 31) (.branch 16 (.contra 182) (.dual 2 [(2, 0), (1, 9), (2, 12), (2, 76), (1, 144), (2, 209), (1, 439)]))) (.branch 24 (.branch 40 (.contra 34) (.branch 144 (.contra 209) (.dual 4 [(1, 0), (2, 2), (1, 5), (2, 6), (2, 13), (2, 24), (3, 63), (2, 307), (2, 361)]))) (.branch 8 (.branch 40 (.pack [9, 97, 113, 240, 24, 332]) (.dual 6 [(1, 0), (2, 1), (2, 2), (1, 6), (4, 13), (4, 24), (3, 64), (2, 88), (2, 307), (2, 332), (4, 374)])) (.dual 4 [(3, 0), (4, 2), (1, 6), (4, 13), (2, 23), (1, 64), (2, 469)])))))))) (.branch 90 (.branch 36 (.contra 42) (.branch 20 (.contra 199) (.branch 10 (.branch 9 (.contra 11) (.branch 12 (.contra 13) (.dual 2 [(1, 0), (2, 34), (2, 60), (1, 102), (2, 109), (2, 141), (1, 245), (2, 288)]))) (.branch 18 (.branch 12 (.contra 155) (.dual 2 [(2, 23), (2, 45), (2, 49), (2, 64), (1, 85), (1, 288), (1, 299), (2, 436)])) (.branch 24 (.pack [34, 210, 125, 60, 5, 288, 25]) (.dual 2 [(1, 0), (2, 60), (1, 97), (2, 125), (1, 240), (2, 288), (2, 593)])))))) (.branch 40 (.branch 24 (.contra 34) (.branch 120 (.contra 45) (.branch 48 (.branch 240 (.contra 44) (.branch 16 (.contra 184) (.branch 36 (.pack [41, 31, 9, 12, 76, 0]) (.dual 2 [(1, 0), (1, 2), (1, 6), (1, 9), (1, 13), (1, 64), (1, 113), (1, 198), (1, 287)])))) (.branch 12 (.branch 10 (.contra 13) (.branch 8 (.contra 113) (.dual 2 [(2, 3), (1, 17), (1, 31), (1, 71), (1, 73), (1, 149), (1, 469), (1, 533)]))) (.branch 36 (.branch 20 (.contra 31) (.dual 2 [(2, 0), (1, 9), (2, 76), (1, 144), (1, 221), (1, 439), (1, 465), (1, 469)])) (.dual 3 [(2, 0), (2, 2), (1, 6), (2, 9), (2, 23), (1, 240), (1, 307), (1, 346), (1, 614)])))))) (.branch 240 (.branch 48 (.contra 49) (.branch 12 (.branch 10 (.contra 13) (.branch 16 (.contra 149) (.branch 144 (.pack [221, 447, 538, 533, 3, 626]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 10), (2, 17), (2, 355)])))) (.branch 16 (.branch 24 (.contra 175) (.dual 2 [(2, 23), (1, 31), (1, 173), (2, 244), (2, 293), (1, 328), (1, 346), (1, 465)])) (.branch 36 (.branch 20 (.contra 31) (.branch 144 (.contra 221) (.dual 4 [(1, 0), (2, 5), (1, 6), (3, 64), (4, 76), (2, 109), (2, 520)]))) (.branch 20 (.pack [614, 2, 29, 103, 64]) (.dual 8 [(1, 0), (1, 5), (3, 63), (4, 64), (2, 74), (4, 109), (4, 307), (6, 322), (2, 626)])))))) (.branch 36 (.branch 20 (.contra 31) (.branch 18 (.branch 12 (.contra 17) (.branch 10 (.contra 144) (.dual 4 [(1, 0), (3, 6), (2, 23), (2, 41), (1, 64), (4, 76), (4, 118), (2, 681)]))) (.dual 4 [(3, 0), (1, 5), (4, 12), (2, 25), (2, 41), (1, 63), (4, 76), (2, 109), (2, 498)]))) (.branch 12 (.branch 10 (.contra 13) (.branch 4 (.pack [3, 1, 10, 16, 2, 81]) (.dual 2 [(2, 0), (2, 10), (1, 16), (1, 23), (1, 154), (2, 355)]))) (.branch 48 (.branch 16 (.branch 24 (.contra 25) (.branch 10 (.contra 141) (.dual 2 [(1, 0), (2, 23), (1, 67), (1, 78), (2, 355)]))) (.dual 12 [(5, 0), (3, 2), (6, 5), (1, 6), (6, 29), (7, 64), (6, 109), (1, 198), (7, 287), (2, 307), (2, 355), (4, 514)])) (.dual 4 [(2, 0), (2, 2), (1, 5), (4, 23), (2, 29), (1, 63), (1, 71), (2, 109), (1, 249), (2, 307)]))))))))))

theorem cert_M720_d360_out_out_in_out_in_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 80, 90, 120, 144, 240, 360] [60, 45] (some 10) cert_M720_d360_out_out_in_out_in = true := by
  decide

theorem count_cert_M720_d360_out_out_in_out_in (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([60, 45] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 80, 90, 120, 144, 240, 360] ≤ 10 := by
  have hU : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 80, 90, 120, 144, 240, 360] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d360_out_out_in_out_in [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 80, 90, 120, 144, 240, 360] [60, 45] (some 10) hU hA cert_M720_d360_out_out_in_out_in_ok

def cert_M720_d360_out_out_in_out_out : IndexedCert :=
  (.branch 80 (.branch 48 (.branch 120 (.contra 51) (.branch 18 (.contra 191) (.branch 240 (.branch 40 (.contra 44) (.branch 20 (.pack [159, 31, 198, 615, 164, 612, 24, 303, 108, 698]) (.branch 15 (.pack [147, 563, 138, 167, 555, 19, 291, 92, 62]) (.branch 16 (.pack [16, 500, 25, 182, 592, 67, 383, 88]) (.branch 144 (.pack [41, 209, 60, 62, 287, 133, 374]) (.dual 4 [(3, 1), (1, 71), (1, 76), (2, 86), (4, 108), (3, 222), (2, 383), (1, 448), (4, 624)])))))) (.branch 16 (.branch 12 (.contra 16) (.branch 20 (.contra 24) (.branch 24 (.contra 25) (.branch 36 (.contra 182) (.pack [592, 67, 383, 496, 88, 563]))))) (.branch 20 (.branch 36 (.contra 31) (.branch 12 (.contra 159) (.branch 144 (.contra 198) (.dual 6 [(4, 0), (5, 2), (3, 11), (6, 43), (1, 71), (3, 138), (1, 264), (2, 383), (6, 442), (3, 563)])))) (.branch 15 (.branch 10 (.contra 138) (.branch 90 (.contra 563) (.dual 2 [(2, 1), (2, 41), (1, 86), (1, 92), (2, 166), (1, 383), (2, 429)]))) (.branch 5 (.branch 6 (.contra 86) (.dual 2 [(1, 11), (2, 43), (1, 71), (1, 271), (2, 287), (2, 341), (2, 547)])) (.branch 360 (.branch 40 (.contra 43) (.branch 144 (.contra 229) (.dual 1 [(1, 1), (1, 107), (1, 202), (1, 383)]))) (.dual 3 [(1, 0), (1, 1), (2, 9), (1, 11), (1, 41), (1, 63), (2, 209), (2, 383), (2, 547)]))))))))) (.branch 120 (.branch 240 (.contra 57) (.branch 40 (.branch 360 (.contra 43) (.branch 18 (.contra 189) (.branch 24 (.pack [209, 177, 210, 29, 22, 104, 545, 74, 63]) (.branch 15 (.branch 10 (.contra 136) (.branch 144 (.contra 560) (.branch 90 (.contra 561) (.dual 2 [(1, 0), (1, 87), (1, 92), (2, 157), (1, 182), (1, 256), (1, 381), (1, 426)])))) (.branch 20 (.pack [616, 24, 31, 157, 9, 262, 381]) (.branch 16 (.pack [140, 586, 151, 182, 256, 470, 84]) (.dual 3 [(2, 1), (2, 9), (1, 11), (1, 71), (1, 84), (1, 85), (3, 223), (1, 381), (1, 415)]))))))) (.branch 24 (.branch 20 (.contra 29) (.branch 16 (.contra 177) (.branch 144 (.contra 209) (.branch 90 (.contra 210) (.dual 2 [(1, 0), (1, 6), (2, 10), (1, 64), (2, 74), (2, 166), (2, 520)]))))) (.branch 5 (.branch 8 (.branch 3 (.contra 70) (.branch 15 (.contra 87) (.branch 16 (.contra 88) (.dual 2 [(1, 2), (1, 11), (1, 31), (1, 76), (1, 107), (1, 248), (1, 321), (1, 333), (2, 414), (1, 663)])))) (.branch 36 (.branch 20 (.contra 31) (.branch 4 (.contra 76) (.branch 16 (.contra 182) (.branch 144 (.contra 223) (.dual 2 [(2, 17), (1, 59), (1, 65), (1, 71), (1, 85), (1, 92), (1, 321)]))))) (.branch 360 (.branch 90 (.contra 59) (.branch 144 (.contra 229) (.branch 6 (.contra 321) (.pack [24, 161, 120, 1])))) (.branch 12 (.branch 16 (.contra 151) (.dual 6 [(1, 1), (1, 2), (2, 11), (5, 73), (4, 82), (4, 85), (2, 92), (2, 249), (6, 535)])) (.dual 4 [(2, 0), (4, 2), (1, 6), (3, 20), (2, 71), (1, 85), (1, 92), (4, 498)]))))) (.branch 360 (.branch 90 (.contra 59) (.branch 144 (.contra 229) (.branch 16 (.pack [24, 151, 182, 496, 295, 161]) (.dual 2 [(2, 0), (1, 31), (1, 81), (1, 107), (1, 120), (1, 161), (1, 426), (1, 537)])))) (.branch 12 (.branch 16 (.contra 151) (.dual 10 [(8, 0), (2, 1), (1, 3), (1, 7), (8, 17), (2, 31), (7, 82), (2, 115), (4, 158), (6, 415), (8, 449), (2, 535), (2, 665)])) (.branch 20 (.pack [616, 24, 31, 115, 0, 11]) (.branch 36 (.pack [223, 182, 426, 0, 11]) (.dual 3 [(1, 6), (2, 11), (1, 20), (1, 23), (1, 65), (2, 256), (2, 374)]))))))))) (.branch 240 (.branch 15 (.branch 16 (.contra 19) (.branch 12 (.contra 147) (.branch 20 (.contra 164) (.branch 36 (.contra 555) (.dual 2 [(1, 0), (2, 20), (2, 43), (2, 92), (1, 252), (1, 291), (2, 419), (2, 488)]))))) (.branch 90 (.branch 144 (.contra 60) (.branch 36 (.contra 222) (.branch 20 (.contra 615) (.branch 10 (.pack [133, 497, 11, 271, 107, 102, 205]) (.branch 9 (.branch 12 (.contra 448) (.dual 2 [(1, 0), (1, 6), (1, 64), (2, 105), (2, 205), (2, 346)])) (.dual 2 [(1, 0), (1, 43), (1, 63), (1, 85), (1, 88), (2, 534), (1, 585), (1, 624)])))))) (.branch 360 (.branch 40 (.contra 43) (.branch 144 (.contra 62) (.branch 24 (.contra 624) (.branch 16 (.pack [496, 172, 24, 182, 88, 0]) (.dual 4 [(1, 0), (2, 2), (2, 3), (1, 6), (2, 17), (2, 31), (1, 64), (2, 71), (4, 107)]))))) (.branch 12 (.branch 10 (.contra 133) (.branch 8 (.branch 24 (.contra 10) (.branch 40 (.contra 410) (.branch 144 (.contra 414) (.pack [3, 24, 17, 71])))) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 17), (2, 205), (2, 346), (2, 538)]))) (.branch 16 (.branch 20 (.contra 24) (.branch 36 (.contra 182) (.dual 2 [(1, 0), (1, 6), (1, 23), (2, 88), (1, 129), (1, 140), (1, 205), (1, 244)]))) (.branch 24 (.branch 40 (.contra 205) (.branch 144 (.contra 209) (.dual 2 [(1, 2), (1, 6), (2, 63), (1, 76), (1, 387), (1, 508)]))) (.dual 6 [(2, 0), (3, 2), (2, 9), (3, 31), (4, 64), (3, 76), (2, 121), (2, 370), (2, 374), (2, 512)]))))))) (.branch 360 (.branch 40 (.contra 43) (.branch 144 (.contra 229) (.branch 90 (.branch 24 (.branch 15 (.contra 166) (.branch 18 (.contra 185) (.branch 36 (.contra 202) (.dual 2 [(1, 0), (1, 1), (1, 2), (1, 105), (1, 158), (1, 340), (1, 377), (2, 496)])))) (.branch 5 (.branch 6 (.contra 85) (.dual 2 [(1, 20), (1, 71), (2, 76), (2, 88), (1, 137), (2, 158), (1, 271), (1, 351)])) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 20), (2, 31), (2, 105), (2, 496)]))) (.branch 36 (.pack [182, 31, 107, 12, 76, 166, 0]) (.branch 24 (.branch 15 (.contra 166) (.dual 6 [(1, 0), (4, 2), (2, 3), (2, 5), (4, 10), (2, 24), (4, 64), (1, 71), (2, 142), (1, 249), (4, 496)])) (.dual 132 [(44, 0), (88, 1), (36, 2), (11, 3), (84, 6), (60, 24), (12, 88), (48, 92), (36, 94), (72, 107), (48, 114), (60, 496)])))))) (.branch 5 (.branch 20 (.branch 4 (.contra 2) (.branch 16 (.contra 24) (.branch 36 (.contra 31) (.branch 90 (.pack [85, 158, 71, 209, 20, 89]) (.dual 2 [(2, 6), (1, 9), (1, 65), (1, 73), (1, 89), (1, 94), (2, 209)]))))) (.branch 9 (.branch 3 (.contra 71) (.branch 15 (.contra 92) (.dual 6 [(3, 11), (2, 12), (4, 76), (2, 81), (3, 88), (3, 140), (3, 209), (6, 249), (1, 332), (3, 351), (3, 357), (2, 414)]))) (.branch 8 (.branch 16 (.contra 88) (.dual 2 [(1, 0), (1, 9), (2, 10), (1, 65), (2, 76), (1, 85), (2, 332), (1, 428)])) (.dual 8 [(5, 0), (3, 1), (1, 3), (2, 17), (6, 20), (4, 76), (2, 85), (8, 140), (8, 209), (2, 359)])))) (.branch 10 (.branch 15 (.branch 6 (.contra 7) (.branch 90 (.contra 137) (.dual 2 [(1, 9), (1, 24), (1, 31), (1, 65), (2, 82), (1, 182), (1, 209), (1, 280), (1, 560), (1, 678)]))) (.branch 40 (.pack [140, 9, 31, 11, 104, 512, 1]) (.branch 36 (.pack [182, 31, 11, 209, 17, 0]) (.dual 6 [(6, 3), (5, 11), (2, 23), (4, 24), (4, 63), (1, 64), (2, 209), (1, 245), (2, 431)])))) (.branch 144 (.branch 24 (.contra 209) (.branch 18 (.branch 16 (.contra 23) (.dual 2 [(1, 3), (1, 20), (1, 31), (2, 64), (1, 79), (1, 414), (1, 431), (1, 560), (1, 602)])) (.dual 2 [(1, 0), (1, 1), (1, 31), (1, 182), (1, 312), (1, 374), (1, 414), (1, 470), (1, 560)]))) (.branch 36 (.branch 20 (.contra 31) (.branch 16 (.contra 182) (.dual 4 [(1, 0), (4, 12), (2, 22), (2, 63), (1, 68), (3, 79), (2, 428)]))) (.dual 10 [(7, 0), (3, 5), (2, 20), (4, 22), (8, 24), (3, 63), (8, 81), (2, 158), (4, 428), (2, 470)]))))))))) (.branch 360 (.branch 40 (.contra 43) (.branch 90 (.branch 120 (.contra 59) (.branch 18 (.branch 15 (.contra 20) (.branch 24 (.contra 185) (.branch 12 (.branch 36 (.contra 17) (.branch 20 (.contra 158) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 107), (2, 154), (2, 172), (2, 351)]))) (.branch 144 (.branch 16 (.contra 23) (.branch 240 (.contra 60) (.branch 48 (.contra 233) (.dual 2 [(1, 2), (1, 31), (1, 79), (1, 85), (2, 105), (2, 245)])))) (.branch 9 (.pack [105, 11, 6, 351, 64, 172, 31]) (.dual 2 [(1, 31), (1, 67), (2, 85), (2, 107), (1, 172), (1, 219), (1, 263)])))))) (.branch 5 (.branch 6 (.contra 85) (.branch 20 (.pack [2, 334, 158, 31, 11, 166, 60, 276]) (.branch 9 (.pack [105, 71, 11, 92, 76, 60, 16]) (.dual 4 [(1, 1), (3, 16), (1, 19), (3, 60), (3, 76), (2, 137), (1, 166), (1, 233), (2, 271), (3, 340), (1, 666)])))) (.branch 10 (.branch 9 (.contra 11) (.branch 8 (.contra 107) (.branch 15 (.contra 137) (.dual 1 [(1, 0), (1, 158), (1, 202), (1, 233), (1, 497)])))) (.branch 24 (.branch 15 (.contra 166) (.branch 36 (.contra 202) (.dual 2 [(1, 1), (1, 5), (2, 25), (2, 60), (1, 105), (1, 158), (1, 263), (1, 377)]))) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 19), (2, 31), (2, 105), (2, 233)])))))) (.branch 15 (.branch 24 (.contra 166) (.branch 5 (.branch 9 (.contra 92) (.branch 20 (.pack [334, 2, 94, 31, 7, 198, 161, 19]) (.branch 120 (.pack [87, 321, 161, 487, 359, 62, 67]) (.dual 2 [(1, 0), (1, 7), (2, 19), (1, 65), (2, 114), (2, 287), (2, 359)])))) (.branch 10 (.branch 6 (.contra 7) (.branch 8 (.contra 107) (.branch 120 (.contra 487) (.dual 2 [(2, 19), (1, 31), (1, 41), (2, 82), (1, 198), (2, 280)])))) (.branch 18 (.branch 8 (.contra 114) (.branch 120 (.contra 161) (.dual 2 [(1, 0), (2, 19), (1, 31), (1, 64), (1, 79), (2, 154), (1, 312)]))) (.branch 240 (.branch 16 (.contra 19) (.branch 144 (.contra 62) (.dual 4 [(3, 0), (1, 1), (1, 3), (2, 312), (4, 426), (2, 445), (2, 612)]))) (.branch 36 (.pack [31, 426, 12, 41, 0]) (.branch 12 (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 124), (2, 537)]) (.dual 2 [(1, 0), (1, 67), (1, 78), (2, 115)])))))))) (.branch 240 (.branch 144 (.contra 62) (.branch 48 (.branch 36 (.contra 219) (.branch 20 (.contra 612) (.branch 16 (.pack [16, 25, 172, 67, 107, 346]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 107), (2, 603), (2, 700)])))) (.branch 5 (.branch 120 (.branch 6 (.contra 321) (.dual 3 [(1, 17), (1, 29), (3, 71), (2, 74), (1, 76), (3, 107), (2, 172), (2, 537), (1, 579)])) (.dual 4 [(4, 0), (3, 2), (2, 10), (2, 17), (1, 31), (1, 76), (2, 107), (2, 142), (4, 346)])) (.branch 18 (.branch 16 (.contra 172) (.dual 2 [(1, 1), (2, 6), (1, 17), (2, 29), (1, 68), (2, 107)])) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 31), (2, 107), (2, 461)]))))) (.branch 18 (.branch 36 (.branch 12 (.contra 17) (.branch 20 (.contra 31) (.dual 4 [(3, 0), (1, 6), (2, 23), (2, 41), (1, 64), (4, 76), (2, 107), (2, 118), (2, 130), (2, 142)]))) (.branch 6 (.branch 9 (.contra 6) (.dual 4 [(4, 0), (2, 2), (2, 3), (3, 5), (2, 16), (2, 23), (1, 107), (1, 142), (2, 198), (2, 321), (2, 384)])) (.branch 24 (.branch 10 (.contra 142) (.dual 4 [(2, 2), (3, 10), (2, 23), (2, 25), (2, 29), (4, 64), (2, 74), (1, 154), (1, 435)])) (.dual 2 [(1, 2), (1, 16), (1, 23), (2, 64), (2, 107), (1, 287), (1, 537)])))) (.branch 5 (.branch 20 (.branch 4 (.contra 2) (.branch 36 (.contra 31) (.branch 8 (.contra 334) (.pack [198, 71, 29, 250])))) (.dual 8 [(3, 10), (5, 16), (2, 25), (1, 41), (8, 71), (1, 74), (7, 76), (5, 107), (6, 321), (2, 389), (1, 498)])) (.branch 12 (.dual 4 [(1, 0), (3, 1), (1, 3), (2, 10), (4, 12), (4, 16), (2, 107), (2, 389), (4, 537)]) (.dual 4 [(2, 0), (2, 5), (3, 31), (1, 41), (2, 67), (2, 107), (2, 120), (2, 129), (1, 198)])))))))) (.branch 5 (.branch 120 (.branch 40 (.branch 6 (.contra 84) (.branch 18 (.contra 189) (.branch 15 (.pack [92, 22, 136, 561, 87, 76, 44, 586, 94]) (.branch 20 (.pack [2, 31, 89, 29, 157, 198, 71, 173]) (.dual 5 [(1, 1), (4, 9), (1, 11), (5, 44), (4, 71), (2, 74), (2, 76), (3, 210), (1, 415), (3, 545), (5, 586)]))))) (.branch 20 (.branch 4 (.contra 2) (.branch 24 (.contra 29) (.branch 36 (.contra 31) (.branch 90 (.branch 6 (.contra 85) (.branch 12 (.contra 158) (.pack [198, 70, 351, 137, 173]))) (.branch 240 (.branch 16 (.contra 173) (.dual 4 [(1, 7), (1, 65), (3, 70), (1, 87), (1, 92), (3, 249), (4, 538), (4, 603)])) (.dual 4 [(1, 16), (2, 23), (3, 71), (4, 87), (2, 198), (1, 249), (3, 250), (1, 276)])))))) (.branch 90 (.branch 6 (.contra 85) (.branch 24 (.contra 210) (.dual 2 [(1, 20), (2, 60), (1, 71), (2, 76), (1, 137), (1, 271), (1, 351), (2, 415), (2, 593)]))) (.branch 9 (.branch 3 (.contra 71) (.branch 15 (.contra 92) (.dual 4 [(2, 6), (3, 12), (1, 41), (4, 74), (2, 108), (1, 124), (2, 249), (2, 346), (2, 498), (2, 663)]))) (.branch 4 (.branch 24 (.contra 74) (.branch 36 (.contra 76) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 87), (2, 498), (2, 603)]))) (.branch 8 (.pack [70, 87, 248, 10, 328, 41]) (.dual 9 [(9, 0), (1, 16), (1, 19), (2, 23), (1, 41), (4, 358), (4, 359), (5, 498), (4, 520), (7, 603), (1, 626)]))))))) (.branch 9 (.branch 3 (.contra 71) (.branch 15 (.contra 92) (.branch 90 (.branch 10 (.contra 11) (.branch 6 (.contra 85) (.branch 18 (.contra 351) (.dual 4 [(4, 2), (1, 12), (1, 41), (3, 124), (2, 340), (4, 346), (2, 357), (2, 655)])))) (.branch 36 (.pack [31, 76, 12, 249, 343, 346, 41]) (.dual 5 [(4, 2), (1, 6), (4, 9), (1, 10), (2, 23), (1, 25), (1, 81), (1, 121), (2, 124), (4, 249), (2, 346), (1, 357), (1, 664), (2, 700)]))))) (.branch 20 (.branch 4 (.contra 2) (.branch 36 (.contra 31) (.branch 12 (.pack [73, 94, 158, 250, 198, 89, 360]) (.branch 90 (.branch 6 (.contra 85) (.dual 1 [(1, 20), (1, 198), (1, 271), (1, 340), (1, 585)])) (.branch 48 (.branch 144 (.contra 198) (.dual 2 [(1, 0), (1, 7), (2, 25), (1, 44), (1, 65), (1, 89), (1, 335)])) (.dual 2 [(1, 0), (1, 7), (1, 23), (2, 89), (1, 162), (1, 244)])))))) (.branch 15 (.branch 10 (.branch 6 (.contra 7) (.branch 90 (.contra 137) (.dual 2 [(2, 22), (2, 23), (2, 65), (1, 76), (1, 82), (2, 108), (1, 359)]))) (.branch 36 (.branch 4 (.contra 76) (.branch 12 (.contra 359) (.dual 4 [(3, 0), (1, 5), (4, 19), (4, 20), (2, 22), (4, 41), (1, 63), (2, 343)]))) (.dual 4 [(3, 0), (2, 10), (1, 16), (3, 19), (3, 20), (2, 22), (1, 85), (1, 162), (3, 287), (1, 689), (1, 657)]))) (.branch 6 (.branch 90 (.contra 85) (.dual 2 [(2, 0), (1, 5), (1, 9), (2, 17), (2, 78), (1, 104), (2, 322)])) (.branch 36 (.branch 4 (.contra 76) (.dual 4 [(4, 17), (2, 25), (2, 41), (2, 60), (1, 63), (2, 244), (1, 271), (3, 343), (1, 521)])) (.branch 48 (.dual 8 [(1, 9), (2, 10), (6, 16), (2, 25), (7, 44), (2, 63), (1, 108), (6, 245), (8, 287), (2, 340)]) (.dual 2 [(2, 1), (1, 9), (2, 23), (1, 340), (1, 521)])))))))) (.branch 10 (.branch 90 (.branch 9 (.contra 11) (.branch 15 (.contra 137) (.branch 120 (.branch 24 (.contra 210) (.branch 16 (.pack [498, 497, 593, 9, 31, 102, 1]) (.branch 18 (.pack [189, 102, 245, 60, 415, 31]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 9), (2, 31), (2, 60)])))) (.branch 240 (.branch 144 (.contra 60) (.branch 16 (.contra 497) (.dual 1 [(1, 0), (1, 31), (1, 108), (1, 316), (1, 521)]))) (.dual 8 [(7, 0), (1, 5), (6, 9), (4, 23), (4, 25), (4, 31), (4, 41), (1, 63), (4, 158), (4, 316), (2, 521)]))))) (.branch 15 (.branch 6 (.contra 7) (.branch 240 (.branch 16 (.contra 19) (.branch 144 (.contra 488) (.dual 2 [(1, 9), (1, 22), (2, 31), (1, 65), (2, 82), (1, 280), (2, 489), (1, 678)]))) (.branch 36 (.branch 20 (.contra 31) (.dual 1 [(1, 12), (1, 22), (1, 41), (1, 65), (1, 319), (1, 426)])) (.dual 4 [(1, 9), (1, 22), (2, 23), (2, 25), (3, 65), (4, 82), (2, 115), (2, 136), (2, 198), (1, 280), (1, 678)])))) (.branch 48 (.branch 16 (.branch 12 (.contra 16) (.branch 24 (.contra 25) (.dual 2 [(1, 9), (2, 31), (1, 44), (2, 64), (2, 78), (1, 108), (2, 498)]))) (.branch 144 (.branch 36 (.contra 41) (.branch 20 (.contra 198) (.dual 2 [(1, 0), (2, 9), (2, 124), (1, 259), (1, 298), (2, 626)]))) (.branch 40 (.pack [44, 9, 31, 104, 189, 1]) (.dual 2 [(2, 0), (1, 29), (1, 31), (2, 81), (2, 108), (1, 520)])))) (.branch 120 (.branch 24 (.branch 20 (.contra 29) (.branch 36 (.contra 520) (.dual 4 [(3, 1), (2, 6), (4, 9), (1, 64), (1, 81), (2, 101), (2, 498), (2, 626)]))) (.branch 16 (.branch 144 (.contra 498) (.dual 2 [(2, 3), (2, 9), (1, 31), (2, 64), (1, 173), (1, 579)])) (.dual 2 [(1, 0), (1, 1), (2, 9), (2, 31), (1, 81), (1, 121), (1, 385)]))) (.branch 12 (.dual 4 [(1, 0), (2, 1), (1, 6), (2, 9), (2, 10), (2, 23), (4, 31), (1, 64), (2, 101), (2, 121), (2, 317)]) (.dual 2 [(1, 0), (1, 6), (2, 9), (1, 23), (2, 31), (1, 121), (1, 244)])))))) (.branch 120 (.branch 20 (.branch 24 (.contra 29) (.branch 36 (.contra 31) (.branch 90 (.branch 12 (.contra 158) (.dual 2 [(1, 0), (2, 115), (2, 173), (2, 189), (2, 198), (1, 263), (1, 302)])) (.dual 4 [(1, 0), (3, 3), (2, 64), (4, 115), (1, 157), (4, 173), (2, 189), (4, 198), (1, 262)])))) (.branch 18 (.branch 40 (.contra 189) (.branch 48 (.branch 240 (.contra 603) (.branch 16 (.pack [593, 23, 25, 16, 6, 67, 426]) (.dual 2 [(2, 6), (1, 17), (2, 20), (1, 41), (2, 63), (1, 154)]))) (.branch 36 (.pack [17, 20, 579, 79, 118, 64]) (.dual 2 [(1, 1), (1, 6), (1, 10), (1, 19), (1, 20), (1, 23), (1, 64), (1, 375), (1, 626)])))) (.branch 16 (.branch 48 (.pack [16, 25, 593, 67, 19, 41, 381]) (.branch 40 (.branch 144 (.contra 586) (.dual 2 [(2, 1), (1, 22), (1, 210), (2, 381), (1, 561), (2, 579)])) (.dual 8 [(3, 0), (5, 1), (1, 3), (2, 12), (4, 19), (2, 60), (6, 129), (2, 210), (4, 375), (4, 426), (2, 579)]))) (.branch 24 (.branch 90 (.contra 210) (.dual 2 [(1, 3), (1, 12), (1, 22), (1, 41), (2, 63), (1, 167), (1, 381), (1, 626)])) (.dual 8 [(6, 0), (2, 1), (1, 12), (1, 41), (4, 44), (4, 60), (3, 124), (2, 381), (2, 415), (6, 426), (2, 458)]))))) (.branch 48 (.branch 16 (.branch 12 (.contra 16) (.branch 24 (.contra 25) (.dual 2 [(1, 0), (2, 20), (2, 44), (1, 67), (1, 78), (2, 130), (2, 198)]))) (.branch 144 (.branch 36 (.contra 41) (.branch 20 (.contra 198) (.dual 2 [(1, 0), (2, 22), (2, 60), (2, 124), (1, 259), (1, 298)]))) (.branch 12 (.dual 4 [(3, 0), (1, 1), (1, 3), (4, 10), (2, 12), (2, 17), (2, 20), (4, 44), (2, 158), (2, 312)]) (.dual 2 [(1, 0), (1, 5), (2, 20), (2, 31), (2, 44), (1, 63)])))) (.branch 18 (.branch 12 (.branch 36 (.contra 17) (.dual 2 [(2, 0), (2, 10), (1, 19), (1, 20), (1, 23), (2, 81), (1, 158), (1, 538)])) (.branch 15 (.branch 90 (.contra 20) (.dual 2 [(1, 0), (1, 19), (2, 22), (1, 23), (1, 31), (1, 64), (1, 79), (1, 162), (1, 312)])) (.dual 2 [(2, 6), (1, 23), (2, 31), (1, 60), (2, 63), (1, 585)]))) (.branch 20 (.branch 36 (.contra 31) (.branch 90 (.branch 12 (.contra 158) (.dual 4 [(3, 0), (2, 60), (2, 129), (1, 263), (1, 302), (2, 312), (2, 428), (2, 441), (2, 585)])) (.dual 2 [(1, 0), (1, 5), (1, 63), (2, 312), (2, 538)]))) (.branch 24 (.dual 4 [(1, 0), (2, 1), (3, 5), (2, 12), (1, 19), (3, 22), (2, 60), (1, 63), (2, 129), (1, 585)]) (.dual 2 [(1, 0), (1, 3), (1, 12), (1, 19), (1, 60), (1, 428), (1, 674)]))))))))))

theorem cert_M720_d360_out_out_in_out_out_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 80, 90, 120, 144, 240, 360] [45] (some 11) cert_M720_d360_out_out_in_out_out = true := by
  decide

theorem count_cert_M720_d360_out_out_in_out_out (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([45] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 80, 90, 120, 144, 240, 360] ≤ 11 := by
  have hU : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 80, 90, 120, 144, 240, 360] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d360_out_out_in_out_out [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 80, 90, 120, 144, 240, 360] [45] (some 11) hU hA cert_M720_d360_out_out_in_out_out_ok

theorem count_cert_M720_d360_out_out_in_out (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([45] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] ≤ 11 := by
  have hnd : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] : List Nat).Nodup := by decide
  have hxU : 60 ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] : List Nat) := by decide
  have hfilt : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] : List Nat).filter (fun y => y != 60) = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 80, 90, 120, 144, 240, 360] := by decide
  apply branch_combine S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] 60 11 hnd hxU (by decide)
  · intro hxS
    rw [hfilt]
    apply count_cert_M720_d360_out_out_in_out_in S huff
    intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
    · exact hxS
    · exact hA a ha'
  · intro _hxNot
    rw [hfilt]
    exact count_cert_M720_d360_out_out_in_out_out S huff hA

theorem count_cert_M720_d360_out_out_in (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([45] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] ≤ 11 := by
  have hnd : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] : List Nat).Nodup := by decide
  have hxU : 30 ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] : List Nat) := by decide
  have hfilt : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] : List Nat).filter (fun y => y != 30) = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] := by decide
  apply branch_combine S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] 30 11 hnd hxU (by decide)
  · intro hxS
    rw [hfilt]
    apply count_cert_M720_d360_out_out_in_in S huff
    intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
    · exact hxS
    · exact hA a ha'
  · intro _hxNot
    rw [hfilt]
    exact count_cert_M720_d360_out_out_in_out S huff hA

def cert_M720_d360_out_out_out_in : IndexedCert :=
  (.branch 60 (.branch 15 (.branch 12 (.contra 15) (.branch 90 (.contra 20) (.branch 20 (.contra 21) (.branch 10 (.branch 6 (.contra 7) (.branch 30 (.contra 14) (.branch 36 (.contra 144) (.branch 40 (.pack [510, 45, 9, 22, 311, 65, 162, 138]) (.dual 2 [(1, 23), (1, 53), (2, 65), (2, 87), (1, 138), (1, 141), (2, 142), (1, 162), (2, 311)]))))) (.branch 16 (.branch 240 (.contra 19) (.branch 144 (.contra 23) (.branch 40 (.branch 24 (.contra 22) (.branch 120 (.contra 45) (.branch 48 (.contra 184) (.dual 2 [(1, 66), (1, 114), (2, 181), (1, 240), (1, 311), (2, 398), (1, 455)])))) (.branch 48 (.branch 24 (.contra 25) (.pack [396, 114, 679, 51, 311, 683])) (.dual 2 [(1, 64), (1, 66), (2, 114), (2, 168), (2, 181), (1, 311), (2, 398)]))))) (.branch 8 (.branch 360 (.contra 114) (.branch 24 (.contra 116) (.branch 30 (.pack [117, 423, 66, 128, 162, 38, 4]) (.dual 2 [(1, 49), (1, 51), (1, 87), (2, 97), (1, 162), (2, 311), (1, 332), (2, 680)])))) (.branch 9 (.pack [6, 128, 311, 64, 22, 49, 93, 161]) (.branch 240 (.pack [162, 49, 53, 22, 398, 66, 161]) (.branch 120 (.pack [168, 45, 161, 51, 398, 66]) (.dual 4 [(2, 4), (3, 22), (1, 41), (2, 66), (2, 289), (1, 397), (1, 398), (2, 597), (1, 599), (2, 680)])))))))))) (.branch 12 (.branch 10 (.contra 13) (.branch 36 (.contra 17) (.branch 90 (.contra 155) (.branch 48 (.branch 16 (.contra 16) (.branch 240 (.contra 49) (.branch 144 (.contra 154) (.branch 20 (.branch 30 (.contra 18) (.branch 80 (.contra 159) (.dual 4 [(2, 2), (2, 3), (1, 6), (2, 29), (2, 34), (2, 45), (3, 64), (1, 73), (1, 250), (4, 430)]))) (.dual 2 [(2, 0), (2, 10), (1, 38), (1, 45), (1, 81), (1, 93), (1, 152), (1, 289), (1, 532)]))))) (.branch 120 (.branch 40 (.contra 45) (.branch 360 (.contra 532) (.branch 30 (.pack [32, 111, 18, 3, 533, 93, 151]) (.dual 2 [(2, 0), (1, 10), (1, 29), (2, 81), (2, 151), (1, 336), (2, 533)])))) (.branch 30 (.branch 20 (.contra 18) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 10), (2, 93), (2, 152), (2, 181), (2, 533)])) (.dual 4 [(1, 0), (2, 1), (2, 3), (1, 6), (4, 10), (4, 23), (4, 53), (1, 73), (4, 152), (3, 664)]))))))) (.branch 30 (.branch 20 (.contra 30) (.branch 16 (.branch 144 (.contra 23) (.branch 80 (.contra 181) (.branch 40 (.pack [178, 184, 34, 36, 75, 6, 42, 510, 240]) (.branch 48 (.branch 24 (.contra 25) (.branch 240 (.contra 49) (.branch 10 (.contra 141) (.branch 120 (.contra 180) (.pack [6, 67, 42, 330]))))) (.branch 10 (.branch 240 (.contra 139) (.branch 90 (.contra 143) (.pack [144, 6, 75, 142, 109]))) (.dual 2 [(1, 0), (1, 6), (2, 32), (2, 42), (1, 64), (2, 75), (2, 172)])))))) (.branch 40 (.branch 24 (.contra 34) (.branch 120 (.contra 36) (.branch 90 (.pack [438, 143, 42, 600, 6, 260, 44, 602]) (.branch 48 (.branch 80 (.contra 38) (.branch 240 (.contra 44) (.pack [514, 6, 39, 75, 240]))) (.dual 2 [(1, 0), (1, 6), (1, 9), (1, 53), (1, 62), (1, 64), (2, 75), (1, 144), (1, 439), (1, 597)]))))) (.branch 10 (.branch 90 (.contra 143) (.branch 36 (.contra 144) (.dual 2 [(1, 0), (1, 6), (2, 38), (1, 64), (2, 75), (2, 109), (2, 142), (2, 506)]))) (.branch 36 (.branch 90 (.contra 42) (.dual 2 [(1, 0), (1, 6), (2, 41), (2, 53), (1, 64), (2, 75), (2, 118), (2, 220)])) (.branch 5 (.branch 6 (.contra 4) (.branch 4 (.contra 75) (.branch 9 (.contra 93) (.dual 1 [(1, 32), (1, 38), (1, 60), (1, 330)])))) (.branch 48 (.branch 80 (.contra 38) (.branch 240 (.contra 49) (.dual 2 [(1, 32), (1, 59), (2, 64), (1, 185), (2, 298)]))) (.dual 2 [(2, 6), (2, 32), (1, 53), (1, 62), (2, 260), (1, 597)])))))))) (.branch 48 (.branch 240 (.contra 49) (.branch 40 (.branch 24 (.contra 34) (.branch 120 (.contra 45) (.branch 16 (.contra 184) (.branch 36 (.pack [144, 439, 41, 39, 42, 6, 68, 200]) (.dual 2 [(1, 2), (2, 6), (1, 200), (2, 240), (1, 289), (2, 514), (2, 600)]))))) (.branch 16 (.branch 144 (.contra 23) (.branch 24 (.contra 25) (.branch 10 (.contra 141) (.dual 4 [(1, 2), (1, 6), (1, 42), (4, 51), (3, 78), (1, 276), (2, 330), (2, 430), (3, 473), (3, 681)])))) (.branch 90 (.branch 36 (.contra 42) (.branch 144 (.contra 607) (.dual 2 [(1, 11), (1, 64), (2, 185), (2, 200), (1, 245), (2, 299), (2, 333)]))) (.branch 80 (.branch 120 (.contra 51) (.branch 20 (.contra 200) (.dual 2 [(2, 5), (1, 41), (2, 64), (1, 144), (2, 289), (1, 514)]))) (.branch 10 (.pack [514, 144, 6, 142, 109, 2]) (.dual 2 [(1, 2), (1, 5), (1, 29), (1, 41), (2, 64), (1, 220), (1, 298), (1, 330)]))))))) (.branch 40 (.branch 24 (.contra 34) (.branch 120 (.contra 45) (.branch 36 (.pack [439, 42, 144, 39, 79, 221, 64, 24]) (.dual 2 [(1, 0), (2, 2), (1, 6), (2, 9), (2, 23), (2, 53), (1, 64), (2, 600)])))) (.branch 36 (.branch 90 (.contra 42) (.branch 10 (.contra 144) (.dual 2 [(1, 0), (2, 2), (1, 6), (2, 23), (2, 53), (1, 64), (2, 118), (2, 220)]))) (.branch 120 (.branch 360 (.branch 90 (.contra 59) (.dual 2 [(1, 6), (2, 23), (2, 29), (2, 53), (1, 120), (2, 330), (1, 384), (2, 636)])) (.dual 6 [(3, 0), (2, 2), (3, 6), (2, 11), (6, 23), (4, 29), (6, 53), (1, 64), (2, 74), (4, 109), (2, 260), (2, 333)])) (.branch 240 (.branch 80 (.contra 53) (.branch 16 (.branch 144 (.contra 23) (.branch 360 (.contra 172) (.branch 24 (.contra 175) (.dual 1 [(1, 0), (1, 2), (1, 11)])))) (.dual 8 [(6, 2), (5, 5), (6, 60), (2, 62), (8, 64), (1, 103), (3, 142), (2, 299), (2, 330), (1, 430)]))) (.branch 90 (.dual 40 [(28, 0), (15, 2), (40, 11), (20, 23), (20, 24), (30, 185), (12, 260), (12, 299), (5, 330), (20, 332), (5, 430), (10, 436)]) (.dual 2 [(1, 0), (1, 2), (1, 6), (1, 23), (1, 64), (1, 88), (2, 142), (1, 431)])))))))))) (.branch 80 (.branch 48 (.branch 30 (.contra 38) (.branch 120 (.contra 51) (.branch 16 (.branch 12 (.contra 16) (.branch 144 (.contra 23) (.branch 20 (.contra 24) (.branch 24 (.contra 25) (.dual 2 [(2, 20), (1, 64), (2, 78), (2, 88), (1, 130), (2, 140), (2, 172), (1, 681)]))))) (.branch 12 (.branch 36 (.contra 17) (.branch 144 (.contra 154) (.branch 20 (.contra 159) (.dual 2 [(2, 1), (1, 6), (2, 10), (1, 86), (2, 147), (2, 152), (1, 352), (2, 515)])))) (.branch 10 (.branch 15 (.contra 138) (.branch 90 (.contra 515) (.branch 40 (.pack [44, 9, 512, 522, 352, 39, 0]) (.dual 2 [(1, 0), (2, 2), (1, 6), (2, 41), (1, 64), (2, 108), (2, 142)])))) (.branch 144 (.branch 36 (.contra 41) (.dual 4 [(1, 0), (2, 20), (2, 62), (2, 86), (2, 162), (3, 259), (1, 298), (2, 352), (2, 431), (2, 435), (2, 476), (2, 599), (2, 602)])) (.branch 15 (.branch 90 (.contra 20) (.dual 2 [(1, 6), (2, 22), (2, 68), (1, 86), (2, 114), (2, 164), (1, 352)])) (.branch 6 (.pack [86, 6, 0, 44, 303, 5]) (.dual 9 [(9, 2), (1, 39), (8, 44), (7, 64), (2, 105), (5, 118), (4, 185), (1, 222), (2, 666)]))))))))) (.branch 120 (.branch 240 (.contra 57) (.branch 40 (.branch 30 (.contra 36) (.branch 360 (.branch 36 (.contra 39) (.branch 90 (.contra 59) (.branch 12 (.contra 152) (.branch 15 (.contra 161) (.dual 2 [(2, 9), (2, 23), (2, 29), (1, 64), (1, 84), (1, 257), (1, 296), (1, 350)]))))) (.branch 5 (.branch 6 (.contra 84) (.branch 9 (.contra 350) (.branch 8 (.pack [332, 333, 88, 9, 89, 70, 87, 339, 17]) (.dual 2 [(1, 2), (2, 20), (1, 29), (1, 74), (2, 151), (2, 223), (2, 270)])))) (.branch 16 (.pack [24, 151, 23, 177, 140, 295, 20, 467]) (.branch 10 (.pack [512, 513, 9, 136, 157, 6, 247]) (.branch 12 (.pack [535, 17, 157, 20, 3, 10, 64]) (.dual 2 [(2, 22), (2, 64), (1, 79), (1, 223), (1, 301), (1, 432), (1, 602)]))))))) (.branch 360 (.branch 90 (.contra 59) (.branch 15 (.contra 161) (.branch 30 (.branch 24 (.contra 32) (.branch 10 (.contra 505) (.branch 144 (.contra 597) (.dual 6 [(2, 2), (4, 4), (1, 18), (1, 24), (4, 64), (2, 79), (5, 151), (2, 238), (2, 314), (4, 437)])))) (.branch 16 (.pack [24, 23, 151, 177, 384, 256, 467, 88]) (.branch 12 (.pack [17, 535, 384, 29, 81, 70]) (.dual 2 [(2, 2), (1, 6), (2, 63), (1, 120), (2, 223), (1, 384)])))))) (.branch 12 (.branch 36 (.contra 17) (.branch 16 (.contra 151) (.branch 144 (.contra 535) (.branch 30 (.pack [32, 18, 111, 3, 20, 93]) (.dual 2 [(1, 3), (2, 20), (2, 29), (1, 64), (1, 70), (1, 81), (1, 248)]))))) (.branch 30 (.branch 24 (.contra 32) (.branch 8 (.pack [95, 437, 23, 143, 238, 115, 93]) (.dual 2 [(1, 4), (1, 14), (1, 20), (1, 24), (1, 64), (1, 80), (1, 93), (1, 143), (2, 223), (1, 256)]))) (.branch 16 (.pack [23, 24, 177, 295, 20, 467, 88]) (.branch 5 (.dual 2 [(2, 0), (1, 2), (2, 11), (1, 29), (1, 74), (2, 87), (2, 223)]) (.dual 2 [(2, 6), (2, 20), (1, 29), (1, 63), (1, 68), (1, 223), (1, 431)])))))))) (.branch 15 (.branch 90 (.contra 20) (.branch 240 (.branch 16 (.contra 19) (.branch 12 (.contra 147) (.branch 144 (.contra 162) (.branch 20 (.contra 164) (.dual 2 [(1, 0), (1, 6), (2, 22), (1, 65), (2, 114), (2, 283), (1, 453), (1, 508)]))))) (.branch 40 (.branch 24 (.contra 22) (.branch 10 (.pack [7, 9, 140, 512, 14, 82, 65, 39]) (.branch 360 (.branch 36 (.contra 39) (.branch 8 (.contra 114) (.branch 12 (.contra 152) (.dual 2 [(1, 2), (1, 4), (1, 6), (1, 23), (1, 24), (1, 64), (1, 257), (1, 597)])))) (.dual 2 [(1, 0), (2, 2), (2, 17), (2, 117), (1, 395), (2, 457), (1, 647)])))) (.branch 9 (.branch 6 (.contra 6) (.dual 3 [(3, 14), (2, 23), (1, 24), (3, 64), (3, 81), (1, 114), (1, 118), (2, 126), (1, 332), (2, 365)])) (.branch 20 (.branch 16 (.contra 24) (.dual 3 [(1, 0), (3, 2), (1, 14), (2, 17), (1, 18), (2, 65), (1, 119), (2, 397), (2, 431), (1, 610)])) (.branch 10 (.pack [7, 14, 65, 82, 23, 114]) (.dual 2 [(1, 1), (1, 4), (1, 17), (2, 23), (1, 68), (1, 90), (1, 114), (1, 397)]))))))) (.branch 30 (.branch 20 (.branch 12 (.contra 18) (.branch 16 (.contra 24) (.branch 240 (.contra 194) (.branch 9 (.pack [314, 6, 93, 131, 64, 11, 476, 477]) (.dual 12 [(5, 0), (7, 2), (3, 39), (5, 69), (3, 89), (9, 119), (9, 143), (3, 145), (2, 277), (7, 401), (9, 597), (3, 602)]))))) (.branch 10 (.branch 90 (.contra 143) (.branch 40 (.branch 8 (.contra 9) (.branch 16 (.contra 140) (.pack [145, 512, 4, 133, 39, 64]))) (.branch 240 (.pack [133, 508, 139, 506, 4, 142, 64]) (.branch 5 (.pack [4, 93, 72, 17, 88, 142]) (.dual 2 [(1, 3), (1, 17), (2, 23), (2, 64), (1, 79), (2, 142)]))))) (.branch 360 (.branch 144 (.contra 597) (.branch 9 (.pack [6, 462, 93, 64, 81, 39, 185]) (.branch 40 (.pack [152, 39, 172, 257, 4, 185]) (.dual 2 [(1, 1), (2, 4), (1, 17), (1, 68), (2, 172), (2, 185)])))) (.branch 9 (.branch 6 (.contra 6) (.branch 5 (.contra 93) (.dual 2 [(2, 23), (2, 64), (2, 81), (1, 118), (1, 205), (1, 222), (1, 438)]))) (.branch 8 (.dual 2 [(2, 0), (1, 10), (1, 17), (2, 23), (1, 118), (2, 283), (2, 438)]) (.dual 2 [(1, 1), (2, 4), (1, 17), (2, 23), (1, 68), (2, 205)])))))) (.branch 12 (.branch 36 (.contra 17) (.branch 240 (.branch 10 (.contra 133) (.branch 90 (.contra 534) (.dual 4 [(1, 0), (3, 1), (1, 3), (2, 6), (1, 10), (2, 24), (4, 62), (2, 88), (3, 205), (1, 410), (2, 664)]))) (.branch 40 (.branch 360 (.contra 152) (.dual 6 [(6, 0), (5, 10), (2, 24), (6, 81), (1, 88), (2, 140), (1, 361), (4, 362), (4, 512), (2, 602)])) (.dual 4 [(2, 0), (1, 1), (4, 24), (1, 64), (3, 81), (2, 102), (2, 142), (2, 185), (4, 332)])))) (.branch 144 (.branch 16 (.contra 23) (.branch 40 (.branch 10 (.contra 512) (.branch 90 (.contra 602) (.dual 4 [(1, 0), (2, 2), (2, 6), (3, 39), (2, 64), (1, 79), (4, 205), (1, 257), (2, 332), (2, 431)]))) (.dual 10 [(2, 0), (3, 2), (7, 6), (9, 60), (1, 64), (7, 68), (1, 102), (8, 142), (7, 332), (3, 431), (2, 476), (1, 508), (2, 610)]))) (.branch 6 (.branch 9 (.contra 6) (.dual 4 [(4, 0), (2, 2), (3, 5), (2, 24), (2, 39), (2, 79), (4, 102), (2, 172), (1, 205), (1, 370)])) (.branch 24 (.dual 2 [(1, 2), (1, 11), (1, 24), (1, 64), (1, 68), (1, 88), (1, 118), (1, 142), (1, 185), (2, 205)]) (.dual 440 [(330, 2), (275, 9), (80, 11), (110, 24), (165, 39), (308, 64), (55, 68), (110, 88), (55, 105), (220, 172), (220, 222), (80, 245)]))))))))) (.branch 30 (.branch 120 (.branch 24 (.contra 32) (.branch 40 (.contra 36) (.branch 10 (.branch 15 (.contra 14) (.branch 90 (.contra 143) (.branch 360 (.contra 505) (.branch 16 (.pack [23, 139, 180, 437, 6, 72, 18]) (.dual 4 [(4, 18), (1, 41), (3, 68), (4, 93), (4, 95), (2, 215), (1, 259), (2, 506)]))))) (.branch 8 (.branch 6 (.contra 95) (.branch 12 (.contra 111) (.pack [437, 238, 215, 115, 93, 59, 23]))) (.branch 48 (.branch 16 (.contra 180) (.branch 240 (.contra 215) (.dual 2 [(1, 0), (1, 18), (1, 20), (1, 41), (1, 59), (1, 69), (1, 79), (2, 93), (1, 154), (1, 161)]))) (.branch 9 (.pack [6, 93, 64, 81, 20, 23, 131]) (.dual 2 [(2, 0), (2, 2), (2, 17), (1, 19), (1, 20), (1, 23), (1, 59), (1, 62)]))))))) (.branch 10 (.branch 15 (.contra 14) (.branch 90 (.contra 143) (.branch 24 (.branch 360 (.contra 142) (.branch 40 (.contra 145) (.branch 48 (.branch 16 (.contra 25) (.branch 240 (.contra 517) (.dual 2 [(2, 3), (2, 41), (1, 64), (1, 72), (1, 93), (2, 119)]))) (.dual 2 [(1, 6), (2, 17), (1, 23), (1, 63), (1, 72), (1, 80), (1, 90), (1, 139), (1, 314), (1, 506)])))) (.branch 16 (.branch 144 (.contra 23) (.branch 240 (.contra 139) (.branch 9 (.pack [6, 93, 9, 64, 16, 131]) (.dual 4 [(1, 2), (4, 9), (4, 17), (1, 69), (3, 72), (2, 78), (2, 400)])))) (.branch 12 (.branch 36 (.contra 17) (.branch 20 (.contra 18) (.dual 2 [(2, 1), (1, 4), (1, 6), (2, 9), (1, 62), (1, 93), (1, 154), (1, 531)]))) (.branch 6 (.pack [4, 6, 0, 9, 385, 79]) (.dual 2 [(2, 2), (1, 9), (1, 39), (1, 41), (2, 64), (1, 108), (1, 506)]))))))) (.branch 9 (.branch 6 (.contra 6) (.branch 5 (.contra 93) (.branch 360 (.branch 12 (.pack [18, 81, 122, 12, 64, 126, 445, 105, 23]) (.dual 2 [(2, 39), (1, 62), (2, 64), (2, 105), (2, 126), (1, 172), (1, 313), (1, 314), (1, 479)])) (.dual 2 [(1, 10), (1, 12), (2, 20), (2, 23), (2, 44), (2, 64), (1, 118), (2, 314)])))) (.branch 36 (.branch 12 (.contra 17) (.branch 360 (.branch 40 (.contra 39) (.dual 4 [(1, 2), (2, 4), (4, 20), (4, 23), (3, 68), (4, 118), (4, 219), (1, 277), (2, 401)])) (.dual 4 [(1, 2), (2, 4), (4, 20), (4, 23), (4, 44), (3, 68), (4, 118), (1, 277), (2, 401)]))) (.branch 12 (.branch 20 (.contra 18) (.dual 2 [(2, 1), (2, 4), (2, 10), (1, 16), (1, 19), (1, 20), (1, 60), (2, 152), (1, 154)])) (.branch 15 (.branch 90 (.contra 20) (.dual 2 [(2, 0), (2, 2), (1, 19), (2, 22), (1, 23), (2, 114), (1, 162)])) (.branch 16 (.branch 144 (.contra 23) (.pack [172, 4, 25, 438, 69])) (.dual 2 [(2, 4), (1, 44), (1, 62), (2, 69), (1, 185), (1, 435), (1, 438)])))))))) (.branch 360 (.branch 15 (.branch 90 (.contra 20) (.branch 8 (.contra 114) (.branch 120 (.contra 161) (.branch 12 (.branch 36 (.contra 17) (.branch 40 (.contra 152) (.dual 1 [(1, 1), (1, 6), (1, 23), (1, 94), (1, 142), (1, 531)]))) (.branch 16 (.branch 240 (.contra 19) (.branch 144 (.contra 23) (.dual 1 [(1, 2), (1, 6), (1, 25), (1, 39), (1, 65)]))) (.dual 2 [(1, 0), (2, 2), (1, 7), (2, 39), (2, 62), (1, 65), (2, 126)])))))) (.branch 12 (.branch 36 (.contra 17) (.branch 40 (.contra 152) (.branch 48 (.branch 16 (.contra 16) (.branch 144 (.contra 154) (.branch 240 (.contra 531) (.dual 2 [(2, 1), (2, 10), (1, 11), (1, 59), (1, 120), (2, 250)])))) (.branch 90 (.pack [185, 59, 3, 60, 105, 362, 245]) (.dual 2 [(2, 0), (2, 2), (2, 10), (1, 23), (1, 62), (2, 120), (1, 172)]))))) (.branch 24 (.branch 10 (.contra 142) (.branch 90 (.contra 185) (.dual 2 [(1, 0), (1, 2), (1, 6), (2, 25), (1, 29), (1, 39), (2, 62), (1, 64), (1, 74), (1, 118), (1, 433)]))) (.branch 16 (.branch 144 (.contra 23) (.branch 240 (.contra 172) (.branch 6 (.branch 9 (.contra 6) (.dual 2 [(2, 0), (1, 59), (1, 78), (1, 79), (2, 89), (1, 102), (1, 384), (1, 399)])) (.dual 2 [(2, 2), (2, 9), (2, 59), (1, 64), (1, 130), (1, 681)])))) (.branch 40 (.branch 36 (.contra 39) (.dual 2 [(1, 0), (2, 2), (1, 6), (2, 9), (1, 44), (2, 59), (1, 62), (1, 64), (1, 599)])) (.branch 90 (.branch 120 (.contra 59) (.dual 2 [(2, 2), (1, 60), (1, 64), (2, 102), (1, 105), (1, 219), (1, 233), (1, 666)])) (.dual 2 [(2, 0), (2, 2), (1, 41), (1, 62), (2, 120), (1, 219)]))))))) (.branch 12 (.branch 36 (.contra 17) (.branch 4 (.branch 3 (.contra 1) (.branch 6 (.contra 3) (.branch 9 (.contra 81) (.dual 2 [(2, 2), (2, 10), (1, 20), (2, 23), (2, 44), (1, 82), (1, 316)])))) (.branch 15 (.branch 90 (.contra 20) (.dual 2 [(2, 6), (2, 16), (2, 22), (2, 65), (1, 87), (1, 94), (1, 115), (2, 162)])) (.branch 48 (.branch 16 (.contra 16) (.branch 144 (.contra 154) (.dual 2 [(1, 0), (1, 10), (1, 29), (1, 44), (1, 64), (1, 102), (1, 108), (1, 350), (1, 362)]))) (.branch 8 (.branch 24 (.contra 10) (.dual 4 [(2, 0), (2, 6), (4, 9), (3, 23), (1, 60), (1, 64), (1, 73), (1, 328), (1, 362), (2, 432), (1, 663)])) (.dual 4 [(1, 6), (2, 23), (1, 29), (2, 60), (3, 64), (2, 101), (1, 250), (1, 273), (2, 363), (2, 513)])))))) (.branch 15 (.branch 90 (.contra 20) (.branch 10 (.branch 6 (.contra 7) (.branch 3 (.branch 2 (.contra 65) (.branch 9 (.contra 280) (.dual 1 [(1, 68), (1, 136), (1, 162), (1, 276), (1, 279)]))) (.branch 240 (.branch 16 (.contra 19) (.branch 144 (.contra 162) (.dual 2 [(1, 2), (1, 108), (2, 136), (1, 167), (1, 319), (1, 365), (1, 678)]))) (.dual 2 [(1, 2), (2, 23), (2, 136), (1, 319), (1, 365), (2, 678)])))) (.branch 16 (.branch 240 (.contra 19) (.branch 144 (.contra 23) (.dual 8 [(1, 0), (4, 2), (1, 6), (8, 22), (5, 64), (2, 68), (4, 87), (4, 115), (2, 313), (6, 399)]))) (.dual 4 [(1, 0), (2, 2), (1, 6), (3, 22), (2, 41), (1, 44), (3, 64), (2, 79), (2, 87), (2, 115), (2, 162), (1, 167)])))) (.branch 6 (.branch 9 (.contra 6) (.dual 2 [(2, 0), (1, 5), (2, 23), (1, 29), (1, 44), (2, 79), (1, 84), (2, 102), (1, 335)])) (.branch 8 (.branch 3 (.dual 4 [(1, 2), (1, 9), (4, 23), (3, 44), (1, 63), (1, 64), (3, 68), (2, 70), (1, 108), (2, 245), (1, 277), (3, 278), (2, 432)]) (.dual 4 [(2, 2), (3, 9), (2, 23), (1, 44), (2, 60), (1, 108), (4, 118), (2, 313), (2, 432), (2, 663)])) (.branch 16 (.branch 144 (.contra 23) (.branch 3 (.dual 2 [(1, 11), (2, 25), (1, 64), (2, 68), (2, 173), (1, 245)]) (.dual 2 [(1, 2), (2, 11), (1, 29), (2, 44), (1, 74)]))) (.dual 8 [(4, 2), (3, 11), (4, 29), (4, 41), (4, 44), (4, 60), (3, 64), (2, 68), (2, 74), (1, 245), (2, 247), (2, 350)]))))))))))

theorem cert_M720_d360_out_out_out_in_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [18] (some 11) cert_M720_d360_out_out_out_in = true := by
  decide

theorem count_cert_M720_d360_out_out_out_in (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([18] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] ≤ 11 := by
  have hU : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d360_out_out_out_in [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [18] (some 11) hU hA cert_M720_d360_out_out_out_in_ok

def cert_M720_d360_out_out_out_out_in : IndexedCert :=
  (.branch 80 (.branch 20 (.contra 24) (.branch 48 (.branch 12 (.contra 16) (.branch 24 (.contra 25) (.branch 30 (.contra 38) (.branch 120 (.contra 51) (.branch 240 (.pack [500, 44, 49, 19, 86, 60, 67, 219]) (.dual 2 [(1, 0), (1, 67), (1, 78), (2, 88), (2, 130), (2, 138), (2, 184), (2, 233)])))))) (.branch 240 (.branch 15 (.contra 19) (.branch 60 (.contra 53) (.branch 120 (.contra 57) (.branch 10 (.pack [101, 133, 140, 139, 244, 88, 60, 461]) (.branch 90 (.branch 144 (.contra 60) (.branch 36 (.contra 222) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 88), (2, 178), (2, 461)]))) (.dual 4 [(3, 0), (1, 5), (4, 12), (4, 62), (1, 63), (2, 88), (2, 178), (2, 205), (2, 283)])))))) (.branch 120 (.branch 12 (.contra 151) (.branch 24 (.contra 177) (.branch 40 (.pack [140, 45, 36, 295, 470, 223, 88, 647]) (.dual 4 [(1, 0), (4, 59), (2, 65), (2, 87), (2, 88), (2, 181), (2, 223), (1, 256), (3, 295), (2, 464), (2, 467), (2, 503)])))) (.branch 40 (.branch 10 (.contra 140) (.branch 15 (.branch 24 (.contra 22) (.branch 6 (.contra 395) (.dual 2 [(2, 15), (2, 39), (1, 88), (1, 117), (2, 457), (2, 647), (1, 649)]))) (.branch 8 (.branch 5 (.contra 88) (.branch 60 (.pack [97, 181, 113, 34, 240, 42, 469]) (.branch 24 (.pack [5, 10, 63, 129, 39]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 39), (2, 470)])))) (.branch 60 (.branch 24 (.contra 34) (.branch 30 (.contra 181) (.dual 3 [(2, 0), (1, 1), (1, 3), (2, 39), (1, 42), (2, 469), (1, 470), (1, 528)]))) (.branch 12 (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 12), (2, 361), (2, 528)]) (.dual 4 [(2, 0), (2, 4), (3, 39), (2, 129), (2, 470), (1, 567), (1, 648), (1, 660)])))))) (.branch 30 (.branch 60 (.contra 181) (.branch 360 (.branch 9 (.contra 462) (.branch 5 (.branch 6 (.contra 4) (.branch 8 (.contra 88) (.dual 10 [(6, 1), (9, 14), (1, 72), (5, 202), (4, 361), (5, 633), (3, 642), (2, 669), (1, 658)]))) (.branch 90 (.branch 144 (.contra 633) (.dual 2 [(2, 0), (1, 10), (2, 14), (1, 202), (1, 407)])) (.dual 2 [(1, 0), (1, 3), (1, 10), (2, 14), (1, 640), (1, 645)])))) (.branch 5 (.branch 6 (.contra 4) (.branch 8 (.contra 88) (.branch 10 (.pack [72, 14, 11, 361]) (.dual 2 [(2, 1), (1, 127), (1, 129), (1, 662)])))) (.branch 15 (.branch 10 (.contra 14) (.branch 9 (.pack [127, 12, 129, 0]) (.dual 2 [(1, 0), (1, 3), (1, 10), (1, 661), (1, 670)]))) (.branch 12 (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 10), (2, 11)]) (.dual 2 [(1, 0), (1, 5), (2, 11), (1, 63)])))))) (.branch 12 (.dual 4 [(3, 0), (1, 1), (1, 3), (2, 10), (4, 12), (2, 13), (2, 15), (2, 82), (2, 88), (2, 361), (4, 528)]) (.branch 8 (.branch 5 (.contra 88) (.branch 24 (.pack [5, 63, 129, 116, 202]) (.dual 8 [(3, 0), (2, 11), (2, 42), (2, 65), (1, 66), (5, 77), (4, 105), (4, 493), (2, 674)]))) (.branch 9 (.branch 24 (.branch 144 (.contra 129) (.dual 2 [(2, 0), (2, 11), (1, 126), (1, 128), (1, 677)])) (.dual 2 [(1, 0), (2, 11), (1, 77), (1, 128), (1, 641), (1, 642)])) (.dual 4 [(1, 0), (3, 7), (2, 42), (1, 65), (2, 567), (2, 642), (2, 676)])))))))))) (.branch 60 (.branch 48 (.branch 12 (.contra 16) (.branch 24 (.contra 25) (.branch 240 (.contra 49) (.branch 10 (.contra 141) (.branch 40 (.contra 184) (.branch 30 (.branch 20 (.contra 30) (.branch 120 (.contra 180) (.dual 2 [(2, 41), (1, 67), (1, 75), (2, 105), (2, 396), (1, 682)]))) (.branch 15 (.pack [396, 21, 66, 459, 42, 87]) (.dual 2 [(1, 0), (2, 41), (1, 67), (1, 78), (2, 336), (2, 473)])))))))) (.branch 15 (.branch 12 (.contra 15) (.branch 240 (.contra 19) (.branch 20 (.contra 21) (.branch 24 (.branch 40 (.contra 22) (.branch 8 (.contra 116) (.branch 120 (.contra 168) (.dual 8 [(3, 0), (8, 14), (6, 42), (3, 66), (5, 77), (4, 126), (4, 129), (2, 567), (2, 667)])))) (.branch 120 (.branch 40 (.contra 45) (.dual 2 [(1, 0), (2, 14), (2, 59), (1, 66), (1, 77), (2, 87), (2, 128)])) (.branch 36 (.branch 90 (.contra 42) (.branch 9 (.contra 128) (.dual 2 [(1, 4), (2, 9), (1, 75), (1, 77), (2, 667)]))) (.branch 10 (.pack [7, 14, 11, 65, 9]) (.dual 4 [(3, 4), (4, 66), (1, 97), (2, 105), (1, 117), (2, 469)])))))))) (.branch 240 (.branch 12 (.contra 149) (.branch 24 (.contra 175) (.branch 30 (.branch 20 (.contra 30) (.branch 10 (.contra 139) (.pack [178, 572, 254, 60, 4, 465]))) (.branch 120 (.pack [173, 45, 293, 60, 220, 328, 244]) (.dual 4 [(1, 0), (4, 2), (2, 11), (2, 42), (4, 62), (3, 97), (1, 240), (2, 244), (2, 465)]))))) (.branch 40 (.branch 24 (.contra 34) (.branch 120 (.contra 45) (.branch 12 (.branch 10 (.contra 13) (.branch 8 (.contra 113) (.dual 6 [(6, 3), (3, 18), (4, 39), (2, 42), (3, 73), (2, 125), (3, 274), (4, 469), (2, 528)]))) (.dual 2 [(2, 0), (1, 2), (2, 9), (1, 30), (2, 39), (1, 75), (2, 469)])))) (.branch 30 (.branch 20 (.contra 30) (.branch 120 (.branch 24 (.contra 32) (.dual 2 [(1, 0), (2, 13), (1, 42), (1, 59), (2, 75), (1, 95), (1, 220), (1, 238), (2, 464)])) (.branch 12 (.pack [13, 3, 274, 10, 12, 528]) (.dual 3 [(2, 0), (1, 5), (1, 11), (1, 42), (1, 63), (3, 75), (1, 105), (1, 129), (2, 493)])))) (.branch 12 (.branch 10 (.contra 13) (.branch 90 (.pack [42, 125, 3, 528, 10, 73]) (.dual 2 [(2, 3), (2, 10), (1, 12), (2, 73), (1, 220), (1, 446)]))) (.branch 90 (.branch 36 (.contra 42) (.dual 2 [(2, 0), (2, 2), (1, 11), (1, 59), (1, 109), (1, 129), (1, 567)])) (.dual 4 [(3, 0), (4, 2), (1, 5), (1, 63), (2, 109), (2, 129), (2, 220), (2, 493)])))))))) (.branch 30 (.branch 120 (.branch 24 (.contra 32) (.branch 40 (.contra 36) (.branch 48 (.contra 180) (.branch 240 (.branch 15 (.contra 19) (.branch 10 (.contra 139) (.branch 20 (.contra 173) (.dual 2 [(1, 0), (1, 1), (1, 4), (2, 62), (1, 111), (1, 328), (2, 463)])))) (.branch 8 (.pack [95, 111, 14, 464, 238, 59, 2]) (.dual 2 [(1, 0), (1, 1), (1, 2), (1, 4), (2, 14), (1, 18), (2, 59), (2, 464)])))))) (.branch 48 (.branch 12 (.contra 16) (.branch 24 (.contra 25) (.branch 240 (.branch 15 (.contra 19) (.branch 40 (.contra 44) (.branch 10 (.contra 139) (.dual 2 [(1, 4), (1, 60), (1, 62), (2, 67), (1, 130), (1, 219), (1, 335), (1, 400), (1, 463)])))) (.branch 36 (.branch 144 (.contra 41) (.branch 9 (.contra 130) (.dual 4 [(2, 4), (1, 9), (3, 14), (4, 67), (2, 89), (1, 117), (2, 400), (4, 580)]))) (.dual 70 [(10, 2), (49, 4), (21, 9), (14, 11), (35, 14), (60, 67), (14, 105), (35, 117), (42, 233), (10, 276), (21, 400), (14, 468), (28, 479)]))))) (.branch 10 (.branch 15 (.contra 14) (.branch 240 (.contra 139) (.branch 24 (.branch 40 (.contra 145) (.branch 8 (.pack [5, 10, 90, 119, 63, 129, 202]) (.dual 2 [(1, 3), (1, 18), (2, 72), (1, 80), (2, 129), (2, 202)]))) (.dual 2 [(1, 3), (2, 9), (2, 11), (1, 18), (2, 72), (1, 80), (2, 493)])))) (.branch 20 (.branch 12 (.contra 18) (.branch 9 (.branch 36 (.contra 131) (.dual 4 [(4, 0), (4, 2), (2, 19), (3, 105), (1, 117), (1, 127), (4, 129), (2, 178), (1, 477)])) (.branch 8 (.branch 24 (.contra 119) (.dual 2 [(2, 4), (1, 19), (1, 39), (1, 60), (2, 69), (1, 117), (1, 673)])) (.dual 2 [(2, 4), (1, 19), (1, 22), (1, 39), (1, 60), (2, 69), (1, 567)])))) (.branch 360 (.branch 90 (.branch 9 (.branch 8 (.contra 105) (.branch 15 (.contra 127) (.branch 240 (.contra 463) (.pack [4, 39, 129, 1])))) (.branch 144 (.branch 240 (.contra 60) (.branch 12 (.contra 528) (.branch 24 (.contra 567) (.dual 4 [(3, 0), (1, 4), (1, 39), (3, 117), (1, 671), (1, 669), (1, 672)])))) (.dual 4 [(1, 0), (3, 1), (3, 4), (1, 10), (2, 19), (2, 117), (2, 178), (3, 202), (1, 671)]))) (.branch 240 (.pack [62, 178, 19, 4, 461, 1]) (.dual 6 [(3, 0), (3, 1), (1, 3), (2, 4), (2, 12), (2, 39), (2, 90), (4, 117), (4, 129), (2, 672)]))) (.branch 240 (.branch 15 (.contra 19) (.branch 40 (.contra 178) (.dual 1 [(1, 4), (1, 12), (1, 60), (1, 63)]))) (.branch 24 (.dual 2 [(1, 1), (2, 4), (1, 10), (1, 22), (1, 63), (1, 129), (1, 483), (1, 661)]) (.dual 3 [(2, 1), (3, 4), (1, 12), (2, 117), (1, 127), (1, 674)])))))))) (.branch 48 (.branch 12 (.contra 16) (.branch 24 (.contra 25) (.branch 240 (.branch 15 (.contra 19) (.branch 40 (.contra 44) (.dual 4 [(3, 0), (2, 2), (2, 11), (2, 60), (2, 62), (1, 67), (1, 78), (2, 108), (2, 130), (2, 173), (2, 219), (2, 328)]))) (.branch 36 (.branch 144 (.contra 41) (.branch 9 (.contra 130) (.dual 2 [(1, 0), (2, 9), (1, 67), (1, 78), (2, 364), (2, 580)]))) (.branch 4 (.branch 3 (.contra 67) (.branch 6 (.contra 78) (.dual 40 [(28, 2), (15, 9), (15, 11), (10, 59), (12, 87), (12, 115), (10, 233), (10, 318), (5, 458), (20, 468)]))) (.dual 8 [(7, 0), (4, 9), (4, 11), (4, 59), (1, 87), (2, 115), (1, 248), (1, 276), (5, 364), (4, 468)])))))) (.branch 24 (.branch 120 (.branch 20 (.contra 29) (.branch 8 (.pack [5, 10, 74, 129, 19, 63, 59, 9]) (.branch 360 (.branch 90 (.contra 59) (.dual 12 [(9, 0), (3, 1), (3, 3), (2, 19), (2, 22), (10, 39), (10, 62), (6, 74), (10, 120), (2, 126), (6, 358), (2, 493)])) (.branch 15 (.branch 240 (.contra 19) (.branch 40 (.contra 22) (.dual 4 [(3, 0), (1, 7), (1, 65), (2, 74), (2, 82), (4, 129), (2, 358)]))) (.dual 2 [(1, 0), (2, 12), (2, 60), (2, 74), (1, 104), (1, 247)]))))) (.branch 15 (.branch 240 (.contra 19) (.branch 40 (.contra 22) (.dual 2 [(1, 0), (2, 2), (1, 7), (2, 10), (1, 65), (2, 129), (2, 202)]))) (.branch 12 (.branch 8 (.contra 10) (.branch 9 (.pack [12, 129, 1, 122, 11, 360]) (.dual 4 [(1, 0), (1, 1), (3, 3), (2, 60), (2, 202), (2, 244), (4, 363), (2, 493)]))) (.dual 4 [(1, 0), (4, 2), (1, 5), (2, 11), (4, 39), (2, 60), (3, 63), (2, 101), (2, 129)])))) (.branch 240 (.branch 15 (.contra 19) (.branch 10 (.branch 6 (.contra 101) (.dual 1 [(1, 9), (1, 11), (1, 173), (1, 244), (1, 315), (1, 493)])) (.branch 20 (.branch 120 (.contra 173) (.dual 6 [(5, 0), (1, 1), (2, 2), (1, 3), (4, 12), (2, 39), (4, 60), (2, 62), (4, 89), (2, 105)])) (.dual 2 [(2, 0), (1, 12), (1, 39), (2, 60), (1, 122), (2, 328)])))) (.branch 40 (.branch 120 (.branch 20 (.branch 12 (.contra 157) (.dual 2 [(1, 0), (2, 59), (2, 89), (2, 136), (1, 262), (1, 301), (2, 480)])) (.branch 10 (.pack [136, 9, 84, 11, 39, 1]) (.branch 360 (.branch 36 (.contra 39) (.branch 90 (.contra 59) (.dual 1 [(1, 0), (1, 87), (1, 122)]))) (.branch 5 (.branch 6 (.contra 84) (.dual 2 [(1, 1), (1, 12), (1, 70), (1, 458), (1, 668)])) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 458)]))))) (.branch 12 (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 9), (2, 12), (2, 94), (2, 528)]) (.dual 9 [(8, 0), (8, 2), (1, 7), (4, 9), (4, 11), (6, 39), (3, 105), (1, 674), (1, 668), (1, 675)]))) (.branch 12 (.branch 3 (.branch 4 (.contra 1) (.dual 4 [(3, 0), (1, 7), (1, 11), (3, 12), (1, 65), (2, 70), (2, 73), (2, 115), (1, 493), (3, 528)])) (.dual 4 [(1, 2), (3, 3), (2, 11), (2, 12), (2, 87), (2, 115), (1, 250), (2, 493), (2, 528)])) (.branch 360 (.dual 4 [(3, 0), (3, 2), (1, 7), (2, 59), (1, 87), (2, 105), (1, 115), (3, 493), (1, 667)]) (.dual 2 [(2, 0), (1, 2), (2, 11), (1, 87), (1, 115)]))))))))))

theorem cert_M720_d360_out_out_out_out_in_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [16] (some 11) cert_M720_d360_out_out_out_out_in = true := by
  decide

theorem count_cert_M720_d360_out_out_out_out_in (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([16] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] ≤ 11 := by
  have hU : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d360_out_out_out_out_in [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [16] (some 11) hU hA cert_M720_d360_out_out_out_out_in_ok

def cert_M720_d360_out_out_out_out_out : IndexedCert :=
  (.branch 15 (.branch 60 (.branch 12 (.contra 15) (.branch 20 (.contra 21) (.branch 24 (.branch 40 (.contra 22) (.branch 8 (.contra 116) (.branch 120 (.contra 168) (.branch 240 (.branch 48 (.contra 49) (.branch 80 (.contra 53) (.dual 2 [(1, 0), (2, 14), (1, 42), (1, 60), (1, 66), (1, 77), (2, 126), (1, 221)]))) (.branch 9 (.branch 360 (.contra 126) (.branch 36 (.contra 128) (.pack [66, 459, 11, 4]))) (.branch 10 (.pack [7, 14, 65, 42, 138]) (.dual 2 [(1, 4), (1, 38), (2, 42), (2, 66), (1, 86)]))))))) (.branch 120 (.branch 40 (.contra 45) (.branch 240 (.branch 48 (.contra 49) (.branch 80 (.contra 53) (.dual 2 [(1, 0), (2, 14), (1, 59), (1, 60), (1, 62), (1, 66), (1, 77), (2, 87), (2, 128)]))) (.dual 2 [(1, 0), (2, 14), (2, 51), (2, 59), (1, 66), (1, 77), (2, 87), (2, 128)]))) (.branch 240 (.branch 48 (.contra 49) (.branch 80 (.contra 53) (.dual 10 [(1, 0), (1, 7), (4, 42), (4, 60), (6, 62), (9, 65), (10, 75), (8, 97), (2, 105), (6, 128), (2, 455)]))) (.branch 10 (.branch 6 (.contra 7) (.branch 30 (.contra 14) (.dual 2 [(2, 9), (1, 11), (1, 41), (1, 42), (2, 65), (1, 289), (1, 643)]))) (.branch 36 (.branch 90 (.contra 42) (.branch 9 (.contra 128) (.pack [41, 39, 66, 4]))) (.branch 4 (.branch 3 (.contra 66) (.branch 6 (.contra 77) (.dual 2 [(1, 75), (1, 105), (1, 117), (1, 233), (1, 289), (1, 457)]))) (.dual 2 [(2, 0), (1, 117), (1, 127), (1, 233), (1, 429), (1, 643)]))))))))) (.branch 80 (.branch 240 (.branch 120 (.contra 57) (.branch 12 (.contra 147) (.branch 20 (.contra 164) (.branch 48 (.branch 30 (.contra 38) (.branch 40 (.contra 44) (.branch 10 (.contra 138) (.branch 24 (.contra 167) (.dual 2 [(2, 62), (2, 86), (1, 222), (2, 252), (1, 453), (1, 460)]))))) (.branch 24 (.branch 40 (.contra 22) (.branch 8 (.contra 419) (.dual 2 [(1, 0), (1, 14), (1, 60), (1, 62), (1, 65), (1, 126), (1, 222), (1, 283), (1, 291), (1, 453)]))) (.dual 4 [(1, 11), (3, 14), (4, 62), (1, 127), (2, 222), (4, 252), (4, 370), (2, 453)])))))) (.branch 30 (.branch 10 (.contra 14) (.branch 48 (.contra 38) (.branch 120 (.branch 24 (.contra 32) (.branch 40 (.contra 36) (.dual 2 [(2, 0), (2, 2), (1, 59), (2, 111), (1, 127), (2, 223), (1, 450)]))) (.branch 20 (.branch 12 (.contra 18) (.dual 2 [(2, 0), (2, 2), (1, 22), (1, 117), (1, 119), (2, 127), (2, 610)])) (.branch 24 (.branch 40 (.contra 22) (.branch 8 (.pack [10, 5, 90, 63, 127, 645]) (.dual 2 [(1, 1), (1, 3), (1, 4), (2, 126), (1, 659), (1, 662)]))) (.dual 2 [(1, 0), (1, 1), (1, 4), (1, 12), (2, 117), (1, 127), (1, 633), (1, 642)])))))) (.branch 120 (.branch 48 (.contra 51) (.branch 40 (.branch 24 (.contra 22) (.branch 10 (.contra 136) (.dual 2 [(2, 0), (1, 39), (1, 59), (2, 87), (2, 157), (1, 223), (1, 457), (1, 458)]))) (.branch 8 (.branch 5 (.contra 87) (.branch 20 (.contra 115) (.dual 2 [(2, 0), (1, 10), (1, 11), (1, 59), (1, 82), (1, 126), (2, 223)]))) (.dual 2 [(1, 0), (1, 2), (1, 7), (1, 12), (1, 29), (2, 59), (1, 65), (1, 74), (1, 223), (1, 449)])))) (.branch 48 (.branch 10 (.contra 138) (.branch 20 (.branch 12 (.contra 159) (.dual 2 [(2, 0), (2, 2), (1, 22), (1, 429), (1, 442), (2, 460), (2, 610)])) (.dual 24 [(24, 1), (2, 5), (3, 22), (18, 41), (22, 86), (12, 126), (6, 202), (6, 233), (2, 341), (21, 429), (12, 460)]))) (.branch 24 (.branch 40 (.contra 22) (.branch 12 (.branch 8 (.contra 10) (.dual 6 [(5, 0), (1, 1), (1, 3), (2, 11), (2, 12), (4, 82), (6, 94), (2, 126), (4, 202)])) (.dual 3 [(3, 2), (1, 5), (2, 7), (1, 11), (2, 63), (2, 126), (1, 202), (1, 659)]))) (.branch 12 (.branch 4 (.branch 3 (.contra 1) (.branch 6 (.contra 3) (.branch 10 (.contra 82) (.dual 1 [(1, 2), (1, 407), (1, 457)])))) (.dual 2 [(1, 0), (1, 7), (1, 65), (2, 94), (2, 407), (2, 457)])) (.branch 10 (.pack [7, 65, 9, 11, 2]) (.dual 2 [(2, 0), (2, 2), (1, 39), (1, 105), (1, 457)])))))))) (.branch 30 (.branch 10 (.contra 14) (.branch 120 (.branch 24 (.contra 32) (.branch 40 (.contra 36) (.branch 8 (.pack [95, 111, 87, 115, 238, 215, 127]) (.dual 4 [(1, 1), (4, 4), (2, 12), (1, 18), (2, 41), (2, 59), (2, 60), (3, 69), (2, 215), (2, 450)])))) (.branch 8 (.branch 40 (.contra 117) (.branch 24 (.pack [5, 90, 10, 119, 63, 167, 127]) (.branch 20 (.branch 12 (.contra 18) (.dual 4 [(4, 0), (4, 2), (2, 41), (2, 62), (3, 127), (1, 131), (2, 422), (1, 673)])) (.dual 2 [(2, 1), (2, 4), (1, 41), (1, 62), (2, 127), (1, 219)])))) (.branch 9 (.branch 90 (.contra 127) (.dual 8 [(8, 1), (8, 4), (2, 22), (2, 39), (1, 41), (4, 44), (6, 126), (5, 131), (4, 451), (3, 479)])) (.dual 8 [(4, 1), (8, 4), (4, 18), (7, 22), (1, 39), (2, 41), (4, 60), (4, 69), (1, 202), (4, 219), (2, 233)]))))) (.branch 40 (.branch 24 (.contra 22) (.branch 120 (.branch 10 (.contra 136) (.branch 20 (.branch 8 (.contra 115) (.pack [157, 262, 59, 84, 480, 44])) (.dual 2 [(1, 0), (1, 1), (1, 3), (1, 39), (1, 41), (1, 44), (1, 62), (2, 87), (2, 458)]))) (.branch 12 (.dual 4 [(2, 0), (2, 1), (2, 3), (4, 9), (1, 12), (1, 39), (2, 41), (2, 44), (2, 60), (4, 94), (3, 122)]) (.dual 6 [(6, 0), (6, 2), (4, 9), (2, 11), (3, 39), (3, 41), (3, 44), (2, 60), (1, 62), (2, 105)])))) (.branch 12 (.branch 24 (.branch 8 (.contra 10) (.dual 12 [(11, 0), (1, 1), (1, 3), (2, 11), (2, 12), (6, 29), (6, 41), (6, 60), (10, 82), (6, 94), (8, 126), (6, 167), (4, 202), (6, 358)])) (.branch 10 (.branch 6 (.contra 7) (.branch 4 (.contra 82) (.dual 4 [(2, 11), (2, 12), (2, 41), (2, 59), (2, 62), (4, 65), (1, 87), (3, 94), (2, 108), (1, 115)]))) (.dual 4 [(2, 0), (2, 1), (2, 3), (2, 12), (2, 41), (2, 59), (2, 60), (1, 87), (3, 94), (1, 115), (2, 445)]))) (.branch 8 (.branch 120 (.branch 5 (.contra 87) (.branch 20 (.contra 115) (.branch 360 (.branch 90 (.contra 59) (.dual 2 [(1, 0), (1, 5), (1, 41), (1, 62), (1, 63), (2, 120), (1, 219)])) (.dual 2 [(1, 0), (1, 5), (1, 11), (1, 41), (1, 60), (1, 63), (1, 108)])))) (.branch 24 (.branch 6 (.contra 5) (.dual 4 [(4, 2), (3, 11), (2, 41), (2, 62), (4, 63), (1, 108), (1, 126), (1, 167), (1, 202)])) (.dual 4 [(3, 0), (4, 2), (1, 7), (1, 11), (2, 41), (1, 60), (1, 65), (2, 105), (1, 121), (2, 219)]))) (.branch 10 (.branch 6 (.contra 7) (.dual 2 [(1, 2), (2, 11), (1, 29), (1, 41), (1, 62), (2, 65), (1, 74), (1, 219)])) (.dual 6 [(6, 0), (5, 2), (1, 29), (4, 41), (4, 59), (2, 60), (1, 74), (2, 126), (2, 167)])))))))) (.branch 120 (.branch 30 (.branch 24 (.contra 32) (.branch 40 (.contra 36) (.branch 80 (.branch 48 (.contra 38) (.branch 240 (.contra 57) (.branch 12 (.branch 20 (.contra 18) (.branch 8 (.contra 111) (.dual 2 [(2, 1), (2, 4), (1, 12), (2, 13), (2, 59), (1, 223), (1, 449)]))) (.dual 2 [(1, 0), (1, 2), (1, 11), (1, 30), (1, 59), (1, 75), (1, 95), (1, 120), (2, 223), (1, 238)])))) (.branch 12 (.pack [18, 111, 1, 13, 4, 215, 12, 59]) (.branch 8 (.branch 6 (.contra 95) (.dual 2 [(1, 2), (1, 41), (2, 59), (1, 75), (1, 109), (1, 121), (1, 131), (1, 215), (2, 238)])) (.dual 4 [(4, 0), (3, 2), (4, 11), (1, 30), (2, 41), (2, 62), (1, 75), (2, 215), (2, 220)])))))) (.branch 40 (.branch 60 (.contra 45) (.branch 20 (.branch 24 (.contra 29) (.branch 12 (.contra 157) (.dual 2 [(2, 0), (2, 2), (2, 9), (2, 51), (1, 59), (1, 60), (1, 62), (2, 480)]))) (.branch 240 (.branch 48 (.contra 44) (.branch 80 (.contra 57) (.dual 2 [(2, 0), (2, 9), (1, 12), (1, 39), (2, 60), (2, 74), (1, 122)]))) (.branch 5 (.branch 6 (.contra 84) (.dual 2 [(1, 9), (1, 12), (1, 51), (2, 59), (1, 70), (2, 74), (1, 124), (1, 223), (1, 270)])) (.branch 360 (.pack [39, 59, 51, 9, 122, 0]) (.dual 2 [(2, 0), (2, 10), (2, 11), (1, 41), (1, 51), (1, 223)])))))) (.branch 80 (.branch 48 (.contra 51) (.branch 240 (.contra 57) (.branch 360 (.branch 90 (.contra 59) (.dual 4 [(2, 0), (1, 2), (2, 3), (3, 29), (2, 70), (1, 74), (2, 109), (2, 120), (4, 223), (2, 446)])) (.dual 4 [(4, 0), (3, 2), (2, 10), (2, 11), (1, 29), (2, 42), (1, 74), (2, 109), (2, 223), (2, 449)])))) (.branch 360 (.branch 90 (.contra 59) (.branch 60 (.branch 36 (.contra 220) (.dual 2 [(2, 0), (1, 2), (1, 29), (2, 49), (1, 74), (2, 109), (2, 446)])) (.dual 2 [(2, 0), (2, 2), (2, 10), (1, 41), (1, 62), (2, 120), (1, 219)]))) (.branch 12 (.branch 60 (.branch 10 (.contra 13) (.dual 2 [(2, 1), (2, 29), (2, 42), (1, 49), (1, 124), (2, 248), (1, 447)])) (.dual 4 [(4, 1), (4, 10), (2, 11), (2, 12), (2, 41), (2, 60), (3, 250), (1, 323), (1, 539)])) (.branch 24 (.branch 20 (.contra 29) (.dual 2 [(1, 0), (1, 5), (2, 11), (1, 41), (1, 49), (1, 63), (2, 74), (1, 221)])) (.dual 4 [(4, 0), (4, 2), (2, 11), (3, 41), (1, 42), (1, 49), (1, 60), (2, 109)]))))))) (.branch 20 (.branch 30 (.branch 12 (.contra 18) (.branch 60 (.contra 30) (.branch 80 (.branch 48 (.contra 38) (.branch 240 (.contra 194) (.dual 2 [(2, 0), (2, 2), (1, 9), (1, 119), (2, 131), (1, 145), (2, 633)]))) (.branch 8 (.branch 24 (.contra 119) (.dual 8 [(8, 0), (8, 2), (6, 9), (2, 44), (2, 60), (2, 62), (1, 105), (2, 108), (3, 131), (4, 479), (5, 673)])) (.dual 6 [(6, 4), (1, 11), (2, 44), (1, 60), (2, 62), (6, 69), (5, 131), (4, 145), (1, 202), (3, 233), (1, 517)]))))) (.branch 12 (.branch 60 (.branch 10 (.contra 13) (.branch 48 (.branch 240 (.contra 49) (.branch 80 (.contra 159) (.dual 2 [(2, 3), (1, 10), (1, 34), (2, 41), (2, 73), (1, 113), (2, 125)]))) (.dual 4 [(4, 0), (4, 2), (2, 10), (1, 12), (2, 34), (1, 42), (2, 53), (2, 62), (2, 113), (3, 125), (2, 610)]))) (.branch 48 (.branch 80 (.contra 159) (.branch 8 (.branch 24 (.contra 10) (.dual 2 [(2, 1), (1, 9), (2, 12), (1, 44), (1, 108), (2, 233), (2, 250)])) (.branch 9 (.pack [12, 124, 1, 11, 44, 250]) (.dual 2 [(2, 3), (1, 41), (2, 44), (2, 73), (1, 202), (1, 233)])))) (.branch 5 (.branch 4 (.contra 2) (.branch 3 (.contra 73) (.dual 4 [(3, 10), (2, 11), (1, 12), (1, 39), (2, 60), (1, 89), (1, 122), (2, 133), (4, 250), (1, 363), (2, 610)]))) (.dual 10 [(5, 0), (5, 1), (5, 3), (2, 9), (8, 10), (4, 11), (2, 12), (6, 39), (6, 60), (2, 122), (4, 133), (2, 476), (2, 610)])))) (.branch 48 (.branch 80 (.branch 60 (.contra 200) (.branch 240 (.branch 40 (.contra 44) (.dual 6 [(1, 2), (3, 11), (3, 60), (3, 62), (4, 86), (3, 219), (5, 264), (1, 272), (2, 387), (6, 442), (3, 481)])) (.dual 2 [(2, 0), (2, 2), (1, 9), (2, 233), (1, 442), (2, 481), (1, 522)]))) (.branch 240 (.branch 40 (.contra 44) (.branch 60 (.contra 49) (.dual 2 [(1, 0), (2, 2), (1, 5), (2, 11), (1, 41), (1, 62), (1, 63), (1, 219)]))) (.dual 2772 [(2464, 0), (2772, 2), (308, 5), (1764, 9), (1008, 11), (792, 34), (231, 39), (1980, 41), (616, 42), (308, 63), (396, 105), (792, 233), (1386, 474)]))) (.branch 60 (.branch 40 (.branch 24 (.contra 34) (.dual 2 [(1, 0), (2, 2), (2, 11), (2, 39), (2, 53), (1, 97), (1, 240)])) (.dual 2 [(1, 0), (2, 2), (2, 42), (1, 53), (1, 62), (1, 103), (1, 246), (1, 474), (1, 476)])) (.dual 4 [(3, 0), (4, 2), (1, 5), (2, 9), (2, 11), (2, 39), (2, 62), (1, 63), (2, 222), (2, 476)]))))) (.branch 240 (.branch 60 (.branch 48 (.contra 49) (.branch 80 (.contra 53) (.branch 12 (.branch 10 (.contra 13) (.dual 2 [(2, 3), (1, 10), (1, 12), (1, 34), (1, 42), (2, 62), (1, 113), (1, 125), (2, 274)])) (.dual 3 [(2, 0), (1, 5), (1, 9), (1, 11), (1, 34), (1, 39), (2, 42), (2, 62), (1, 63), (3, 75), (1, 121)])))) (.branch 48 (.branch 40 (.contra 44) (.branch 144 (.pack [41, 60, 62, 121, 38, 3, 63]) (.branch 8 (.branch 10 (.contra 108) (.dual 3 [(2, 1), (1, 4), (2, 5), (1, 12), (2, 38), (1, 63), (2, 105), (1, 219), (1, 222)])) (.dual 2 [(2, 1), (1, 4), (2, 11), (1, 38), (1, 86), (2, 219)])))) (.branch 90 (.branch 144 (.contra 60) (.branch 8 (.dual 2 [(1, 0), (1, 1), (1, 4), (2, 9), (1, 10), (1, 90), (2, 105), (2, 222)]) (.dual 3 [(3, 1), (3, 4), (3, 11), (1, 39), (1, 202), (2, 205), (1, 222)]))) (.branch 40 (.dual 3 [(1, 0), (1, 1), (2, 4), (2, 9), (2, 12), (1, 39), (2, 62), (1, 63), (1, 121), (2, 205), (1, 283)]) (.dual 2 [(1, 0), (1, 5), (2, 12), (2, 62), (1, 63), (2, 283)]))))) (.branch 8 (.branch 24 (.branch 6 (.contra 5) (.branch 12 (.contra 10) (.dual 6 [(4, 9), (2, 34), (1, 38), (4, 41), (2, 42), (6, 63), (5, 90), (4, 105), (1, 341), (2, 644)]))) (.branch 12 (.branch 60 (.branch 10 (.contra 13) (.branch 40 (.contra 113) (.branch 90 (.branch 36 (.contra 42) (.pack [125, 3, 233, 274])) (.dual 2 [(2, 1), (2, 4), (1, 12), (1, 41), (1, 124)])))) (.branch 36 (.branch 9 (.contra 12) (.dual 1 [(1, 1), (1, 4), (1, 9), (1, 41), (1, 407)])) (.dual 2 [(2, 1), (2, 4), (2, 9), (1, 105), (1, 124), (1, 233)]))) (.branch 90 (.branch 36 (.branch 60 (.contra 42) (.dual 7 [(5, 0), (2, 4), (5, 9), (2, 38), (5, 41), (2, 72), (5, 105), (1, 633), (1, 642), (2, 655)])) (.dual 2 [(2, 0), (2, 9), (1, 38), (1, 75), (2, 105), (1, 289)])) (.dual 360 [(315, 0), (225, 9), (108, 38), (135, 39), (180, 41), (200, 75), (45, 86), (30, 289), (45, 641), (45, 639), (135, 644)])))) (.branch 12 (.branch 9 (.branch 36 (.contra 12) (.dual 2 [(2, 1), (2, 4), (1, 11), (1, 13), (2, 122), (2, 124), (1, 125)])) (.branch 4 (.branch 3 (.contra 1) (.branch 6 (.contra 3) (.dual 2 [(1, 38), (1, 42), (1, 75), (1, 233), (2, 317), (1, 642)]))) (.dual 440 [(275, 0), (80, 4), (275, 13), (165, 34), (132, 38), (110, 39), (220, 41), (80, 86), (110, 202), (165, 247), (220, 633)]))) (.branch 30 (.branch 5 (.branch 6 (.contra 4) (.dual 6 [(1, 11), (4, 38), (2, 39), (2, 41), (4, 72), (6, 75), (1, 145), (2, 202), (3, 483), (2, 638)])) (.dual 2772 [(2772, 0), (1764, 11), (1188, 34), (1386, 38), (792, 39), (1386, 41), (616, 42), (792, 145), (396, 633), (792, 646), (231, 644)])) (.dual 10 [(8, 0), (9, 11), (7, 34), (2, 39), (4, 41), (2, 86), (1, 233), (1, 247), (3, 289), (1, 641), (4, 642)]))))))))

theorem cert_M720_d360_out_out_out_out_out_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [] (some 12) cert_M720_d360_out_out_out_out_out = true := by
  decide

theorem count_cert_M720_d360_out_out_out_out_out (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] ≤ 12 := by
  have hU : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] : List Nat).Nodup := by decide
  exact checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d360_out_out_out_out_out [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [] (some 12) hU hA cert_M720_d360_out_out_out_out_out_ok

theorem count_cert_M720_d360_out_out_out_out (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] ≤ 12 := by
  have hnd : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] : List Nat).Nodup := by decide
  have hxU : 16 ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] : List Nat) := by decide
  have hfilt : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] : List Nat).filter (fun y => y != 16) = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] := by decide
  apply branch_combine S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] 16 12 hnd hxU (by decide)
  · intro hxS
    rw [hfilt]
    apply count_cert_M720_d360_out_out_out_out_in S huff
    intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
    · exact hxS
    · exact hA a ha'
  · intro _hxNot
    rw [hfilt]
    exact count_cert_M720_d360_out_out_out_out_out S huff hA

theorem count_cert_M720_d360_out_out_out (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] ≤ 12 := by
  have hnd : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] : List Nat).Nodup := by decide
  have hxU : 18 ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] : List Nat) := by decide
  have hfilt : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] : List Nat).filter (fun y => y != 18) = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] := by decide
  apply branch_combine S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] 18 12 hnd hxU (by decide)
  · intro hxS
    rw [hfilt]
    apply count_cert_M720_d360_out_out_out_in S huff
    intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
    · exact hxS
    · exact hA a ha'
  · intro _hxNot
    rw [hfilt]
    exact count_cert_M720_d360_out_out_out_out S huff hA

theorem count_cert_M720_d360_out_out (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240, 360] ≤ 12 := by
  have hnd : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240, 360] : List Nat).Nodup := by decide
  have hxU : 45 ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240, 360] : List Nat) := by decide
  have hfilt : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240, 360] : List Nat).filter (fun y => y != 45) = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] := by decide
  apply branch_combine S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240, 360] 45 12 hnd hxU (by decide)
  · intro hxS
    rw [hfilt]
    apply count_cert_M720_d360_out_out_in S huff
    intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
    · exact hxS
    · exact hA a ha'
  · intro _hxNot
    rw [hfilt]
    exact count_cert_M720_d360_out_out_out S huff hA

theorem count_cert_M720_d360_out (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240, 360] ≤ 12 := by
  have hnd : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240, 360] : List Nat).Nodup := by decide
  have hxU : 72 ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240, 360] : List Nat) := by decide
  have hfilt : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240, 360] : List Nat).filter (fun y => y != 72) = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240, 360] := by decide
  apply branch_combine S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240, 360] 72 12 hnd hxU (by decide)
  · intro hxS
    rw [hfilt]
    apply count_cert_M720_d360_out_in S huff
    intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
    · exact hxS
    · exact hA a ha'
  · intro _hxNot
    rw [hfilt]
    exact count_cert_M720_d360_out_out S huff hA

theorem count_cert_M720_d360 (S : List Nat) (huff : UnitFractionFree S) (hA : ∀ a ∈ ([] : List Nat), a ∈ S) :
    countP (fun z => S.contains z) [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 180, 240, 360] ≤ 12 := by
  have hnd : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 180, 240, 360] : List Nat).Nodup := by decide
  have hxU : 180 ∈ ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 180, 240, 360] : List Nat) := by decide
  have hfilt : ([1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 180, 240, 360] : List Nat).filter (fun y => y != 180) = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240, 360] := by decide
  apply branch_combine S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 180, 240, 360] 180 12 hnd hxU (by decide)
  · intro hxS
    rw [hfilt]
    apply count_cert_M720_d360_in S huff
    intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
    · exact hxS
    · exact hA a ha'
  · intro _hxNot
    rw [hfilt]
    exact count_cert_M720_d360_out S huff hA

theorem bound_M720_d360 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 360) :
    S.length ≤ 12 := by
  have hpref : prefixDivs divs720 360 = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 180, 240, 360] := by decide
  rw [hpref] at hsub
  have h1 := length_le_countP_of_subset S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 180, 240, 360] hnd hsub
  have h2 := count_cert_M720_d360 S huff (by simp)
  exact Nat.le_trans h1 h2

theorem bound_M720_d720 (S : List Nat) (huff : UnitFractionFree S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 720) :
    S.length ≤ 13 := by
  have hstep : ∀ y ∈ prefixDivs divs720 720, y ∈ prefixDivs divs720 360 ∨ y = 720 := by decide
  exact bound_add_one S (prefixDivs divs720 360) 720 12 huff hnd (fun y hy => hstep y (hsub y hy)) (bound_M720_d360)

theorem prefix_profile_bound_M720 (d : Nat) (hd : d ∈ divs720)
    (S : List Nat) (huff : UnitFractionFree S) (hnd : S.Nodup)
    (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 d) :
    S.length ≤ profile720 d := by
  unfold divs720 at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound_M720_d1 S huff hnd hsub
  · exact bound_M720_d2 S huff hnd hsub
  · exact bound_M720_d3 S huff hnd hsub
  · exact bound_M720_d4 S huff hnd hsub
  · exact bound_M720_d6 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M720_d6 S huff hnd hsub
  · exact bound_M720_d8 S huff hnd hsub
  · exact bound_M720_d9 S huff hnd hsub
  · exact bound_M720_d15 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M720_d15 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M720_d15 S huff hnd hsub
  · exact bound_M720_d16 S huff hnd hsub
  · exact bound_M720_d30 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M720_d30 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M720_d30 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M720_d30 S huff hnd hsub
  · exact bound_M720_d60 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M720_d60 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M720_d60 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M720_d60 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M720_d60 S huff hnd hsub
  · exact bound_M720_d360 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M720_d360 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M720_d360 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M720_d360 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M720_d360 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M720_d360 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M720_d360 S huff hnd (fun x hx => by
      have h := hsub x hx; simp only [prefixDivs, List.mem_filter, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩)
  · exact bound_M720_d360 S huff hnd hsub
  · exact bound_M720_d720 S huff hnd hsub

def witnessM720 : List Nat := [1, 2, 4, 5, 16, 24, 30, 36, 40, 80, 90, 144]

theorem witness_M720_valid :
    UnitFractionFree witnessM720 ∧ witnessM720.Nodup ∧ witnessM720.length = 12 ∧
    (∀ x ∈ witnessM720, x ∈ divs720) := by
  have hw := checkWitnessUFF_sound 720 witnessM720 (by decide)
  exact ⟨hw.1, hw.2, by decide, by decide⟩

def cM720 : PosRat := baseDensity primePowers720
theorem cM720_eq : PosRat.eqv cM720 ⟨120, 403, by decide⟩ := by
  unfold PosRat.eqv cM720 primePowers720
  decide

theorem density_norm_M720 :
    PosRat.eqv (PosRat.mul cM720 (weightedRecipDiffSum (divs720.map (fun d => (d, (prefixDivs divs720 d).length))))) ⟨1, 1, by decide⟩ := by
  unfold PosRat.eqv cM720 primePowers720 divs720
  decide

def densityM720 : PosRat := PosRat.mul cM720 (weightedRecipDiffSum profileList720)
theorem density_bound_M720 : PosRat.eqv densityM720 ⟨77, 93, by decide⟩ := by
  unfold PosRat.eqv densityM720 cM720 primePowers720 profileList720 divs720
  decide

/-! ## Strict Improvement Over Prior Prototype (C_240 = 209/248) -/

theorem density_beats_M240 :
    PosRat.lt ⟨77, 93, by decide⟩ ⟨209, 248, by decide⟩ := by
  unfold PosRat.lt
  decide

theorem density_beats_five_sixths :
    PosRat.lt ⟨77, 93, by decide⟩ ⟨5, 6, by decide⟩ := by
  unfold PosRat.lt
  decide

end Erdos301LPDualPrototype

#print axioms Erdos301LPDualPrototype.divisor_block_decomp_M360
#print axioms Erdos301LPDualPrototype.divisor_block_unique_M360
#print axioms Erdos301LPDualPrototype.prefix_profile_bound_M360
#print axioms Erdos301LPDualPrototype.density_bound_M360
#print axioms Erdos301LPDualPrototype.density_norm_M360
#print axioms Erdos301LPDualPrototype.divs360_complete
#print axioms Erdos301LPDualPrototype.witness_M360_valid
#print axioms Erdos301LPDualPrototype.divisor_block_decomp_M720
#print axioms Erdos301LPDualPrototype.divisor_block_unique_M720
#print axioms Erdos301LPDualPrototype.prefix_profile_bound_M720
#print axioms Erdos301LPDualPrototype.density_bound_M720
#print axioms Erdos301LPDualPrototype.density_norm_M720
#print axioms Erdos301LPDualPrototype.divs720_complete
#print axioms Erdos301LPDualPrototype.witness_M720_valid
#print axioms Erdos301LPDualPrototype.density_beats_M240
#print axioms Erdos301LPDualPrototype.density_beats_five_sixths
#print axioms Erdos301LPDualPrototype.unitFractionFree_pullback
