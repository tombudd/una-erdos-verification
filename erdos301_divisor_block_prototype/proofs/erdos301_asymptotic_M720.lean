/-
  Erdős Problem #301 — End-to-End Asymptotic Upper Density Theorem for M = 720 (77/93 < 5/6)
  (Standalone Zero-Mathlib Lean 4.32.2)

  AUTHORSHIP & GOVERNANCE PROVENANCE (Founder Rule 2026-12-16):
    Externally assisted reference prototype generated strictly outside
    <local-workstation-path> for independent inspection and native reimplementation
    by UNA-1 / Apollo. Zero LLMs, zero Mathlib, zero sorry, zero ofReduceBool,
    zero custom axioms, zero maxRecDepth override.

  Main Theorems:
    - `erdos301_asymptotic_upper_density_M720`:
        ∀ A : Nat → Bool, UnitFractionFree A → HasAsymptoticUpperDensityLe A 77 93
    - `erdos301_asymptotic_upper_density_lt_five_sixths`:
        ∀ A : Nat → Bool, UnitFractionFree A → HasAsymptoticUpperDensityLe A 5 6
    - `density_77_93_lt_five_sixths`: 77 * 6 < 5 * 93  (77/93 ≈ 0.827957 < 5/6 ≈ 0.833333)
-/

namespace Erdos301AsymptoticFrontier

/-! ## Section 1: Exact Positive Rationals & Unit-Fraction-Free Predicates -/

/-- Exact non-negative rational number `num / den` with `den > 0`. -/
structure PosRat where
  num : Nat
  den : Nat
  den_pos : 0 < den

def PosRat.zero : PosRat := ⟨0, 1, by omega⟩

def PosRat.unit (n : Nat) (hn : 0 < n) : PosRat := ⟨1, n, hn⟩

def PosRat.add (x y : PosRat) : PosRat :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def PosRat.mul (x y : PosRat) : PosRat :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def PosRat.eqv (x y : PosRat) : Prop := x.num * y.den = y.num * x.den

/-- Exact rational sum `∑_{b ∈ bs} (1 / b)` for a list of positive natural numbers. -/
def sumUnits : (bs : List Nat) → (∀ b ∈ bs, 0 < b) → PosRat
  | [], _ => PosRat.zero
  | b :: rest, hpos =>
      PosRat.add
        (PosRat.unit b (hpos b (by simp)))
        (sumUnits rest (fun x hx => hpos x (by simp [hx])))

/-- General Erdős #301 predicate on `A : Nat → Bool`:
    no `a ≥ 1` with `A a = true` satisfies `1 / a = ∑_{b ∈ bs} 1 / b`
    for `≥ 2` distinct positive integers `bs` in `A` with `a ∉ bs`. -/
def UnitFractionFree (A : Nat → Bool) : Prop :=
  ∀ (a : Nat) (ha : 1 ≤ a), A a = true →
    ∀ (bs : List Nat),
      bs.Nodup →
      2 ≤ bs.length →
      (∀ b ∈ bs, 1 ≤ b ∧ A b = true) →
      a ∉ bs →
      ∀ (hbs_pos : ∀ b ∈ bs, 0 < b),
        ¬ PosRat.eqv (PosRat.unit a ha) (sumUnits bs hbs_pos)

/-- Two-term unit-fraction-free predicate:
    forbids `1 / a = 1 / b + 1 / c` (i.e., `b * c = a * (b + c)`)
    with `1 ≤ a`, `1 ≤ b < c` and `A a = A b = A c = true`. -/
def TwoTermUnitFractionFree (A : Nat → Bool) : Prop :=
  ∀ a b c : Nat, 1 ≤ a → 1 ≤ b → b < c →
    A a = true → A b = true → A c = true →
    b * c ≠ a * (b + c)

theorem unitFractionFree_imp_twoTerm {A : Nat → Bool} (huff : UnitFractionFree A) :
    TwoTermUnitFractionFree A := by
  intro a b c ha hb hbc hAa hAb hAc heq
  have hnd : ([b, c] : List Nat).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hmem : ∀ x ∈ ([b, c] : List Nat), 1 ≤ x ∧ A x = true := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨hb, hAb⟩
    · exact ⟨by omega, hAc⟩
  have hanot : a ∉ ([b, c] : List Nat) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro h
    rcases h with rfl | rfl
    · exact Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left (show c < a + c by omega) ha) heq
    · exact Nat.ne_of_lt (by rw [Nat.mul_comm b a]; exact Nat.mul_lt_mul_of_pos_left (show b < b + a by omega) ha) heq
  have hpos : ∀ x ∈ ([b, c] : List Nat), 0 < x := fun x hx => (hmem x hx).1
  apply huff a ha hAa [b, c] hnd (by simp) hmem hanot hpos
  simp only [PosRat.eqv, sumUnits, PosRat.add, PosRat.unit, PosRat.zero]
  have hbc_eq : b * c = a * b + a * c := by
    rw [heq, Nat.mul_add]
  have h1 : 1 * (b * (c * 1)) = b * c := by
    rw [Nat.one_mul, Nat.mul_one]
  have h2 : (1 * (c * 1) + (1 * 1 + 0 * c) * b) * a = a * b + a * c := by
    simp only [Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.add_zero]
    rw [Nat.add_mul, Nat.mul_comm c a, Nat.mul_comm b a, Nat.add_comm]
  rw [h1, h2, hbc_eq]

theorem nodup_map_mul_left (m : Nat) (hm : 0 < m) :
    ∀ (xs : List Nat), xs.Nodup → (xs.map (fun x => m * x)).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, nodup_map_mul_left m hm xs hnd.2⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y, hy, hmy⟩
      have hyx : y = x := Nat.eq_of_mul_eq_mul_left hm hmy
      subst hyx
      exact hnd.1 hy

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

/-- Scale invariance: if `A` is unit-fraction-free, then `fun d => A (m * d)` is also
    unit-fraction-free for every `m ≥ 1`. -/
theorem unitFractionFree_scale {A : Nat → Bool} (huff : UnitFractionFree A)
    (m : Nat) (hm : 0 < m) :
    UnitFractionFree (fun d => A (m * d)) := by
  intro a ha hAa bs hnd hlen hmem hanot hbs_pos heq
  let bs' := bs.map (fun b => m * b)
  have hma_pos : 1 ≤ m * a := Nat.mul_pos hm ha
  have hnd' : bs'.Nodup := nodup_map_mul_left m hm bs hnd
  have hlen' : 2 ≤ bs'.length := by simp [bs', hlen]
  have hmem' : ∀ x ∈ bs', 1 ≤ x ∧ A x = true := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨b, hb, rfl⟩
    have hmb := hmem b hb
    exact ⟨Nat.mul_pos hm hmb.1, hmb.2⟩
  have hanot' : m * a ∉ bs' := by
    intro h
    rw [List.mem_map] at h
    rcases h with ⟨b, hb, hmb⟩
    have hba : b = a := Nat.eq_of_mul_eq_mul_left hm hmb
    subst hba
    exact hanot hb
  have hbs'_pos : ∀ x ∈ bs', 0 < x := fun x hx => (hmem' x hx).1
  apply huff (m * a) hma_pos hAa bs' hnd' hlen' hmem' hanot' hbs'_pos
  have hscale := sumUnits_scale m hm bs hbs_pos hbs'_pos
  simp only [PosRat.eqv, PosRat.mul, PosRat.unit] at heq hscale ⊢
  let s1 := sumUnits bs' hbs'_pos
  let s2 := sumUnits bs hbs_pos
  have h_eq : s2.den = s2.num * a := by
    change 1 * s2.den = s2.num * a at heq
    simpa [Nat.one_mul] using heq
  have h_sc : s1.num * (m * s2.den) = s2.num * s1.den := by
    change s1.num * (m * s2.den) = 1 * s2.num * s1.den at hscale
    simpa [Nat.one_mul] using hscale
  change 1 * s1.den = s1.num * (m * a)
  rw [Nat.one_mul]
  have hs2_num_pos : 0 < s2.num := by
    cases Nat.eq_zero_or_pos s2.num with
    | inl h0 =>
        rw [h0, Nat.zero_mul] at h_eq
        exact absurd h_eq (Nat.ne_of_gt s2.den_pos)
    | inr hpos => exact hpos
  have hmul : s2.num * s1.den = s2.num * (s1.num * (m * a)) := by
    rw [← h_sc, h_eq]
    grind
  exact Nat.eq_of_mul_eq_mul_left hs2_num_pos hmul

/-! ## Section 2: Exact Counting & Asymptotic Upper Density Definitions -/

/-- Exact count of integers `k ∈ {1, ..., N}` with `A k = true`. -/
def countUpTo (A : Nat → Bool) : Nat → Nat
  | 0 => 0
  | N + 1 => countUpTo A N + if A (N + 1) then 1 else 0

theorem countUpTo_zero (A : Nat → Bool) : countUpTo A 0 = 0 := rfl

theorem countUpTo_succ (A : Nat → Bool) (N : Nat) :
    countUpTo A (N + 1) = countUpTo A N + if A (N + 1) then 1 else 0 := rfl

theorem countUpTo_mono (A : Nat → Bool) :
    ∀ {N1 N2 : Nat}, N1 ≤ N2 → countUpTo A N1 ≤ countUpTo A N2 := by
  intro N1 N2 hle
  induction hle with
  | refl => exact Nat.le_refl _
  | step _ ih =>
      rw [countUpTo_succ]
      omega

theorem countUpTo_le_of_imp (A B : Nat → Bool) :
    ∀ N : Nat, (∀ k, 1 ≤ k → k ≤ N → A k = true → B k = true) →
      countUpTo A N ≤ countUpTo B N
  | 0, _ => Nat.le_refl 0
  | N + 1, himp => by
      have ih := countUpTo_le_of_imp A B N (fun k hk1 hk2 hAk => himp k hk1 (by omega) hAk)
      rw [countUpTo_succ, countUpTo_succ]
      cases hA : A (N + 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      · have hB : B (N + 1) = true := himp (N + 1) (by omega) (Nat.le_refl _) hA
        simp only [hB, ↓reduceIte]
        omega

theorem countUpTo_split (A P : Nat → Bool) :
    ∀ N : Nat, countUpTo A N =
      countUpTo (fun n => A n && P n) N + countUpTo (fun n => A n && !P n) N
  | 0 => rfl
  | N + 1 => by
      have ih := countUpTo_split A P N
      rw [countUpTo_succ, countUpTo_succ, countUpTo_succ, ih]
      cases A (N + 1) <;> cases P (N + 1) <;> simp <;> omega

/-- Pure-`Nat` definition of asymptotic upper density `d̄(A) ≤ p / q`:
    `q > 0` and for every rational `ε = epsN / epsD > 0`, there exists `N0`
    such that for all `N ≥ N0`, `countUpTo A N / N ≤ p / q + epsN / epsD`
    (cleared of denominators). -/
def HasAsymptoticUpperDensityLe (A : Nat → Bool) (p q : Nat) : Prop :=
  q > 0 ∧
  ∀ epsN epsD : Nat, epsN > 0 → epsD > 0 →
    ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 →
      q * epsD * countUpTo A N ≤ (p * epsD + q * epsN) * N

/-- Equivalent rational reduction: if `p1 * q2 ≤ p2 * q1` and `q2 > 0`,
    then `HasAsymptoticUpperDensityLe A p1 q1 → HasAsymptoticUpperDensityLe A p2 q2`. -/
theorem hasAsymptoticUpperDensityLe_mono_rat
    {A : Nat → Bool} {p1 q1 p2 q2 : Nat}
    (h : HasAsymptoticUpperDensityLe A p1 q1)
    (hq2 : q2 > 0)
    (hle : p1 * q2 ≤ p2 * q1) :
    HasAsymptoticUpperDensityLe A p2 q2 := by
  refine ⟨hq2, ?_⟩
  intro epsN epsD hepsN hepsD
  rcases h.2 epsN epsD hepsN hepsD with ⟨N0, hN0⟩
  refine ⟨N0, ?_⟩
  intro N hN
  have h1 := hN0 N hN
  have hq1 : q1 > 0 := h.1
  have hmul : q1 * (q2 * epsD * countUpTo A N) ≤ q1 * ((p2 * epsD + q2 * epsN) * N) := by
    have hstep1 : q1 * (q2 * epsD * countUpTo A N) = q2 * (q1 * epsD * countUpTo A N) := by grind
    rw [hstep1]
    have hstep2 : q2 * (q1 * epsD * countUpTo A N) ≤ q2 * ((p1 * epsD + q1 * epsN) * N) :=
      Nat.mul_le_mul_left q2 h1
    have hstep3 : q2 * ((p1 * epsD + q1 * epsN) * N) ≤ q1 * ((p2 * epsD + q2 * epsN) * N) := by
      have hcoef : q2 * (p1 * epsD + q1 * epsN) ≤ q1 * (p2 * epsD + q2 * epsN) := by
        have h1' : p1 * q2 * epsD ≤ p2 * q1 * epsD := Nat.mul_le_mul_right epsD hle
        grind
      calc q2 * ((p1 * epsD + q1 * epsN) * N)
          = (q2 * (p1 * epsD + q1 * epsN)) * N := by rw [Nat.mul_assoc]
        _ ≤ (q1 * (p2 * epsD + q2 * epsN)) * N := Nat.mul_le_mul_right N hcoef
        _ = q1 * ((p2 * epsD + q2 * epsN) * N) := by rw [Nat.mul_assoc]
    exact Nat.le_trans hstep2 hstep3
  exact Nat.le_of_mul_le_mul_left hmul hq1

/-! ## Section 3: General Finite-to-Asymptotic Bridge & Polylog Sublinearity -/

/-- General finite-to-asymptotic bridge for `O(1)` error:
    if `q > 0` and `∀ N, q * countUpTo A N ≤ p * N + K`,
    then `HasAsymptoticUpperDensityLe A p q`. -/
theorem asymptotic_upper_density_of_linear_bound
    (A : Nat → Bool) (p q K : Nat)
    (hq : q > 0)
    (hbound : ∀ N : Nat, q * countUpTo A N ≤ p * N + K) :
    HasAsymptoticUpperDensityLe A p q := by
  refine ⟨hq, ?_⟩
  intro epsN epsD hepsN hepsD
  refine ⟨K * epsD, ?_⟩
  intro N hN
  have h1 := hbound N
  have h2 : epsD * (q * countUpTo A N) ≤ epsD * (p * N + K) :=
    Nat.mul_le_mul_left epsD h1
  have hqe : 1 ≤ q * epsN := Nat.mul_pos hq hepsN
  have h3 : K * epsD ≤ q * epsN * N := by
    calc K * epsD ≤ N := hN
      _ = 1 * N := (Nat.one_mul N).symm
      _ ≤ (q * epsN) * N := Nat.mul_le_mul_right N hqe
  calc q * epsD * countUpTo A N
      = epsD * (q * countUpTo A N) := by grind
    _ ≤ epsD * (p * N + K) := h2
    _ = p * epsD * N + K * epsD := by grind
    _ ≤ p * epsD * N + q * epsN * N := Nat.add_le_add_left h3 _
    _ = (p * epsD + q * epsN) * N := by grind

/-- General finite-to-asymptotic bridge for any sublinear `o(N)` error `E(N)`. -/
theorem asymptotic_upper_density_of_sublinear_error
    (A : Nat → Bool) (p q : Nat) (E : Nat → Nat)
    (hq : q > 0)
    (hbound : ∀ N : Nat, q * countUpTo A N ≤ p * N + E N)
    (hsub : ∀ C : Nat, ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 → C * E N ≤ N) :
    HasAsymptoticUpperDensityLe A p q := by
  refine ⟨hq, ?_⟩
  intro epsN epsD hepsN hepsD
  rcases hsub epsD with ⟨N0, hN0⟩
  refine ⟨N0, ?_⟩
  intro N hN
  have h1 := hbound N
  have h2 : epsD * (q * countUpTo A N) ≤ epsD * (p * N + E N) :=
    Nat.mul_le_mul_left epsD h1
  have hqe : 1 ≤ q * epsN := Nat.mul_pos hq hepsN
  have h3 : epsD * E N ≤ q * epsN * N := by
    calc epsD * E N ≤ N := hN0 N hN
      _ = 1 * N := (Nat.one_mul N).symm
      _ ≤ (q * epsN) * N := Nat.mul_le_mul_right N hqe
  calc q * epsD * countUpTo A N
      = epsD * (q * countUpTo A N) := by grind
    _ ≤ epsD * (p * N + E N) := h2
    _ = p * epsD * N + epsD * E N := by grind
    _ ≤ p * epsD * N + q * epsN * N := Nat.add_le_add_left h3 _
    _ = (p * epsD + q * epsN) * N := by grind

/-- Number of divisions by `b ≥ 2` needed to reach `0` (`⌊log_b X⌋ + 1` for `X ≥ 1`). -/
def logSteps (b : Nat) (hb : 2 ≤ b) (X : Nat) : Nat :=
  if h : X = 0 then 0 else 1 + logSteps b hb (X / b)
termination_by X
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by omega)

theorem logSteps_zero (b : Nat) (hb : 2 ≤ b) : logSteps b hb 0 = 0 := by
  unfold logSteps; simp

theorem logSteps_pos_eq (b : Nat) (hb : 2 ≤ b) {X : Nat} (hX : 0 < X) :
    logSteps b hb X = 1 + logSteps b hb (X / b) := by
  conv => lhs; unfold logSteps
  have hne : X ≠ 0 := Nat.ne_of_gt hX
  simp [hne]

theorem logSteps_mono (b : Nat) (hb : 2 ≤ b) :
    ∀ X Y : Nat, X ≤ Y → logSteps b hb X ≤ logSteps b hb Y := by
  intro X
  induction X using Nat.strongRecOn with
  | ind X ih =>
      intro Y hXY
      cases Nat.eq_zero_or_pos X with
      | inl h0 =>
          subst h0
          rw [logSteps_zero]
          exact Nat.zero_le _
      | inr hXpos =>
          have hYpos : 0 < Y := Nat.lt_of_lt_of_le hXpos hXY
          rw [logSteps_pos_eq b hb hXpos, logSteps_pos_eq b hb hYpos]
          have hdiv_lt : X / b < X := Nat.div_lt_self hXpos (by omega)
          have hdiv_le : X / b ≤ Y / b := Nat.div_le_div_right hXY
          have := ih (X / b) hdiv_lt (Y / b) hdiv_le
          omega

theorem logSteps_le_logSteps_two (b : Nat) (hb : 2 ≤ b) :
    ∀ X : Nat, logSteps b hb X ≤ logSteps 2 (by omega) X := by
  intro X
  induction X using Nat.strongRecOn with
  | ind X ih =>
      cases Nat.eq_zero_or_pos X with
      | inl h0 =>
          subst h0
          simp [logSteps_zero]
      | inr hXpos =>
          rw [logSteps_pos_eq b hb hXpos, logSteps_pos_eq 2 (by omega) hXpos]
          have hdiv_lt : X / b < X := Nat.div_lt_self hXpos (by omega)
          have hdiv_le : X / b ≤ X / 2 := Nat.div_le_div_left hb (by omega)
          have h1 := ih (X / b) hdiv_lt
          have h2 := logSteps_mono 2 (by omega) (X / b) (X / 2) hdiv_le
          omega

theorem pow_two_logSteps_pred_le :
    ∀ X : Nat, 1 ≤ X → 2 ^ (logSteps 2 (by omega) X - 1) ≤ X := by
  intro X
  induction X using Nat.strongRecOn with
  | ind X ih =>
      intro hX
      by_cases hX1 : X = 1
      · subst hX1
        have hL : logSteps 2 (by omega) 1 = 1 := by
          rw [logSteps_pos_eq 2 (by omega) (by omega), logSteps_zero]
        rw [hL]
        decide
      · have hX2 : 2 ≤ X := by omega
        have hdiv_pos : 1 ≤ X / 2 := by omega
        have hdiv_lt : X / 2 < X := Nat.div_lt_self (by omega) (by omega)
        have hL_div_pos : 1 ≤ logSteps 2 (by omega) (X / 2) := by
          rw [logSteps_pos_eq 2 (by omega) (by omega)]
          omega
        have hL : logSteps 2 (by omega) X = 1 + logSteps 2 (by omega) (X / 2) :=
          logSteps_pos_eq 2 (by omega) (by omega)
        have hsub : logSteps 2 (by omega) X - 1 = (logSteps 2 (by omega) (X / 2) - 1) + 1 := by
          omega
        rw [hsub, Nat.pow_succ]
        have hih := ih (X / 2) hdiv_lt hdiv_pos
        have h2 : 2 ^ (logSteps 2 (by omega) (X / 2) - 1) * 2 ≤ (X / 2) * 2 :=
          Nat.mul_le_mul_right 2 hih
        omega

theorem lt_pow_two_logSteps :
    ∀ X : Nat, X < 2 ^ (logSteps 2 (by omega) X) := by
  intro X
  induction X using Nat.strongRecOn with
  | ind X ih =>
      cases Nat.eq_zero_or_pos X with
      | inl h0 =>
          subst h0
          rw [logSteps_zero]
          decide
      | inr hXpos =>
          rw [logSteps_pos_eq 2 (by omega) hXpos, Nat.add_comm, Nat.pow_succ]
          have hih := ih (X / 2) (Nat.div_lt_self hXpos (by omega))
          omega

theorem id_le_pow_two : ∀ m : Nat, m ≤ 2 ^ m
  | 0 => by decide
  | m + 1 => by
      have ih := id_le_pow_two m
      rw [Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ m := Nat.pow_pos (by omega)
      omega

theorem pow_two_lt_imp_lt {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hle : b ≤ a := by omega
    have hpow : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hle
    omega

/-- Pure-`Nat` proof that `C * (logSteps 2 N)^k ≤ N` for all sufficiently large `N`. -/
theorem polylog_sublinear (k C : Nat) :
    ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 → C * (logSteps 2 (by omega) N) ^ k ≤ N := by
  let T : Nat := max 1 (C * (2 * (k + 1)) ^ k)
  let N0 : Nat := 2 ^ ((k + 1) * T)
  refine ⟨N0, ?_⟩
  intro N hN
  have hN0_pos : 1 ≤ N0 := Nat.pow_pos (by omega)
  have hN_pos : 1 ≤ N := Nat.le_trans hN0_pos hN
  let L : Nat := logSteps 2 (by omega) N
  have hlt : 2 ^ ((k + 1) * T) < 2 ^ L := Nat.lt_of_le_of_lt hN (lt_pow_two_logSteps N)
  have hL_gt : (k + 1) * T < L := pow_two_lt_imp_lt hlt
  have hL_ge : (k + 1) * T ≤ L - 1 := by omega
  let t : Nat := (L - 1) / (k + 1)
  have ht_ge_T : T ≤ t := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hL_ge)
  have ht_ge_1 : 1 ≤ t := Nat.le_trans (Nat.le_max_left _ _) ht_ge_T
  have ht_ge_C : C * (2 * (k + 1)) ^ k ≤ t := Nat.le_trans (Nat.le_max_right _ _) ht_ge_T
  have hL_le : L ≤ 2 * (k + 1) * t := by
    have hrem : (L - 1) < (k + 1) * (t + 1) := by
      have hdiv := Nat.div_add_mod (L - 1) (k + 1)
      have hmod := Nat.mod_lt (L - 1) (show 0 < k + 1 by omega)
      have h1 : (k + 1) * t + (L - 1) % (k + 1) = L - 1 := hdiv
      have h2 : (k + 1) * (t + 1) = (k + 1) * t + (k + 1) := Nat.mul_succ (k + 1) t
      omega
    have hL_le1 : L ≤ (k + 1) * (t + 1) := by omega
    have h2t : t + 1 ≤ 2 * t := by omega
    calc L ≤ (k + 1) * (t + 1) := hL_le1
      _ ≤ (k + 1) * (2 * t) := Nat.mul_le_mul_left (k + 1) h2t
      _ = 2 * (k + 1) * t := by grind
  have hstep1 : C * L ^ k ≤ t ^ (k + 1) := by
    calc C * L ^ k
        ≤ C * (2 * (k + 1) * t) ^ k := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hL_le k)
      _ = C * ((2 * (k + 1)) ^ k * t ^ k) := by rw [Nat.mul_pow]
      _ = (C * (2 * (k + 1)) ^ k) * t ^ k := by rw [Nat.mul_assoc]
      _ ≤ t * t ^ k := Nat.mul_le_mul_right (t ^ k) ht_ge_C
      _ = t ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hstep2 : t ^ (k + 1) ≤ 2 ^ (L - 1) := by
    have ht_pow : t ^ (k + 1) ≤ (2 ^ t) ^ (k + 1) := Nat.pow_le_pow_left (id_le_pow_two t) (k + 1)
    have hmul_le : t * (k + 1) ≤ L - 1 := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le (L - 1) (k + 1)
    calc t ^ (k + 1)
        ≤ (2 ^ t) ^ (k + 1) := ht_pow
      _ = 2 ^ (t * (k + 1)) := (Nat.pow_mul 2 t (k + 1)).symm
      _ ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by omega) hmul_le
  exact Nat.le_trans hstep1 (Nat.le_trans hstep2 (pow_two_logSteps_pred_le N hN_pos))

/-! ## Section 4: Exact Periodic Counting & Coprime Residue Counting -/

/-- Exact periodicity of `countUpTo` for any predicate with period `M`. -/
theorem countUpTo_add_period (P : Nat → Bool) (M : Nat)
    (hper : ∀ k : Nat, P (k + M) = P k) :
    ∀ X : Nat, countUpTo P (X + M) = countUpTo P X + countUpTo P M
  | 0 => by simp [countUpTo_zero]
  | X + 1 => by
      have ih := countUpTo_add_period P M hper X
      have hsucc : X + 1 + M = (X + M) + 1 := by omega
      rw [hsucc, countUpTo_succ, countUpTo_succ, ih]
      have hp : P (X + M + 1) = P (X + 1) := by
        have h1 : X + M + 1 = (X + 1) + M := by omega
        rw [h1, hper (X + 1)]
      rw [hp]
      omega

theorem countUpTo_mul_period (P : Nat → Bool) (M : Nat)
    (hper : ∀ k : Nat, P (k + M) = P k) :
    ∀ q r : Nat, countUpTo P (q * M + r) = q * countUpTo P M + countUpTo P r
  | 0, r => by simp
  | q + 1, r => by
      have ih := countUpTo_mul_period P M hper q r
      have h1 : (q + 1) * M + r = (q * M + r) + M := by grind
      rw [h1, countUpTo_add_period P M hper (q * M + r), ih]
      grind

theorem periodic_count_div_bound (P : Nat → Bool) (M X : Nat) (hM : M > 0)
    (hper : ∀ k : Nat, P (k + M) = P k) :
    countUpTo P X ≤ countUpTo P M * (X / M + 1) := by
  have hdiv : X = (X / M) * M + X % M := by
    have h := Nat.div_add_mod X M
    rw [Nat.mul_comm] at h
    exact h.symm
  have hrem_le : X % M ≤ M := Nat.le_of_lt (Nat.mod_lt X hM)
  have hcnt : countUpTo P X = (X / M) * countUpTo P M + countUpTo P (X % M) := by
    conv => lhs; rw [hdiv]
    exact countUpTo_mul_period P M hper (X / M) (X % M)
  have hrem_cnt : countUpTo P (X % M) ≤ countUpTo P M := countUpTo_mono P hrem_le
  rw [hcnt]
  grind

/-- General linear bound for any periodic predicate `P` with period `M > 0`. -/
theorem periodic_count_linear_bound (P : Nat → Bool) (M X : Nat) (hM : M > 0)
    (hper : ∀ k : Nat, P (k + M) = P k) :
    M * countUpTo P X ≤ countUpTo P M * X + M * countUpTo P M := by
  have hdiv := periodic_count_div_bound P M X hM hper
  have h1 : M * countUpTo P X ≤ M * (countUpTo P M * (X / M + 1)) :=
    Nat.mul_le_mul_left M hdiv
  have h2 : M * (X / M) ≤ X := Nat.mul_div_le X M
  have h3 : countUpTo P M * (M * (X / M)) ≤ countUpTo P M * X :=
    Nat.mul_le_mul_left (countUpTo P M) h2
  calc M * countUpTo P X
      ≤ M * (countUpTo P M * (X / M + 1)) := h1
    _ = countUpTo P M * (M * (X / M)) + M * countUpTo P M := by grind
    _ ≤ countUpTo P M * X + M * countUpTo P M := Nat.add_le_add_right h3 _

/-- Coprime residue predicate `gcd(n, M) = 1`. -/
def coprimePred (M n : Nat) : Bool := decide (Nat.gcd n M = 1)

/-- Number of `b ∈ {1, ..., X}` with `Nat.gcd b M = 1`. -/
def coprimeCount (M X : Nat) : Nat := countUpTo (coprimePred M) X

/-- Euler's totient `φ(M) = coprimeCount M M`. -/
def totient (M : Nat) : Nat := coprimeCount M M

theorem coprimePred_periodic (M k : Nat) : coprimePred M (k + M) = coprimePred M k := by
  simp [coprimePred, Nat.gcd_add_self_left]

theorem coprimeCount_add_period (M X : Nat) :
    coprimeCount M (X + M) = coprimeCount M X + totient M :=
  countUpTo_add_period (coprimePred M) M (coprimePred_periodic M) X

/-- Exact linear bound for coprime residue counting:
    `M * coprimeCount M X ≤ totient M * X + M * totient M`. -/
theorem coprime_count_linear_bound (M X : Nat) (hM : M > 0) :
    M * coprimeCount M X ≤ totient M * X + M * totient M :=
  periodic_count_linear_bound (coprimePred M) M X hM (coprimePred_periodic M)

/-! ## Section 5: Geometric Recurrence Bound & p-adic Valuation -/

/-- Exact counting recurrence when `Q` splits disjointly into `P` (not divisible by `b`)
    and `b`-multiples of `Q`. -/
theorem countUpTo_recurrence_of_mul_split
    (P Q : Nat → Bool) (b : Nat) (hb : 2 ≤ b)
    (hsplit : ∀ n, 1 ≤ n →
      (Q n = true ↔ (P n = true ∧ n % b ≠ 0) ∨ (n % b = 0 ∧ Q (n / b) = true)))
    (hP_not_dvd : ∀ n, 1 ≤ n → P n = true → n % b ≠ 0) :
    ∀ X : Nat, countUpTo Q X = countUpTo P X + countUpTo Q (X / b)
  | 0 => by
      simp [countUpTo_zero]
  | X + 1 => by
      have ih := countUpTo_recurrence_of_mul_split P Q b hb hsplit hP_not_dvd X
      rw [countUpTo_succ, countUpTo_succ, ih]
      by_cases hdvd : (X + 1) % b = 0
      · have hdiv_eq : (X + 1) / b = X / b + 1 := by
          have h1 := Nat.div_add_mod (X + 1) b
          have h2 := Nat.div_add_mod X b
          have hmod_lt : X % b < b := Nat.mod_lt X (by omega)
          have hrem : X % b = b - 1 := by
            have : b * ((X + 1) / b) = b * (X / b) + (X % b + 1) := by omega
            have hlt : X % b + 1 ≤ b := by omega
            have hge : 1 ≤ X % b + 1 := by omega
            have hmul : b * ((X + 1) / b - X / b) = X % b + 1 := by
              rw [Nat.mul_sub]
              omega
            have hdiff_pos : 1 ≤ (X + 1) / b - X / b := by
              by_cases h0 : (X + 1) / b - X / b = 0
              · rw [h0, Nat.mul_zero] at hmul; omega
              · omega
            have : b * 1 ≤ b * ((X + 1) / b - X / b) := Nat.mul_le_mul_left b hdiff_pos
            omega
          have h3 : b * ((X + 1) / b) = b * (X / b + 1) := by
            rw [Nat.mul_succ]; omega
          exact Nat.eq_of_mul_eq_mul_left (by omega) h3
        have hPfalse : P (X + 1) = false := by
          cases hP : P (X + 1)
          · rfl
          · exact absurd hdvd (hP_not_dvd (X + 1) (by omega) hP)
        have hQiff : Q (X + 1) = true ↔ Q (X / b + 1) = true := by
          rw [hsplit (X + 1) (by omega), hdiv_eq]
          simp [hdvd]
        have hQeq : Q (X + 1) = Q (X / b + 1) := by
          cases h1 : Q (X + 1) <;> cases h2 : Q (X / b + 1)
          · rfl
          · exact absurd (hQiff.mpr h2) (by simp [h1])
          · exact absurd (hQiff.mp h1) (by simp [h2])
          · rfl
        rw [hdiv_eq, countUpTo_succ, hPfalse, hQeq]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      · have hdiv_eq : (X + 1) / b = X / b := by
          have h1 := Nat.div_add_mod (X + 1) b
          have h2 := Nat.div_add_mod X b
          have hm1 : (X + 1) % b < b := Nat.mod_lt (X + 1) (by omega)
          have hm2 : X % b < b := Nat.mod_lt X (by omega)
          have hle : X / b ≤ (X + 1) / b := Nat.div_le_div_right (by omega)
          by_cases heq : (X + 1) / b = X / b
          · exact heq
          · have hge : X / b + 1 ≤ (X + 1) / b := by omega
            have : b * (X / b + 1) ≤ b * ((X + 1) / b) := Nat.mul_le_mul_left b hge
            rw [Nat.mul_succ] at this
            omega
        have hQiff : Q (X + 1) = true ↔ P (X + 1) = true := by
          rw [hsplit (X + 1) (by omega)]
          simp [hdvd]
        have hQeq : Q (X + 1) = P (X + 1) := by
          cases h1 : Q (X + 1) <;> cases h2 : P (X + 1)
          · rfl
          · exact absurd (hQiff.mpr h2) (by simp [h1])
          · exact absurd (hQiff.mp h1) (by simp [h2])
          · rfl
        rw [hdiv_eq, hQeq]
        omega

/-- General geometric recurrence bound:
    if `g 0 = 0`, `g X = f X + g (X / b)` for `X > 0`, and `q * f X ≤ p * X + E X`
    with `E` monotone, then
    `q * (b - 1) * g X ≤ p * b * X + (b - 1) * E X * logSteps b hb X`. -/
theorem geometric_recurrence_bound
    (f g E : Nat → Nat) (p q b : Nat) (hb : 2 ≤ b)
    (hg0 : g 0 = 0)
    (hrec : ∀ X, 0 < X → g X = f X + g (X / b))
    (hf : ∀ X, 0 < X → q * f X ≤ p * X + E X)
    (hE_mono : ∀ X Y, X ≤ Y → E X ≤ E Y) :
    ∀ X : Nat, q * (b - 1) * g X ≤ p * b * X + (b - 1) * E X * logSteps b hb X := by
  intro X
  induction X using Nat.strongRecOn with
  | ind X ih =>
      cases Nat.eq_zero_or_pos X with
      | inl h0 =>
          subst h0
          rw [hg0, Nat.mul_zero]
          exact Nat.zero_le _
      | inr hXpos =>
          rw [hrec X hXpos, Nat.mul_add]
          have hfX := hf X hXpos
          have h1 : q * (b - 1) * f X ≤ (b - 1) * p * X + (b - 1) * E X := by
            have := Nat.mul_le_mul_left (b - 1) hfX
            grind
          have hdiv_lt : X / b < X := Nat.div_lt_self hXpos (by omega)
          have hih := ih (X / b) hdiv_lt
          have hb_div : b * (X / b) ≤ X := Nat.mul_div_le X b
          have hE_le : E (X / b) ≤ E X := hE_mono (X / b) X (Nat.div_le_self X b)
          have h2 : q * (b - 1) * g (X / b) ≤
              p * X + (b - 1) * E X * logSteps b hb (X / b) := by
            have h2a : p * b * (X / b) ≤ p * X := by
              rw [Nat.mul_assoc]
              exact Nat.mul_le_mul_left p hb_div
            have h2b : (b - 1) * E (X / b) * logSteps b hb (X / b) ≤
                (b - 1) * E X * logSteps b hb (X / b) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (b - 1) hE_le)
            exact Nat.le_trans hih (Nat.add_le_add h2a h2b)
          have hL : logSteps b hb X = 1 + logSteps b hb (X / b) :=
            logSteps_pos_eq b hb hXpos
          have hpb : (b - 1) * p * X + p * X = p * b * X := by
            have hb1 : (b - 1) + 1 = b := by omega
            calc (b - 1) * p * X + p * X
                = ((b - 1) + 1) * (p * X) := by grind
              _ = b * (p * X) := by rw [hb1]
              _ = p * b * X := by grind
          calc q * (b - 1) * f X + q * (b - 1) * g (X / b)
              ≤ ((b - 1) * p * X + (b - 1) * E X) +
                (p * X + (b - 1) * E X * logSteps b hb (X / b)) := Nat.add_le_add h1 h2
            _ = ((b - 1) * p * X + p * X) +
                (b - 1) * E X * (1 + logSteps b hb (X / b)) := by grind
            _ = p * b * X + (b - 1) * E X * logSteps b hb X := by rw [hpb, ← hL]

/-- `p`-adic valuation `vp p hp n` for `p ≥ 2`. -/
def vp (p : Nat) (hp : 2 ≤ p) (n : Nat) : Nat :=
  if h : 0 < n ∧ n % p = 0 then 1 + vp p hp (n / p) else 0
termination_by n
decreasing_by
  exact Nat.div_lt_self h.1 (by omega)

theorem vp_zero (p : Nat) (hp : 2 ≤ p) : vp p hp 0 = 0 := by
  unfold vp; simp

theorem vp_of_mod_ne_zero (p : Nat) (hp : 2 ≤ p) {n : Nat} (h : n % p ≠ 0) :
    vp p hp n = 0 := by
  conv => lhs; unfold vp
  simp [h]

theorem vp_of_mod_eq_zero (p : Nat) (hp : 2 ≤ p) {n : Nat} (hn : 0 < n) (h : n % p = 0) :
    vp p hp n = 1 + vp p hp (n / p) := by
  conv => lhs; unfold vp
  simp [hn, h]

theorem vp_mul_self (p : Nat) (hp : 2 ≤ p) {n : Nat} (hn : 0 < n) :
    vp p hp (p * n) = 1 + vp p hp n := by
  have hpos : 0 < p * n := Nat.mul_pos (by omega) hn
  have hmod : (p * n) % p = 0 := Nat.mul_mod_right p n
  rw [vp_of_mod_eq_zero p hp hpos hmod, Nat.mul_div_cancel_left n (by omega)]

theorem vp_mul_pow_self (p : Nat) (hp : 2 ≤ p) :
    ∀ (k n : Nat), 0 < n → vp p hp (p ^ k * n) = k + vp p hp n
  | 0, n, _ => by simp
  | k + 1, n, hn => by
      have h1 : p ^ (k + 1) * n = p * (p ^ k * n) := by
        rw [Nat.pow_succ]; grind
      rw [h1, vp_mul_self p hp (Nat.mul_pos (Nat.pow_pos (by omega)) hn),
          vp_mul_pow_self p hp k n hn]
      omega

theorem vp_mul_coprime_factor (p c : Nat) (hp : 2 ≤ p) (hc : 0 < c)
    (hcop : ∀ m, (c * m) % p = 0 ↔ m % p = 0) :
    ∀ n : Nat, vp p hp (c * n) = vp p hp n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases Nat.eq_zero_or_pos n with
      | inl h0 =>
          subst h0
          simp [vp_zero]
      | inr hn =>
          by_cases hmod : n % p = 0
          · have hcmod : (c * n) % p = 0 := (hcop n).mpr hmod
            have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
            rw [vp_of_mod_eq_zero p hp (Nat.mul_pos hc hn) hcmod,
                vp_of_mod_eq_zero p hp hn hmod,
                Nat.mul_div_assoc c hdvd,
                ih (n / p) (Nat.div_lt_self hn (by omega))]
          · have hcmod : (c * n) % p ≠ 0 := fun h => hmod ((hcop n).mp h)
            rw [vp_of_mod_ne_zero p hp hcmod, vp_of_mod_ne_zero p hp hmod]

theorem pow_vp_dvd (p : Nat) (hp : 2 ≤ p) :
    ∀ n : Nat, 0 < n → p ^ (vp p hp n) ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hn
      by_cases hmod : n % p = 0
      · rw [vp_of_mod_eq_zero p hp hn hmod]
        have hdiv_pos : 0 < n / p := by
          cases Nat.eq_zero_or_pos (n / p) with
          | inl h0 =>
              have hdm := Nat.div_add_mod n p
              rw [h0, Nat.mul_zero, hmod] at hdm
              omega
          | inr h => exact h
        have hih := ih (n / p) (Nat.div_lt_self hn (by omega)) hdiv_pos
        rcases hih with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have h1 : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
        calc n = p * (n / p) := h1.symm
          _ = p * (p ^ vp p hp (n / p) * k) := congrArg (p * ·) hk
          _ = p ^ (1 + vp p hp (n / p)) * k := by rw [Nat.add_comm, Nat.pow_succ]; grind
      · rw [vp_of_mod_ne_zero p hp hmod, Nat.pow_zero]
        exact Nat.one_dvd n

theorem pow_le_vp_dvd (p : Nat) (hp : 2 ≤ p) {n k : Nat} (hn : 0 < n) (hk : k ≤ vp p hp n) :
    p ^ k ∣ n := by
  have h1 : p ^ k ∣ p ^ vp p hp n := Nat.pow_dvd_pow p hk
  exact Nat.dvd_trans h1 (pow_vp_dvd p hp n hn)

theorem vp_ge_of_pow_dvd (p : Nat) (hp : 2 ≤ p) :
    ∀ (k n : Nat), 0 < n → p ^ k ∣ n → k ≤ vp p hp n
  | 0, _, _, _ => Nat.zero_le _
  | k + 1, n, hn, hdvd => by
      rcases hdvd with ⟨m, hm⟩
      have hm_pos : 0 < m := by
        cases Nat.eq_zero_or_pos m with
        | inl h0 => subst h0; simp at hm; omega
        | inr h => exact h
      rw [hm, vp_mul_pow_self p hp (k + 1) m hm_pos]
      omega

/-! ## Section 6: General Divisor-Block Counting & Abel Summation -/

/-- Sum of `f b` over `b ∈ {1, ..., N}` with `B b = true`. -/
def sumOver (B : Nat → Bool) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | N + 1, f => sumOver B N f + if B (N + 1) then f (N + 1) else 0

theorem sumOver_mono (B : Nat → Bool) (f g : Nat → Nat) :
    ∀ N : Nat, (∀ b, 1 ≤ b → b ≤ N → B b = true → f b ≤ g b) →
      sumOver B N f ≤ sumOver B N g
  | 0, _ => Nat.le_refl 0
  | N + 1, hfg => by
      have ih := sumOver_mono B f g N (fun b hb1 hb2 hB => hfg b hb1 (by omega) hB)
      unfold sumOver
      cases hB : B (N + 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih
      · simp only [↓reduceIte]
        exact Nat.add_le_add ih (hfg (N + 1) (by omega) (Nat.le_refl _) hB)

theorem sumOver_mono_strict_at (B : Nat → Bool) (f g : Nat → Nat) :
    ∀ N b0 : Nat, 1 ≤ b0 → b0 ≤ N → B b0 = true →
      (∀ b, 1 ≤ b → b ≤ N → B b = true → f b ≤ g b) →
      f b0 + 1 ≤ g b0 →
      sumOver B N f + 1 ≤ sumOver B N g
  | 0, _, hb0, hle, _, _, _ => by omega
  | N + 1, b0, hb0, hle, hBb0, hfg, hstrict => by
      unfold sumOver
      by_cases heq : b0 = N + 1
      · subst heq
        have ih := sumOver_mono B f g N (fun b hb1 hb2 hB => hfg b hb1 (by omega) hB)
        simp only [hBb0, ↓reduceIte]
        omega
      · have ih := sumOver_mono_strict_at B f g N b0 hb0 (by omega) hBb0
          (fun b hb1 hb2 hB => hfg b hb1 (by omega) hB) hstrict
        cases hB : B (N + 1)
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ih
        · have hN1 := hfg (N + 1) (by omega) (Nat.le_refl _) hB
          simp only [↓reduceIte]
          omega

theorem sumOver_add (B : Nat → Bool) (f g : Nat → Nat) :
    ∀ N : Nat, sumOver B N (fun b => f b + g b) = sumOver B N f + sumOver B N g
  | 0 => rfl
  | N + 1 => by
      have ih := sumOver_add B f g N
      unfold sumOver
      rw [ih]
      cases B (N + 1) <;> simp <;> omega

theorem sumOver_const_mul (B : Nat → Bool) (c : Nat) (f : Nat → Nat) :
    ∀ N : Nat, sumOver B N (fun b => c * f b) = c * sumOver B N f
  | 0 => by simp [sumOver]
  | N + 1 => by
      have ih := sumOver_const_mul B c f N
      unfold sumOver
      rw [ih]
      cases B (N + 1) <;> simp [Nat.mul_add]

theorem sumOver_indicator_le (B : Nat → Bool) (d : Nat) (hd : 0 < d) :
    ∀ N M : Nat, M ≤ N →
      sumOver B M (fun b => if b * d ≤ N then 1 else 0) = countUpTo B (min M (N / d))
  | _, 0, _ => by simp [sumOver, countUpTo_zero]
  | N, M + 1, hle => by
      have ih := sumOver_indicator_le B d hd N M (by omega)
      unfold sumOver
      rw [ih]
      by_cases hbd : (M + 1) * d ≤ N
      · have hdiv : M + 1 ≤ N / d := (Nat.le_div_iff_mul_le hd).mpr hbd
        have hm1 : min (M + 1) (N / d) = M + 1 := Nat.min_eq_left hdiv
        have hm2 : min M (N / d) = M := Nat.min_eq_left (by omega)
        rw [hm1, hm2, countUpTo_succ]
        simp [hbd]
      · have hdiv : N / d ≤ M := by
          by_cases h : M + 1 ≤ N / d
          · exact absurd ((Nat.le_div_iff_mul_le hd).mp h) hbd
          · omega
        have hm1 : min (M + 1) (N / d) = N / d := Nat.min_eq_right (by omega)
        have hm2 : min M (N / d) = N / d := Nat.min_eq_right hdiv
        rw [hm1, hm2]
        simp [hbd]

/-- Fiber count of `A` on the divisor block `b · divs` truncated at `N`. -/
def fiberCount (A : Nat → Bool) (divs : List Nat) (N b : Nat) : Nat :=
  (divs.filter (fun d => decide (b * d ≤ N) && A (b * d))).length

theorem filter_length_le_of_imp {α : Type} (p q : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, p x = true → q x = true) →
      (xs.filter p).length ≤ (xs.filter q).length
  | [], _ => Nat.le_refl 0
  | x :: xs, himp => by
      have ih := filter_length_le_of_imp p q xs (fun y hy => himp y (by simp [hy]))
      cases hp : p x
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
        cases q x <;> simp <;> omega
      · have hq : q x = true := himp x (by simp) hp
        simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons]
        omega

theorem filter_length_strict_of_imp {α : Type} (p q : α → Bool) :
    ∀ (xs : List α) (x0 : α), x0 ∈ xs → p x0 = false → q x0 = true →
      (∀ x ∈ xs, p x = true → q x = true) →
      (xs.filter p).length + 1 ≤ (xs.filter q).length
  | [], _, hmem, _, _, _ => by simp at hmem
  | x :: xs, x0, hmem, hp0, hq0, himp => by
      rcases List.mem_cons.mp hmem with rfl | htail
      · have ih := filter_length_le_of_imp p q xs (fun y hy => himp y (by simp [hy]))
        simp only [List.filter_cons, hp0, Bool.false_eq_true, ↓reduceIte, hq0, List.length_cons]
        omega
      · have ih := filter_length_strict_of_imp p q xs x0 htail hp0 hq0
          (fun y hy => himp y (by simp [hy]))
        cases hp : p x
        · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
          cases q x <;> simp <;> omega
        · have hq : q x = true := himp x (by simp) hp
          simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons]
          omega

/-- Fiber-partition upper bound: if every `n ∈ [1, N]` with `A n = true` admits
    at least one representation `n = b * d` with `B b = true` and `d ∈ divs`,
    then `countUpTo A N ≤ sumOver B N (fiberCount A divs N)`. -/
theorem countUpTo_le_sumOver_fiberCount
    (A B : Nat → Bool) (divs : List Nat)
    (hdivs_pos : ∀ d ∈ divs, 0 < d) :
    ∀ N : Nat,
      (∀ n, 1 ≤ n → n ≤ N → A n = true → ∃ b d, 1 ≤ b ∧ B b = true ∧ d ∈ divs ∧ n = b * d) →
      countUpTo A N ≤ sumOver B N (fiberCount A divs N)
  | 0, _ => Nat.le_refl 0
  | N + 1, hcover => by
      have ih := countUpTo_le_sumOver_fiberCount A B divs hdivs_pos N
        (fun n hn1 hn2 hAn => hcover n hn1 (by omega) hAn)
      rw [countUpTo_succ]
      have hmono_pt : ∀ b, 1 ≤ b → b ≤ N → B b = true →
          fiberCount A divs N b ≤ fiberCount A divs (N + 1) b := by
        intro b _ _ _
        unfold fiberCount
        apply filter_length_le_of_imp
        intro d _ h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        exact ⟨by omega, h.2⟩
      cases hA : A (N + 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have h1 := sumOver_mono B (fiberCount A divs N) (fiberCount A divs (N + 1)) N hmono_pt
        have h2 : sumOver B N (fiberCount A divs (N + 1)) ≤
            sumOver B (N + 1) (fiberCount A divs (N + 1)) :=
          Nat.le_add_right _ _
        exact Nat.le_trans ih (Nat.le_trans h1 h2)
      · simp only [↓reduceIte]
        rcases hcover (N + 1) (by omega) (Nat.le_refl _) hA with ⟨b0, d0, hb0, hBb0, hd0, heq⟩
        have hd0_pos : 0 < d0 := hdivs_pos d0 hd0
        have hb0_le : b0 ≤ N + 1 := by
          have : b0 * 1 ≤ b0 * d0 := Nat.mul_le_mul_left b0 hd0_pos
          omega
        by_cases hb0_eq : b0 = N + 1
        · subst hb0_eq
          have h1 := sumOver_mono B (fiberCount A divs N) (fiberCount A divs (N + 1)) N hmono_pt
          have hfc_pos : 1 ≤ fiberCount A divs (N + 1) (N + 1) := by
            unfold fiberCount
            have hmem_filt : d0 ∈ divs.filter (fun d => decide ((N + 1) * d ≤ N + 1) && A ((N + 1) * d)) := by
              rw [List.mem_filter]
              refine ⟨hd0, ?_⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by omega, by rw [← heq]; exact hA⟩
            cases hlist : divs.filter (fun d => decide ((N + 1) * d ≤ N + 1) && A ((N + 1) * d)) with
            | nil => rw [hlist] at hmem_filt; simp at hmem_filt
            | cons _ _ => simp
          unfold sumOver
          simp only [hBb0, ↓reduceIte]
          omega
        · have hb0_le_N : b0 ≤ N := by omega
          have hstrict : fiberCount A divs N b0 + 1 ≤ fiberCount A divs (N + 1) b0 := by
            unfold fiberCount
            apply filter_length_strict_of_imp _ _ divs d0 hd0
            · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
              left; omega
            · simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by omega, by rw [← heq]; exact hA⟩
            · intro d _ h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
              exact ⟨by omega, h.2⟩
          have h1 := sumOver_mono_strict_at B (fiberCount A divs N) (fiberCount A divs (N + 1))
            N b0 hb0 hb0_le_N hBb0 hmono_pt hstrict
          have h2 : sumOver B N (fiberCount A divs (N + 1)) ≤
              sumOver B (N + 1) (fiberCount A divs (N + 1)) :=
            Nat.le_add_right _ _
          omega

/-- Telescopic evaluation of an increment profile `prof : List (Nat × Nat)` = `[(d_i, Δ_i)]`. -/
def telescopicEval : List (Nat × Nat) → Nat → Nat → Nat
  | [], _, _ => 0
  | (d, delta) :: rest, N, b =>
      (if b * d ≤ N then delta else 0) + telescopicEval rest N b

/-- Weighted base count `∑_{(d, Δ) ∈ prof} Δ * countUpTo B (N / d)`. -/
def weightedCount (B : Nat → Bool) : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (d, delta) :: rest, N => delta * countUpTo B (N / d) + weightedCount B rest N

theorem sumOver_telescopicEval (B : Nat → Bool) (N : Nat) :
    ∀ (prof : List (Nat × Nat)), (∀ p ∈ prof, 0 < p.1) →
      sumOver B N (telescopicEval prof N) = weightedCount B prof N
  | [], _ => by
      unfold weightedCount
      have h0 : ∀ M, sumOver B M (fun _ => 0) = 0 := by
        intro M; induction M with
        | zero => rfl
        | succ M ih => unfold sumOver; rw [ih]; cases B (M + 1) <;> simp
      exact h0 N
  | (d, delta) :: rest, hpos => by
      have hd : 0 < d := hpos (d, delta) (by simp)
      have hrest : ∀ p ∈ rest, 0 < p.1 := fun p hp => hpos p (by simp [hp])
      have ih := sumOver_telescopicEval B N rest hrest
      have hfn : telescopicEval ((d, delta) :: rest) N =
          fun b => delta * (if b * d ≤ N then 1 else 0) + telescopicEval rest N b := by
        funext b
        show (if b * d ≤ N then delta else 0) + telescopicEval rest N b =
             delta * (if b * d ≤ N then 1 else 0) + telescopicEval rest N b
        split <;> simp
      rw [hfn, sumOver_add, sumOver_const_mul,
          sumOver_indicator_le B d hd N N (Nat.le_refl N), ih]
      have hmin : min N (N / d) = N / d := Nat.min_eq_right (Nat.div_le_self N d)
      rw [hmin]
      rfl

/-- Exact Abel summation theorem for divisor-block fibers. -/
theorem abel_summation_fiber_bound
    (A B : Nat → Bool) (divs : List Nat) (prof : List (Nat × Nat)) (N : Nat)
    (hdivs_pos : ∀ d ∈ divs, 0 < d)
    (hprof_pos : ∀ p ∈ prof, 0 < p.1)
    (hcover : ∀ n, 1 ≤ n → n ≤ N → A n = true → ∃ b d, 1 ≤ b ∧ B b = true ∧ d ∈ divs ∧ n = b * d)
    (hprof : ∀ b, 1 ≤ b → b ≤ N → B b = true → fiberCount A divs N b ≤ telescopicEval prof N b) :
    countUpTo A N ≤ weightedCount B prof N := by
  have h1 := countUpTo_le_sumOver_fiberCount A B divs hdivs_pos N hcover
  have h2 := sumOver_mono B (fiberCount A divs N) (telescopicEval prof N) N hprof
  rw [sumOver_telescopicEval B N prof hprof_pos] at h2
  exact Nat.le_trans h1 h2

/-- Cleared-denominator profile numerator `∑_{(d, Δ) ∈ prof} Δ * (D / d)`. -/
def profileWeightedNum (D : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (d, delta) :: rest => delta * (D / d) + profileWeightedNum D rest

/-- Sum of profile increments `∑_{(d, Δ) ∈ prof} Δ`. -/
def profileDeltaSum : List (Nat × Nat) → Nat
  | [] => 0
  | (_, delta) :: rest => delta + profileDeltaSum rest

/-- Substituting a base-set counting bound `qB * countUpTo B X ≤ pB * X + E X`
    into `weightedCount B prof N` yields an exact finite-`N` linear bound! -/
theorem weightedCount_linear_bound
    (B : Nat → Bool) (pB qB D : Nat) (E : Nat → Nat)
    (hB : ∀ X, qB * countUpTo B X ≤ pB * X + E X)
    (hE_mono : ∀ X Y, X ≤ Y → E X ≤ E Y) :
    ∀ (prof : List (Nat × Nat)),
      (∀ p ∈ prof, 0 < p.1 ∧ p.1 ∣ D) →
      ∀ N : Nat,
        qB * D * weightedCount B prof N ≤
          pB * profileWeightedNum D prof * N + profileDeltaSum prof * D * E N
  | [], _, _ => by
      simp [weightedCount, profileWeightedNum, profileDeltaSum]
  | (d, delta) :: rest, hdiv, N => by
      have hd_pos : 0 < d := (hdiv (d, delta) (by simp)).1
      have hd_dvd : d ∣ D := (hdiv (d, delta) (by simp)).2
      have hrest := weightedCount_linear_bound B pB qB D E hB hE_mono rest
        (fun p hp => hdiv p (by simp [hp])) N
      unfold weightedCount profileWeightedNum profileDeltaSum
      have hD_eq : d * (D / d) = D := Nat.mul_div_cancel' hd_dvd
      have hBX := hB (N / d)
      have hdN : d * (N / d) ≤ N := Nat.mul_div_le N d
      have hEN : E (N / d) ≤ E N := hE_mono (N / d) N (Nat.div_le_self N d)
      have hterm : qB * D * (delta * countUpTo B (N / d)) ≤
          pB * (delta * (D / d)) * N + delta * D * E N := by
        have hstep1 : qB * D * (delta * countUpTo B (N / d)) =
            delta * (D / d) * d * (qB * countUpTo B (N / d)) := by
          calc qB * D * (delta * countUpTo B (N / d))
              = qB * (d * (D / d)) * (delta * countUpTo B (N / d)) := by rw [hD_eq]
            _ = delta * (D / d) * d * (qB * countUpTo B (N / d)) := by grind
        rw [hstep1]
        have hstep2 : delta * (D / d) * d * (qB * countUpTo B (N / d)) ≤
            delta * (D / d) * d * (pB * (N / d) + E (N / d)) :=
          Nat.mul_le_mul_left _ hBX
        have hstep3a : delta * (D / d) * d * (pB * (N / d)) ≤ pB * (delta * (D / d)) * N := by
          calc delta * (D / d) * d * (pB * (N / d))
              = pB * (delta * (D / d)) * (d * (N / d)) := by grind
            _ ≤ pB * (delta * (D / d)) * N := Nat.mul_le_mul_left _ hdN
        have hstep3b : delta * (D / d) * d * E (N / d) ≤ delta * D * E N := by
          calc delta * (D / d) * d * E (N / d)
              = delta * (d * (D / d)) * E (N / d) := by grind
            _ = delta * D * E (N / d) := by rw [hD_eq]
            _ ≤ delta * D * E N := Nat.mul_le_mul_left _ hEN
        calc delta * (D / d) * d * (qB * countUpTo B (N / d))
            ≤ delta * (D / d) * d * (pB * (N / d) + E (N / d)) := hstep2
          _ = delta * (D / d) * d * (pB * (N / d)) + delta * (D / d) * d * E (N / d) := by
                rw [Nat.mul_add]
          _ ≤ pB * (delta * (D / d)) * N + delta * D * E N := Nat.add_le_add hstep3a hstep3b
      calc qB * D * (delta * countUpTo B (N / d) + weightedCount B rest N)
          = qB * D * (delta * countUpTo B (N / d)) + qB * D * weightedCount B rest N := by
              rw [Nat.mul_add]
        _ ≤ (pB * (delta * (D / d)) * N + delta * D * E N) +
            (pB * profileWeightedNum D rest * N + profileDeltaSum rest * D * E N) :=
              Nat.add_le_add hterm hrest
        _ = pB * (delta * (D / d) + profileWeightedNum D rest) * N +
            (delta + profileDeltaSum rest) * D * E N := by grind

/-- General Finite-N Divisor-Block Linear Bound with coprime fibers (`gcd(n / gcd(n, M), M) = 1`)
    and periodic uncovered elements modulo `Q > 0`.
    Gives an exact `O(1)`-error linear bound in pure `Nat` arithmetic! -/
def coveredByMod (M n : Nat) : Bool :=
  decide (Nat.gcd (n / Nat.gcd n M) M = 1)

theorem coveredByMod_decomp (M n : Nat) (hM : M > 0) (hn : 1 ≤ n)
    (hcov : coveredByMod M n = true) :
    let d := Nat.gcd n M
    let b := n / d
    1 ≤ b ∧ coprimePred M b = true ∧ 0 < d ∧ d ∣ M ∧ n = b * d := by
  unfold coveredByMod at hcov
  simp only [decide_eq_true_eq] at hcov
  have hd_pos : 0 < Nat.gcd n M := Nat.gcd_pos_of_pos_right n hM
  have hd_dvd_n : Nat.gcd n M ∣ n := Nat.gcd_dvd_left n M
  have hd_dvd_M : Nat.gcd n M ∣ M := Nat.gcd_dvd_right n M
  have hmul : (n / Nat.gcd n M) * Nat.gcd n M = n := Nat.div_mul_cancel hd_dvd_n
  have hb_pos : 1 ≤ n / Nat.gcd n M := by
    cases Nat.eq_zero_or_pos (n / Nat.gcd n M) with
    | inl h0 => rw [h0, Nat.zero_mul] at hmul; omega
    | inr h => exact h
  refine ⟨hb_pos, ?_, hd_pos, hd_dvd_M, hmul.symm⟩
  unfold coprimePred
  simp [hcov]

theorem divisor_block_linear_bound
    (A : Nat → Bool) (M Q : Nat) (divs : List Nat) (prof : List (Nat × Nat))
    (hM : M > 0) (hQ : Q > 0)
    (hdivs : ∀ d, d ∈ divs ↔ 0 < d ∧ d ∣ M)
    (hprof_div : ∀ p ∈ prof, 0 < p.1 ∧ p.1 ∣ M)
    (huncov_per : ∀ k, (!coveredByMod M (k + Q)) = (!coveredByMod M k))
    (hprof : ∀ N b, 1 ≤ b → b ≤ N → coprimePred M b = true →
      fiberCount (fun n => A n && coveredByMod M n) divs N b ≤ telescopicEval prof N b) :
    ∀ N : Nat,
      (M * M * Q) * countUpTo A N ≤
        (totient M * profileWeightedNum M prof * Q +
          M * M * countUpTo (fun n => !coveredByMod M n) Q) * N +
        (profileDeltaSum prof * M * M * totient M * Q +
          M * M * Q * countUpTo (fun n => !coveredByMod M n) Q) := by
  intro N
  have hsplit := countUpTo_split A (coveredByMod M) N
  have hcov_abel : countUpTo (fun n => A n && coveredByMod M n) N ≤
      weightedCount (coprimePred M) prof N := by
    apply abel_summation_fiber_bound (fun n => A n && coveredByMod M n) (coprimePred M) divs prof N
    · intro d hd; exact ((hdivs d).mp hd).1
    · intro p hp; exact (hprof_div p hp).1
    · intro n hn1 _ hAC
      simp only [Bool.and_eq_true] at hAC
      have hd := coveredByMod_decomp M n hM hn1 hAC.2
      exact ⟨n / Nat.gcd n M, Nat.gcd n M, hd.1, hd.2.1, (hdivs _).mpr ⟨hd.2.2.1, hd.2.2.2.1⟩, hd.2.2.2.2⟩
    · intro b hb1 hb2 hB; exact hprof N b hb1 hb2 hB
  have hcov_lin : (M * M) * countUpTo (fun n => A n && coveredByMod M n) N ≤
      totient M * profileWeightedNum M prof * N + profileDeltaSum prof * M * (M * totient M) := by
    have hw := weightedCount_linear_bound (coprimePred M) (totient M) M M (fun _ => M * totient M)
      (fun X => coprime_count_linear_bound M X hM) (fun _ _ _ => Nat.le_refl _) prof hprof_div N
    exact Nat.le_trans (Nat.mul_le_mul_left (M * M) hcov_abel) hw
  have huncov_le : countUpTo (fun n => A n && !coveredByMod M n) N ≤
      countUpTo (fun n => !coveredByMod M n) N := by
    apply countUpTo_le_of_imp
    intro k _ _ h
    simp only [Bool.and_eq_true] at h
    exact h.2
  have huncov_lin : Q * countUpTo (fun n => A n && !coveredByMod M n) N ≤
      countUpTo (fun n => !coveredByMod M n) Q * N + Q * countUpTo (fun n => !coveredByMod M n) Q := by
    have hp := periodic_count_linear_bound (fun n => !coveredByMod M n) Q N hQ huncov_per
    exact Nat.le_trans (Nat.mul_le_mul_left Q huncov_le) hp
  have h1 : (M * M * Q) * countUpTo (fun n => A n && coveredByMod M n) N ≤
      totient M * profileWeightedNum M prof * Q * N +
        profileDeltaSum prof * M * M * totient M * Q := by
    have := Nat.mul_le_mul_right Q hcov_lin
    grind
  have h2 : (M * M * Q) * countUpTo (fun n => A n && !coveredByMod M n) N ≤
      M * M * countUpTo (fun n => !coveredByMod M n) Q * N +
        M * M * Q * countUpTo (fun n => !coveredByMod M n) Q := by
    have := Nat.mul_le_mul_left (M * M) huncov_lin
    grind
  rw [hsplit, Nat.mul_add]
  have hsum := Nat.add_le_add h1 h2
  grind

theorem gcd_add_mul_left (a c M : Nat) : Nat.gcd (a + c * M) M = Nat.gcd a M := by
  induction c with
  | zero => simp
  | succ c ih =>
      have h1 : a + (c + 1) * M = (a + c * M) + M := by grind
      rw [h1, Nat.gcd_add_self_left, ih]

/-- For ANY `M > 0`, `coveredByMod M` is automatically periodic with period `M * M`. -/
theorem coveredByMod_periodic_sq (M : Nat) (hM : M > 0) (k : Nat) :
    coveredByMod M (k + M * M) = coveredByMod M k := by
  unfold coveredByMod
  have hgcd : Nat.gcd (k + M * M) M = Nat.gcd k M := gcd_add_mul_left k M M
  rw [hgcd]
  let d := Nat.gcd k M
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right k hM
  have hd_dvd : d ∣ M := Nat.gcd_dvd_right k M
  have hM_eq : d * (M / d) = M := Nat.mul_div_cancel' hd_dvd
  have hMM : M * M = d * ((M / d) * M) := by
    calc M * M = (d * (M / d)) * M := by rw [hM_eq]
      _ = d * ((M / d) * M) := by rw [Nat.mul_assoc]
  have hdiv : (k + M * M) / d = k / d + (M / d) * M := by
    rw [hMM, Nat.add_mul_div_left k ((M / d) * M) hd_pos]
  simp [hdiv, gcd_add_mul_left (k / d) (M / d) M, d]

/-- Corollary of `divisor_block_linear_bound` using the automatic period `Q = M * M`
    (requiring no manual periodicity proof from the caller). -/
theorem divisor_block_linear_bound_sq
    (A : Nat → Bool) (M : Nat) (divs : List Nat) (prof : List (Nat × Nat))
    (hM : M > 0)
    (hdivs : ∀ d, d ∈ divs ↔ 0 < d ∧ d ∣ M)
    (hprof_div : ∀ p ∈ prof, 0 < p.1 ∧ p.1 ∣ M)
    (hprof : ∀ N b, 1 ≤ b → b ≤ N → coprimePred M b = true →
      fiberCount A divs N b ≤ telescopicEval prof N b) :
    ∀ N : Nat,
      (M * M * (M * M)) * countUpTo A N ≤
        (totient M * profileWeightedNum M prof * (M * M) +
          M * M * countUpTo (fun n => !coveredByMod M n) (M * M)) * N +
        (profileDeltaSum prof * M * M * totient M * (M * M) +
          M * M * (M * M) * countUpTo (fun n => !coveredByMod M n) (M * M)) := by
  apply divisor_block_linear_bound A M (M * M) divs prof hM (Nat.mul_pos hM hM) hdivs hprof_div
  · intro k; rw [coveredByMod_periodic_sq M hM k]
  · intro N b hb1 hb2 hcop
    have hle : fiberCount (fun n => A n && coveredByMod M n) divs N b ≤ fiberCount A divs N b := by
      unfold fiberCount
      apply filter_length_le_of_imp
      intro d _ h
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, h.2.1⟩
    exact Nat.le_trans hle (hprof N b hb1 hb2 hcop)

/-- General Finite-N to Asymptotic Upper Density Theorem via Abel Summation
    over ANY exact fiber base set `B` with a sublinear-error density bound. -/
theorem divisor_block_asymptotic_upper_density
    (A B : Nat → Bool) (divs : List Nat) (prof : List (Nat × Nat))
    (pB qB D : Nat) (E : Nat → Nat)
    (hqB : qB > 0) (hD : D > 0)
    (hdivs_pos : ∀ d ∈ divs, 0 < d)
    (hprof_div : ∀ p ∈ prof, 0 < p.1 ∧ p.1 ∣ D)
    (hcover : ∀ n, 1 ≤ n → ∃ b d, 1 ≤ b ∧ B b = true ∧ d ∈ divs ∧ n = b * d)
    (hprof : ∀ N b, 1 ≤ b → b ≤ N → B b = true → fiberCount A divs N b ≤ telescopicEval prof N b)
    (hB : ∀ X, qB * countUpTo B X ≤ pB * X + E X)
    (hE_mono : ∀ X Y, X ≤ Y → E X ≤ E Y)
    (hE_sub : ∀ C : Nat, ∃ N0 : Nat, ∀ N : Nat, N ≥ N0 → C * E N ≤ N) :
    HasAsymptoticUpperDensityLe A (pB * profileWeightedNum D prof) (qB * D) := by
  apply asymptotic_upper_density_of_sublinear_error A
    (pB * profileWeightedNum D prof) (qB * D) (fun N => profileDeltaSum prof * D * E N)
    (Nat.mul_pos hqB hD)
  · intro N
    have h1 := abel_summation_fiber_bound A B divs prof N hdivs_pos
      (fun p hp => (hprof_div p hp).1) (fun n hn1 _ _ => hcover n hn1) (hprof N)
    have h2 := weightedCount_linear_bound B pB qB D E hB hE_mono prof hprof_div N
    exact Nat.le_trans (Nat.mul_le_mul_left (qB * D) h1) h2
  · intro C
    rcases hE_sub (C * (profileDeltaSum prof * D)) with ⟨N0, hN0⟩
    refine ⟨N0, ?_⟩
    intro N hN
    have := hN0 N hN
    grind

theorem coprime60_iff (n : Nat) :
    coprimePred 60 n = true ↔ n % 2 ≠ 0 ∧ n % 3 ≠ 0 ∧ n % 5 ≠ 0 := by
  unfold coprimePred
  simp only [decide_eq_true_eq]
  have hmod : Nat.gcd n 60 = Nat.gcd (n % 60) 60 := by
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  rw [hmod]
  have hlt : n % 60 < 60 := Nat.mod_lt n (by omega)
  have h2 : n % 2 = (n % 60) % 2 := by omega
  have h3 : n % 3 = (n % 60) % 3 := by omega
  have h5 : n % 5 = (n % 60) % 5 := by omega
  rw [h2, h3, h5]
  generalize n % 60 = r at hlt
  have hdec : ∀ x : Fin 60, (Nat.gcd x.val 60 = 1 ↔ x.val % 2 ≠ 0 ∧ x.val % 3 ≠ 0 ∧ x.val % 5 ≠ 0) := by
    decide
  exact hdec ⟨r, hlt⟩

/-! ## Section 7: LP-Dual Indexed Certificate Verifier -/

def UnitFractionFreeList (S : List Nat) : Prop :=
  (∀ x ∈ S, 0 < x) ∧
  ∀ (a : Nat) (_ : a ∈ S) (bs : List Nat),
    bs.Nodup →
    2 ≤ bs.length →
    (∀ b ∈ bs, b ∈ S) →
    a ∉ bs →
    ∀ (ha_pos : 0 < a) (hbs_pos : ∀ b ∈ bs, 0 < b),
      ¬ PosRat.eqv (PosRat.unit a ha_pos) (sumUnits bs hbs_pos)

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
    (huff : UnitFractionFreeList S)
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
    (huff : UnitFractionFreeList S)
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
    (huff : UnitFractionFreeList S)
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
    (huff : UnitFractionFreeList S)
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
    (huff : UnitFractionFreeList S) :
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

theorem unitFractionFree_subset (S S' : List Nat) (huff : UnitFractionFreeList S) (hsub : ∀ x ∈ S', x ∈ S) :
    UnitFractionFreeList S' :=
  ⟨fun x hx => huff.1 x (hsub x hx),
   fun a ha bs hnd hlen hbs ha_not ha_pos hbs_pos heqv =>
     huff.2 a (hsub a ha) bs hnd hlen (fun b hb => hsub b (hbs b hb)) ha_not ha_pos hbs_pos heqv⟩

theorem bound_add_one (S U : List Nat) (x B : Nat)
    (huff : UnitFractionFreeList S) (hnd : S.Nodup)
    (hsub : ∀ y ∈ S, y ∈ U ∨ y = x)
    (hprev : ∀ S' : List Nat, UnitFractionFreeList S' → S'.Nodup → (∀ y ∈ S', y ∈ U) → S'.length ≤ B) :
    S.length ≤ B + 1 := by
  by_cases hx : x ∈ S
  · let S' := S.erase x
    have hsubS : ∀ y ∈ S', y ∈ S := fun y hy => List.mem_of_mem_erase hy
    have huff' : UnitFractionFreeList S' := unitFractionFree_subset S S' huff hsubS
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

/-! ## Section 8: Verified M = 720 LP-Dual Prefix-Profile Certificates -/

def divs720 : List Nat := [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 180, 240, 360, 720]
def prefixDivs (divs : List Nat) (d : Nat) : List Nat := divs.filter (fun x => decide (x ≤ d))

def rels720 : RelTree := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (2, [3, 6])) (.leaf (10, [18, 40, 80, 144]))) (.leaf (3, [4, 16, 80, 120]))) (.node (.node (.leaf (9, [15, 36, 60])) (.leaf (3, [4, 30, 36, 80, 144, 360]))) (.leaf (6, [10, 18, 120, 360])))) (.node (.node (.node (.leaf (2, [3, 9, 18])) (.leaf (16, [30, 72, 120, 144]))) (.leaf (5, [6, 40, 180, 360]))) (.node (.leaf (20, [24, 180, 360])) (.leaf (9, [12, 80, 90, 240]))))) (.node (.node (.node (.node (.leaf (24, [30, 120])) (.leaf (12, [30, 45, 48, 144]))) (.leaf (4, [5, 45, 60, 90]))) (.node (.node (.leaf (12, [30, 36, 45])) (.leaf (5, [15, 16, 30, 36, 144, 360]))) (.leaf (8, [12, 60, 72, 90])))) (.node (.node (.node (.leaf (6, [8, 36, 72])) (.leaf (20, [30, 144, 180, 240]))) (.leaf (5, [9, 18, 48, 80]))) (.node (.leaf (40, [60, 180, 360])) (.leaf (9, [20, 36, 40, 120])))))) (.node (.node (.node (.node (.node (.leaf (12, [16, 48])) (.leaf (12, [16, 90, 144, 360]))) (.leaf (3, [5, 10, 48, 80]))) (.node (.node (.leaf (10, [18, 36, 60])) (.leaf (4, [5, 48, 80, 90, 180]))) (.leaf (6, [16, 20, 30, 48])))) (.node (.node (.node (.leaf (4, [6, 20, 30])) (.leaf (16, [45, 48, 80, 144]))) (.leaf (5, [8, 20, 60, 120]))) (.node (.leaf (24, [45, 72, 180])) (.leaf (9, [16, 30, 120, 144]))))) (.node (.node (.node (.node (.leaf (45, [72, 120])) (.leaf (15, [40, 45, 80, 144]))) (.leaf (4, [6, 30, 36, 45]))) (.node (.node (.leaf (16, [24, 72, 144])) (.leaf (5, [16, 18, 40, 45, 48, 72]))) (.leaf (8, [18, 20, 90, 120])))) (.node (.node (.node (.leaf (8, [12, 36, 72])) (.leaf (24, [45, 80, 240, 360]))) (.leaf (6, [8, 36, 120, 180]))) (.node (.leaf (2, [3, 8, 40, 60])) (.leaf (10, [16, 45, 80, 360]))))))) (.node (.node (.node (.node (.node (.node (.leaf (8, [9, 72])) (.leaf (10, [24, 36, 45, 120]))) (.leaf (3, [4, 20, 48, 80]))) (.node (.node (.leaf (10, [15, 40, 120])) (.leaf (3, [5, 16, 30, 40, 80]))) (.leaf (6, [10, 24, 72, 90])))) (.node (.node (.node (.leaf (3, [5, 10, 30])) (.leaf (16, [36, 72, 80, 120]))) (.leaf (5, [8, 16, 120, 240]))) (.node (.leaf (20, [48, 60, 80])) (.leaf (9, [15, 40, 72, 180]))))) (.node (.node (.node (.node (.leaf (36, [45, 180])) (.leaf (15, [24, 90, 120, 180]))) (.leaf (4, [6, 18, 40, 360]))) (.node (.node (.leaf (15, [24, 60, 120])) (.leaf (2, [3, 15, 18, 36, 60]))) (.leaf (8, [15, 30, 72, 90])))) (.node (.node (.node (.leaf (6, [10, 24, 40])) (.leaf (20, [45, 80, 120, 144]))) (.leaf (5, [12, 16, 20, 240]))) (.node (.leaf (48, [80, 180, 360])) (.leaf (10, [15, 45, 144, 240])))))) (.node (.node (.node (.node (.node (.leaf (16, [20, 80])) (.leaf (12, [20, 40, 180, 360]))) (.leaf (3, [9, 10, 15, 18]))) (.node (.node (.leaf (12, [18, 40, 360])) (.leaf (2, [5, 9, 12, 18, 20]))) (.leaf (8, [12, 36, 120, 180])))) (.node (.node (.node (.leaf (5, [8, 16, 80])) (.leaf (18, [40, 60, 90, 360]))) (.leaf (5, [9, 15, 60, 180]))) (.node (.leaf (30, [48, 144, 180])) (.leaf (9, [16, 45, 72, 80]))))) (.node (.node (.node (.node (.leaf (72, [120, 180])) (.leaf (16, [24, 90, 180, 240]))) (.leaf (4, [9, 15, 20, 45]))) (.node (.node (.leaf (16, [40, 48, 60])) (.leaf (4, [12, 18, 20, 40, 45, 72]))) (.leaf (8, [20, 24, 36, 180])))) (.node (.node (.node (.leaf (9, [10, 120, 360])) (.leaf (30, [72, 120, 144, 240]))) (.leaf (6, [8, 60, 72, 90]))) (.node (.leaf (2, [5, 6, 8, 120])) (.leaf (10, [16, 72, 80, 90])))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (5, [6, 30])) (.leaf (10, [24, 30, 45, 360]))) (.leaf (3, [4, 18, 60, 90]))) (.node (.node (.leaf (10, [12, 72, 360])) (.leaf (4, [9, 10, 60, 80, 144, 360]))) (.leaf (6, [10, 20, 90, 180])))) (.node (.node (.node (.leaf (3, [4, 18, 36])) (.leaf (16, [36, 48, 90, 360]))) (.leaf (5, [6, 48, 144, 180]))) (.node (.leaf (20, [36, 60, 180])) (.leaf (9, [15, 36, 72, 360]))))) (.node (.node (.node (.node (.leaf (30, [40, 120])) (.leaf (15, [20, 144, 180, 240]))) (.leaf (4, [6, 15, 90, 180]))) (.node (.node (.leaf (15, [20, 80, 240])) (.leaf (3, [5, 16, 24, 60, 80]))) (.leaf (8, [15, 24, 90, 180])))) (.node (.node (.node (.leaf (6, [9, 30, 45])) (.leaf (20, [45, 48, 240, 360]))) (.leaf (5, [9, 24, 30, 72]))) (.node (.leaf (45, [72, 180, 360])) (.leaf (9, [24, 30, 45, 72])))))) (.node (.node (.node (.node (.node (.leaf (15, [18, 90])) (.leaf (12, [18, 60, 120, 360]))) (.leaf (3, [5, 16, 20, 48]))) (.node (.node (.leaf (12, [15, 90, 180])) (.leaf (3, [5, 24, 30, 36, 80, 90, 144]))) (.leaf (8, [10, 72, 144, 240])))) (.node (.node (.node (.leaf (5, [6, 40, 120])) (.leaf (18, [30, 72, 180, 360]))) (.leaf (5, [8, 24, 45, 90]))) (.node (.leaf (30, [40, 180, 360])) (.leaf (9, [16, 40, 48, 360]))))) (.node (.node (.node (.node (.leaf (60, [72, 360])) (.leaf (16, [20, 180, 240, 360]))) (.leaf (4, [9, 12, 20, 180]))) (.node (.node (.leaf (16, [30, 48, 120])) (.leaf (2, [3, 18, 20, 40, 45, 72]))) (.leaf (8, [18, 24, 60, 90])))) (.node (.node (.node (.leaf (8, [15, 24, 60])) (.leaf (24, [72, 80, 90, 240]))) (.leaf (6, [8, 45, 60, 360]))) (.node (.leaf (2, [3, 10, 16, 240])) (.leaf (10, [16, 48, 80, 240]))))))) (.node (.node (.node (.node (.node (.node (.leaf (9, [12, 36])) (.leaf (10, [30, 36, 45, 60]))) (.leaf (3, [5, 9, 72, 120]))) (.node (.node (.leaf (10, [16, 40, 80])) (.leaf (3, [4, 30, 36, 72, 120]))) (.leaf (6, [15, 16, 48, 60])))) (.node (.node (.node (.leaf (4, [5, 36, 45])) (.leaf (16, [40, 48, 90, 180]))) (.leaf (5, [8, 18, 80, 144]))) (.node (.leaf (24, [40, 72, 360])) (.leaf (9, [15, 48, 80, 90]))))) (.node (.node (.node (.node (.leaf (40, [48, 240])) (.leaf (15, [36, 48, 72, 240]))) (.leaf (4, [6, 20, 36, 180]))) (.node (.node (.leaf (16, [18, 240, 360])) (.leaf (5, [15, 18, 30, 36, 60]))) (.leaf (8, [15, 40, 45, 90])))) (.node (.node (.node (.leaf (8, [10, 48, 240])) (.leaf (20, [48, 80, 90, 180]))) (.leaf (5, [15, 16, 20, 48]))) (.node (.leaf (60, [144, 180, 240])) (.leaf (10, [15, 72, 90, 120])))))) (.node (.node (.node (.node (.node (.leaf (18, [30, 45])) (.leaf (12, [20, 48, 144, 180]))) (.leaf (4, [5, 30, 90, 180]))) (.node (.node (.leaf (12, [20, 36, 180])) (.leaf (2, [5, 8, 15, 16, 36, 90, 144]))) (.leaf (8, [12, 45, 60, 360])))) (.node (.node (.node (.leaf (5, [9, 15, 45])) (.leaf (18, [45, 48, 144, 180]))) (.leaf (5, [9, 16, 72, 80]))) (.node (.leaf (36, [60, 120, 360])) (.leaf (9, [20, 24, 80, 144]))))) (.node (.node (.node (.node (.leaf (90, [144, 240])) (.leaf (16, [30, 60, 120, 240]))) (.leaf (4, [10, 12, 18, 90]))) (.node (.node (.leaf (18, [30, 72, 120])) (.leaf (5, [9, 24, 45, 48, 240]))) (.leaf (8, [24, 30, 36, 45])))) (.node (.node (.node (.leaf (9, [12, 48, 144])) (.leaf (3, [4, 18, 60, 120, 360]))) (.leaf (6, [9, 30, 72, 120]))) (.node (.leaf (3, [4, 15, 80, 240])) (.leaf (10, [18, 36, 80, 240]))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (4, [5, 20])) (.leaf (10, [18, 48, 60, 144]))) (.leaf (3, [4, 18, 45, 180]))) (.node (.node (.leaf (9, [16, 36, 48])) (.leaf (4, [5, 36, 80, 144, 360]))) (.leaf (6, [10, 20, 72, 360])))) (.node (.node (.node (.leaf (3, [4, 15, 60])) (.leaf (16, [36, 40, 180, 240]))) (.leaf (5, [6, 45, 144, 240]))) (.node (.leaf (20, [30, 80, 240])) (.leaf (9, [15, 30, 120, 360]))))) (.node (.node (.node (.node (.leaf (24, [40, 60])) (.leaf (12, [36, 40, 60, 72]))) (.leaf (4, [6, 15, 72, 360]))) (.node (.node (.leaf (15, [18, 144, 240])) (.leaf (3, [8, 9, 16, 36, 144]))) (.leaf (8, [15, 24, 72, 360])))) (.node (.node (.node (.leaf (6, [9, 20, 180])) (.leaf (20, [36, 80, 144, 360]))) (.leaf (5, [9, 20, 40, 72]))) (.node (.leaf (40, [72, 144, 240])) (.leaf (9, [20, 40, 45, 72])))))) (.node (.node (.node (.node (.node (.leaf (12, [20, 30])) (.leaf (12, [16, 120, 144, 180]))) (.leaf (3, [5, 12, 30, 60]))) (.node (.node (.leaf (12, [15, 72, 360])) (.leaf (1, [3, 4, 5, 15, 16, 24, 30, 80]))) (.leaf (8, [10, 60, 180, 360])))) (.node (.node (.node (.leaf (4, [10, 12, 15])) (.leaf (16, [45, 60, 80, 90]))) (.leaf (5, [8, 24, 36, 180]))) (.node (.leaf (24, [45, 90, 120])) (.leaf (9, [16, 36, 72, 144]))))) (.node (.node (.node (.node (.leaf (48, [72, 144])) (.leaf (15, [45, 48, 60, 144]))) (.leaf (4, [9, 10, 40, 72]))) (.node (.node (.leaf (16, [30, 40, 240])) (.leaf (2, [5, 8, 12, 18, 45, 72]))) (.leaf (8, [18, 24, 45, 180])))) (.node (.node (.node (.leaf (8, [15, 18, 360])) (.leaf (24, [45, 120, 144, 240]))) (.leaf (6, [8, 40, 80, 240]))) (.node (.leaf (2, [3, 9, 24, 72])) (.leaf (10, [16, 45, 120, 144]))))))) (.node (.node (.node (.node (.node (.node (.leaf (8, [12, 24])) (.leaf (10, [24, 40, 48, 80]))) (.leaf (3, [5, 8, 180, 360]))) (.node (.node (.leaf (10, [15, 48, 80])) (.leaf (5, [15, 18, 30, 40, 72, 180]))) (.leaf (6, [10, 36, 45, 60])))) (.node (.node (.node (.leaf (4, [5, 24, 120])) (.leaf (16, [40, 45, 120, 144]))) (.leaf (5, [8, 18, 60, 360]))) (.node (.leaf (24, [36, 90, 360])) (.leaf (9, [15, 40, 90, 120]))))) (.node (.node (.node (.node (.leaf (36, [60, 90])) (.leaf (15, [36, 45, 72, 360]))) (.leaf (4, [6, 18, 48, 144]))) (.node (.node (.leaf (15, [36, 40, 72])) (.leaf (3, [5, 16, 30, 48, 60]))) (.leaf (8, [15, 36, 45, 120])))) (.node (.node (.node (.leaf (8, [9, 120, 180])) (.leaf (20, [48, 72, 80, 360]))) (.leaf (5, [12, 18, 20, 90]))) (.node (.leaf (48, [90, 180, 240])) (.leaf (10, [15, 48, 144, 180])))))) (.node (.node (.node (.node (.node (.leaf (18, [20, 180])) (.leaf (12, [20, 45, 144, 240]))) (.leaf (4, [5, 30, 72, 360]))) (.node (.node (.leaf (12, [18, 48, 144])) (.leaf (2, [3, 8, 36, 90, 360]))) (.leaf (8, [12, 40, 80, 240])))) (.node (.node (.node (.leaf (5, [8, 24, 30])) (.leaf (18, [40, 80, 90, 144]))) (.leaf (5, [9, 16, 45, 240]))) (.node (.leaf (30, [72, 90, 120])) (.leaf (9, [20, 24, 60, 360]))))) (.node (.node (.node (.node (.leaf (80, [144, 180])) (.leaf (16, [30, 45, 240, 360]))) (.leaf (4, [9, 18, 20, 30]))) (.node (.node (.leaf (18, [24, 120, 180])) (.leaf (5, [9, 20, 45, 80, 240]))) (.leaf (8, [20, 24, 48, 80])))) (.node (.node (.node (.leaf (9, [12, 40, 360])) (.leaf (30, [80, 90, 180, 240]))) (.leaf (6, [9, 24, 120, 180]))) (.node (.leaf (2, [5, 6, 12, 20])) (.leaf (10, [18, 30, 144, 240])))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (6, [9, 18])) (.leaf (10, [24, 30, 72, 90]))) (.leaf (3, [4, 20, 40, 120]))) (.node (.node (.leaf (10, [12, 90, 180])) (.leaf (9, [24, 30, 60, 80, 144]))) (.leaf (6, [10, 24, 48, 240])))) (.node (.node (.node (.leaf (3, [5, 8, 120])) (.leaf (16, [36, 60, 72, 240]))) (.leaf (5, [6, 72, 90, 120]))) (.node (.leaf (20, [45, 48, 144])) (.leaf (9, [15, 36, 90, 180]))))) (.node (.node (.node (.node (.leaf (30, [48, 80])) (.leaf (15, [24, 72, 120, 360]))) (.leaf (4, [6, 16, 72, 144]))) (.node (.node (.leaf (15, [24, 45, 360])) (.leaf (2, [8, 9, 10, 15, 18, 24]))) (.leaf (8, [15, 30, 48, 240])))) (.node (.node (.node (.leaf (6, [10, 18, 90])) (.leaf (20, [45, 60, 144, 240]))) (.leaf (5, [12, 15, 24, 120]))) (.node (.leaf (45, [80, 180, 240])) (.leaf (10, [15, 40, 180, 360])))))) (.node (.node (.node (.node (.node (.leaf (15, [24, 40])) (.leaf (12, [18, 80, 90, 240]))) (.leaf (3, [8, 9, 18, 24]))) (.node (.node (.leaf (12, [16, 72, 144])) (.leaf (5, [15, 24, 30, 36, 80, 90, 144]))) (.leaf (8, [12, 30, 180, 360])))) (.node (.node (.node (.leaf (5, [6, 48, 80])) (.leaf (18, [30, 80, 180, 240]))) (.leaf (5, [8, 30, 36, 72]))) (.node (.leaf (30, [45, 144, 240])) (.leaf (9, [16, 40, 80, 90]))))) (.node (.node (.node (.node (.leaf (60, [90, 180])) (.leaf (16, [24, 80, 180, 360]))) (.leaf (4, [9, 12, 30, 45]))) (.node (.node (.leaf (16, [36, 45, 80])) (.leaf (2, [6, 8, 15, 18, 20, 45, 72]))) (.leaf (8, [18, 30, 40, 90])))) (.node (.node (.node (.leaf (8, [18, 24, 36])) (.leaf (30, [48, 180, 240, 360]))) (.leaf (6, [8, 45, 80, 144]))) (.node (.leaf (2, [3, 10, 20, 60])) (.leaf (10, [16, 60, 72, 144]))))))) (.node (.node (.node (.node (.node (.node (.leaf (10, [15, 30])) (.leaf (12, [16, 72, 240, 360]))) (.leaf (3, [5, 10, 40, 120]))) (.node (.node (.leaf (10, [18, 24, 360])) (.leaf (2, [3, 8, 40, 90, 180]))) (.leaf (6, [15, 18, 36, 60])))) (.node (.node (.node (.leaf (4, [6, 16, 48])) (.leaf (16, [45, 48, 60, 360]))) (.leaf (5, [8, 20, 45, 360]))) (.node (.leaf (24, [40, 90, 180])) (.leaf (9, [16, 30, 80, 360]))))) (.node (.node (.node (.node (.leaf (40, [72, 90])) (.leaf (15, [36, 60, 72, 120]))) (.leaf (4, [6, 20, 45, 90]))) (.node (.node (.leaf (16, [20, 144, 180])) (.leaf (2, [5, 8, 15, 16, 40, 48]))) (.leaf (8, [18, 20, 60, 360])))) (.node (.node (.node (.leaf (8, [10, 72, 90])) (.leaf (20, [60, 72, 90, 120]))) (.leaf (6, [8, 30, 180, 360]))) (.node (.leaf (2, [3, 8, 30, 120])) (.leaf (10, [16, 36, 180, 240])))))) (.node (.node (.node (.node (.node (.leaf (20, [30, 60])) (.leaf (12, [20, 72, 90, 120]))) (.leaf (4, [5, 36, 72, 120]))) (.node (.node (.leaf (12, [20, 45, 90])) (.leaf (3, [8, 15, 16, 30, 36, 90, 144]))) (.leaf (8, [12, 45, 80, 144])))) (.node (.node (.node (.leaf (5, [12, 15, 20])) (.leaf (18, [48, 60, 80, 180]))) (.leaf (5, [9, 18, 40, 120]))) (.node (.leaf (36, [80, 90, 240])) (.leaf (9, [20, 30, 45, 180]))))) (.node (.node (.node (.node (.leaf (144, [240, 360])) (.leaf (16, [30, 72, 80, 360]))) (.leaf (4, [10, 15, 16, 48]))) (.node (.node (.leaf (18, [40, 60, 72])) (.leaf (9, [20, 45, 48, 72, 240]))) (.leaf (9, [12, 60, 120, 360])))) (.node (.node (.node (.leaf (9, [15, 24, 360])) (.leaf (2, [3, 9, 30, 80, 144, 360]))) (.leaf (6, [9, 40, 60, 72]))) (.node (.leaf (3, [4, 16, 60, 240])) (.leaf (10, [18, 40, 60, 360])))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (3, [4, 12])) (.leaf (10, [18, 40, 90, 120]))) (.leaf (3, [4, 18, 40, 360]))) (.node (.node (.leaf (9, [16, 24, 144])) (.leaf (3, [5, 9, 80, 144, 360]))) (.leaf (6, [10, 18, 144, 240])))) (.node (.node (.node (.leaf (2, [3, 10, 15])) (.leaf (16, [30, 80, 90, 180]))) (.leaf (5, [6, 45, 120, 360]))) (.node (.leaf (20, [30, 72, 360])) (.leaf (9, [12, 80, 120, 144]))))) (.node (.node (.node (.node (.leaf (24, [36, 72])) (.leaf (12, [36, 40, 45, 120]))) (.leaf (4, [5, 48, 60, 80]))) (.node (.node (.leaf (15, [18, 120, 360])) (.leaf (8, [20, 30, 36, 90, 360]))) (.leaf (8, [15, 20, 180, 360])))) (.node (.node (.node (.leaf (6, [8, 40, 60])) (.leaf (20, [36, 72, 180, 360]))) (.leaf (5, [9, 20, 30, 180]))) (.node (.leaf (40, [72, 120, 360])) (.leaf (9, [20, 36, 48, 80])))))) (.node (.node (.node (.node (.node (.leaf (12, [18, 36])) (.leaf (12, [16, 90, 180, 240]))) (.leaf (3, [5, 12, 24, 120]))) (.node (.node (.leaf (10, [24, 30, 40])) (.leaf (1, [3, 4, 5, 8, 15, 40]))) (.leaf (6, [18, 20, 30, 36])))) (.node (.node (.node (.leaf (4, [9, 12, 18])) (.leaf (16, [45, 48, 90, 120]))) (.leaf (5, [8, 20, 72, 90]))) (.node (.leaf (24, [45, 80, 144])) (.leaf (9, [16, 36, 60, 240]))))) (.node (.node (.node (.node (.leaf (48, [60, 240])) (.leaf (15, [40, 45, 90, 120]))) (.leaf (4, [9, 10, 30, 180]))) (.node (.node (.leaf (16, [24, 80, 120])) (.leaf (2, [5, 8, 12, 15, 40]))) (.leaf (8, [18, 24, 40, 360])))) (.node (.node (.node (.leaf (8, [12, 40, 60])) (.leaf (24, [45, 90, 180, 360]))) (.leaf (6, [8, 40, 72, 360]))) (.node (.leaf (2, [3, 9, 20, 180])) (.leaf (10, [16, 45, 90, 240]))))))) (.node (.node (.node (.node (.node (.node (.leaf (8, [10, 40])) (.leaf (10, [24, 40, 45, 90]))) (.leaf (3, [4, 30, 36, 45]))) (.node (.node (.leaf (10, [15, 45, 90])) (.leaf (5, [15, 16, 30, 40, 80]))) (.leaf (6, [10, 36, 40, 72])))) (.node (.node (.node (.leaf (3, [5, 12, 20])) (.leaf (16, [40, 45, 90, 240]))) (.leaf (5, [8, 16, 144, 180]))) (.node (.leaf (24, [30, 180, 360])) (.leaf (9, [15, 40, 80, 144]))))) (.node (.node (.node (.node (.leaf (36, [48, 144])) (.leaf (15, [36, 40, 120, 180]))) (.leaf (4, [6, 18, 45, 180]))) (.node (.node (.leaf (15, [24, 72, 90])) (.leaf (2, [3, 16, 18, 36, 48]))) (.leaf (8, [15, 36, 40, 180])))) (.node (.node (.node (.leaf (8, [9, 90, 360])) (.leaf (20, [48, 60, 144, 180]))) (.leaf (5, [12, 16, 24, 80]))) (.node (.leaf (48, [90, 144, 360])) (.leaf (10, [15, 48, 120, 240])))))) (.node (.node (.node (.node (.node (.leaf (16, [24, 48])) (.leaf (12, [20, 45, 120, 360]))) (.leaf (4, [5, 24, 180, 360]))) (.node (.node (.leaf (12, [18, 45, 180])) (.leaf (2, [8, 9, 10, 12, 20, 45, 120]))) (.leaf (8, [12, 40, 72, 360])))) (.node (.node (.node (.leaf (5, [8, 20, 40])) (.leaf (18, [40, 72, 80, 240]))) (.leaf (5, [9, 15, 72, 120]))) (.node (.leaf (30, [72, 80, 144])) (.leaf (9, [16, 48, 60, 90]))))) (.node (.node (.node (.node (.leaf (80, [120, 240])) (.leaf (16, [24, 120, 144, 180]))) (.leaf (4, [9, 16, 18, 48]))) (.node (.node (.leaf (18, [24, 90, 360])) (.leaf (2, [5, 8, 15, 18, 45, 60, 72]))) (.leaf (8, [20, 24, 45, 90])))) (.node (.node (.node (.leaf (9, [10, 144, 240])) (.leaf (30, [80, 90, 144, 360]))) (.leaf (6, [9, 24, 90, 360]))) (.node (.leaf (2, [5, 6, 9, 45])) (.leaf (10, [18, 30, 120, 360])))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (6, [8, 24])) (.leaf (10, [24, 30, 48, 240]))) (.leaf (3, [4, 20, 36, 180]))) (.node (.node (.leaf (10, [12, 80, 240])) (.leaf (8, [24, 30, 36, 80, 144, 360]))) (.leaf (6, [10, 24, 45, 360])))) (.node (.node (.node (.leaf (3, [4, 20, 30])) (.leaf (16, [36, 48, 120, 180]))) (.leaf (5, [6, 72, 80, 144]))) (.node (.leaf (20, [36, 72, 120])) (.leaf (9, [15, 36, 80, 240]))))) (.node (.node (.node (.node (.leaf (30, [45, 90])) (.leaf (15, [24, 60, 180, 360]))) (.leaf (4, [6, 16, 60, 240]))) (.node (.node (.leaf (15, [20, 90, 180])) (.leaf (5, [9, 24, 36, 60, 360]))) (.leaf (8, [15, 30, 45, 360])))) (.node (.node (.node (.leaf (6, [10, 16, 240])) (.leaf (20, [45, 60, 120, 360]))) (.leaf (5, [9, 24, 40, 45]))) (.node (.leaf (45, [80, 144, 360])) (.leaf (10, [12, 144, 180, 240])))))) (.node (.node (.node (.node (.node (.leaf (15, [20, 60])) (.leaf (12, [18, 60, 144, 240]))) (.leaf (3, [5, 18, 20, 36]))) (.node (.node (.leaf (12, [16, 60, 240])) (.leaf (4, [15, 16, 24, 30, 36, 90, 144]))) (.leaf (8, [10, 90, 120, 180])))) (.node (.node (.node (.leaf (5, [6, 45, 90])) (.leaf (18, [30, 80, 144, 360]))) (.leaf (5, [8, 24, 48, 80]))) (.node (.leaf (30, [45, 120, 360])) (.leaf (9, [16, 40, 60, 144]))))) (.node (.node (.node (.node (.leaf (60, [80, 240])) (.leaf (16, [24, 72, 240, 360]))) (.leaf (4, [9, 12, 24, 72]))) (.node (.node (.leaf (16, [30, 60, 80])) (.leaf (3, [8, 15, 18, 20, 45, 72]))) (.leaf (8, [18, 30, 36, 120])))) (.node (.node (.node (.leaf (8, [15, 30, 40])) (.leaf (24, [72, 80, 120, 144]))) (.leaf (6, [8, 45, 72, 180]))) (.node (.leaf (2, [3, 10, 18, 90])) (.leaf (10, [16, 48, 90, 180]))))))) (.node (.node (.node (.node (.node (.node (.leaf (10, [12, 60])) (.leaf (12, [15, 144, 180, 240]))) (.leaf (3, [5, 10, 36, 180]))) (.node (.node (.leaf (10, [16, 48, 60])) (.leaf (4, [9, 10, 60, 72, 120]))) (.leaf (6, [15, 18, 24, 360])))) (.node (.node (.node (.leaf (4, [6, 15, 60])) (.leaf (16, [40, 60, 72, 144]))) (.leaf (5, [8, 18, 90, 120]))) (.node (.leaf (24, [40, 80, 240])) (.leaf (9, [16, 24, 240, 360]))))) (.node (.node (.node (.node (.leaf (40, [60, 120])) (.leaf (15, [36, 48, 80, 180]))) (.leaf (4, [6, 20, 40, 120]))) (.node (.node (.leaf (16, [20, 120, 240])) (.leaf (5, [16, 18, 30, 36, 48]))) (.leaf (8, [15, 40, 48, 80])))) (.node (.node (.node (.leaf (8, [10, 60, 120])) (.leaf (20, [60, 72, 80, 144]))) (.leaf (5, [15, 18, 20, 36]))) (.node (.leaf (80, [180, 240, 360])) (.leaf (10, [16, 36, 144, 360])))))) (.node (.node (.node (.node (.node (.leaf (20, [24, 120])) (.leaf (12, [20, 72, 80, 144]))) (.leaf (4, [5, 36, 60, 180]))) (.node (.node (.leaf (12, [20, 40, 120])) (.leaf (3, [5, 16, 30, 36, 144, 360]))) (.leaf (8, [12, 45, 72, 180])))) (.node (.node (.node (.leaf (5, [9, 18, 30])) (.leaf (18, [45, 72, 80, 144]))) (.leaf (5, [9, 18, 36, 180]))) (.node (.leaf (36, [60, 144, 240])) (.leaf (9, [20, 30, 40, 360]))))) (.node (.node (.node (.node (.leaf (120, [180, 360])) (.leaf (16, [30, 60, 144, 180]))) (.leaf (4, [10, 12, 24, 40]))) (.node (.node (.leaf (18, [40, 45, 120])) (.leaf (5, [9, 24, 48, 72, 80]))) (.leaf (9, [12, 48, 240, 360])))) (.node (.node (.node (.leaf (9, [12, 60, 90])) (.leaf (4, [5, 45, 60, 120, 360]))) (.leaf (6, [9, 40, 45, 120]))) (.node (.leaf (3, [4, 15, 90, 180])) (.leaf (10, [18, 36, 90, 180]))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (4, [6, 12])) (.leaf (10, [18, 48, 80, 90]))) (.leaf (3, [4, 18, 48, 144]))) (.node (.node (.leaf (9, [20, 30, 36])) (.leaf (5, [9, 15, 80, 144, 360]))) (.leaf (6, [10, 20, 80, 240])))) (.node (.node (.node (.leaf (3, [4, 16, 48])) (.leaf (16, [36, 45, 120, 240]))) (.leaf (5, [6, 48, 120, 240]))) (.node (.leaf (20, [30, 90, 180])) (.leaf (9, [15, 30, 144, 240]))))) (.node (.node (.node (.node (.leaf (30, [36, 180])) (.leaf (12, [36, 45, 48, 80]))) (.leaf (4, [6, 15, 80, 240]))) (.node (.node (.leaf (15, [20, 72, 360])) (.leaf (4, [15, 16, 20, 36, 40, 90, 144]))) (.leaf (8, [15, 24, 80, 240])))) (.node (.node (.node (.leaf (6, [9, 24, 72])) (.leaf (20, [36, 80, 180, 240]))) (.leaf (5, [9, 20, 45, 60]))) (.node (.leaf (40, [90, 120, 180])) (.leaf (9, [24, 30, 40, 90])))))) (.node (.node (.node (.node (.node (.leaf (15, [16, 240])) (.leaf (12, [18, 48, 240, 360]))) (.leaf (3, [5, 12, 36, 45]))) (.node (.node (.leaf (12, [15, 80, 240])) (.leaf (2, [3, 15, 24, 36, 80, 90, 144]))) (.leaf (8, [10, 72, 120, 360])))) (.node (.node (.node (.leaf (5, [6, 36, 180])) (.leaf (16, [48, 60, 72, 90]))) (.leaf (5, [8, 24, 40, 120]))) (.node (.leaf (24, [60, 72, 90])) (.leaf (9, [16, 36, 80, 120]))))) (.node (.node (.node (.node (.leaf (48, [80, 120])) (.leaf (15, [45, 48, 80, 90]))) (.leaf (4, [9, 10, 45, 60]))) (.node (.node (.leaf (16, [30, 45, 144])) (.leaf (5, [12, 18, 40, 45, 72]))) (.leaf (8, [18, 24, 48, 144])))) (.node (.node (.node (.leaf (8, [15, 20, 120])) (.leaf (24, [60, 72, 144, 240]))) (.leaf (6, [8, 40, 90, 180]))) (.node (.leaf (2, [3, 9, 30, 45])) (.leaf (10, [16, 48, 72, 360]))))))) (.node (.node (.node (.node (.node (.node (.leaf (9, [10, 90])) (.leaf (10, [30, 36, 40, 72]))) (.leaf (3, [5, 9, 60, 180]))) (.node (.node (.leaf (10, [16, 30, 240])) (.leaf (2, [3, 9, 30, 72, 120]))) (.leaf (6, [15, 16, 40, 80])))) (.node (.node (.node (.leaf (4, [5, 30, 60])) (.leaf (16, [40, 48, 72, 360]))) (.leaf (5, [8, 18, 72, 180]))) (.node (.leaf (24, [36, 120, 180])) (.leaf (9, [15, 48, 60, 144]))))) (.node (.node (.node (.node (.leaf (40, [45, 360])) (.leaf (15, [36, 45, 80, 240]))) (.leaf (4, [6, 18, 60, 90]))) (.node (.node (.leaf (15, [36, 45, 60])) (.leaf (5, [15, 16, 30, 48, 60]))) (.leaf (8, [15, 36, 60, 72])))) (.node (.node (.node (.leaf (8, [10, 45, 360])) (.leaf (20, [48, 72, 90, 240]))) (.leaf (5, [12, 20, 24, 40]))) (.node (.leaf (48, [120, 144, 180])) (.leaf (10, [15, 72, 80, 144])))))) (.node (.node (.node (.node (.node (.leaf (18, [24, 72])) (.leaf (12, [20, 48, 120, 240]))) (.leaf (4, [5, 30, 80, 240]))) (.node (.node (.leaf (12, [18, 60, 90])) (.leaf (2, [3, 15, 16, 36, 144, 360]))) (.leaf (8, [12, 40, 90, 180])))) (.node (.node (.node (.leaf (5, [9, 12, 180])) (.leaf (18, [45, 48, 120, 240]))) (.leaf (5, [9, 16, 48, 180]))) (.node (.leaf (36, [48, 240, 360])) (.leaf (9, [20, 24, 72, 180]))))) (.node (.node (.node (.node (.leaf (90, [120, 360])) (.leaf (16, [30, 48, 180, 360]))) (.leaf (4, [10, 12, 16, 240]))) (.node (.node (.leaf (18, [30, 60, 180])) (.leaf (5, [9, 20, 48, 72, 240]))) (.leaf (8, [20, 30, 36, 72])))) (.node (.node (.node (.leaf (9, [12, 45, 180])) (.leaf (40, [120, 144, 180, 240]))) (.leaf (6, [9, 30, 60, 180]))) (.node (.leaf (3, [4, 15, 72, 360])) (.leaf (10, [18, 36, 72, 360])))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (6, [10, 15])) (.leaf (10, [24, 36, 40, 180]))) (.leaf (3, [4, 20, 45, 90]))) (.node (.node (.leaf (10, [15, 36, 180])) (.leaf (2, [3, 15, 16, 40, 80]))) (.leaf (6, [10, 24, 60, 120])))) (.node (.node (.node (.leaf (3, [5, 9, 45])) (.leaf (16, [36, 60, 80, 180]))) (.leaf (5, [8, 15, 180, 360]))) (.node (.leaf (20, [45, 60, 90])) (.leaf (9, [15, 40, 60, 360]))))) (.node (.node (.node (.node (.leaf (36, [40, 360])) (.leaf (15, [24, 72, 144, 240]))) (.leaf (4, [6, 16, 80, 120]))) (.node (.node (.leaf (15, [24, 48, 240])) (.leaf (2, [3, 15, 16, 48, 60]))) (.leaf (8, [15, 30, 60, 120])))) (.node (.node (.node (.leaf (6, [10, 20, 60])) (.leaf (20, [45, 80, 90, 240]))) (.leaf (5, [12, 15, 36, 45]))) (.node (.leaf (48, [72, 240, 360])) (.leaf (10, [15, 45, 120, 360])))))) (.node (.node (.node (.node (.node (.leaf (16, [18, 144])) (.leaf (12, [18, 80, 120, 144]))) (.leaf (3, [8, 10, 15, 24]))) (.node (.node (.leaf (12, [16, 80, 120])) (.leaf (2, [5, 8, 9, 18, 120]))) (.leaf (8, [12, 36, 90, 360])))) (.node (.node (.node (.leaf (5, [8, 15, 120])) (.leaf (18, [40, 48, 144, 360]))) (.leaf (5, [8, 36, 40, 45]))) (.node (.leaf (30, [48, 120, 240])) (.leaf (9, [16, 45, 48, 180]))))) (.node (.node (.node (.node (.leaf (72, [90, 360])) (.leaf (16, [24, 90, 144, 360]))) (.leaf (4, [9, 15, 18, 60]))) (.node (.node (.leaf (16, [36, 48, 72])) (.leaf (6, [18, 20, 40, 45, 72]))) (.leaf (8, [18, 36, 40, 60])))) (.node (.node (.node (.leaf (8, [20, 24, 30])) (.leaf (30, [72, 80, 240, 360]))) (.leaf (6, [8, 45, 90, 120]))) (.node (.leaf (2, [3, 10, 24, 40])) (.leaf (10, [16, 60, 80, 120]))))))) (.node (.node (.node (.node (.node (.node (.leaf (12, [15, 60])) (.leaf (12, [16, 80, 180, 360]))) (.leaf (3, [5, 10, 45, 90]))) (.node (.node (.leaf (10, [18, 30, 90])) (.leaf (2, [5, 8, 9, 36, 40, 90]))) (.leaf (6, [16, 18, 36, 48])))) (.node (.node (.node (.leaf (4, [6, 18, 36])) (.leaf (16, [45, 48, 72, 180]))) (.leaf (5, [8, 20, 48, 240]))) (.node (.leaf (24, [45, 60, 360])) (.leaf (9, [16, 30, 90, 240]))))) (.node (.node (.node (.node (.leaf (45, [60, 180])) (.leaf (15, [40, 45, 72, 180]))) (.leaf (4, [6, 20, 48, 80]))) (.node (.node (.leaf (16, [24, 60, 240])) (.leaf (2, [5, 8, 16, 18, 45, 48, 72]))) (.leaf (8, [18, 20, 80, 144])))) (.node (.node (.node (.leaf (8, [12, 30, 120])) (.leaf (24, [40, 144, 180, 240]))) (.leaf (6, [8, 36, 90, 360]))) (.node (.leaf (2, [3, 8, 36, 72])) (.leaf (10, [16, 40, 144, 180])))))) (.node (.node (.node (.node (.node (.leaf (20, [36, 45])) (.leaf (12, [30, 36, 72, 120]))) (.leaf (4, [5, 45, 48, 144]))) (.node (.node (.leaf (12, [20, 48, 80])) (.leaf (5, [8, 30, 36, 90, 360]))) (.leaf (8, [12, 45, 90, 120])))) (.node (.node (.node (.leaf (6, [8, 30, 120])) (.leaf (18, [48, 60, 90, 144]))) (.leaf (5, [9, 18, 45, 90]))) (.node (.leaf (36, [80, 120, 144])) (.leaf (9, [20, 30, 48, 144]))))) (.node (.node (.node (.node (.leaf (2, [3, 8, 24])) (.leaf (16, [30, 72, 90, 240]))) (.leaf (4, [10, 15, 18, 36]))) (.node (.node (.leaf (18, [45, 48, 80])) (.leaf (9, [24, 45, 48, 72, 80]))) (.leaf (9, [12, 60, 144, 240])))) (.node (.node (.node (.leaf (9, [15, 30, 90])) (.leaf (2, [5, 8, 9, 30, 36, 360]))) (.leaf (6, [9, 45, 48, 80]))) (.node (.leaf (3, [4, 16, 72, 144])) (.leaf (10, [18, 40, 72, 180])))))))))))
theorem rels720_valid : rels720.valid 720 = true := by decide

theorem checkIndexedCert_branch_intro (rels : RelTree) (U A : List Nat) (B x : Nat)
    (cIn cOut : IndexedCert)
    (hx : U.contains x = true)
    (hIn : checkIndexedCert rels (U.filter (fun y => y != x)) (x :: A) (if B == 0 then none else some (B - 1)) cIn = true)
    (hOut : checkIndexedCert rels (U.filter (fun y => y != x)) A (some B) cOut = true) :
    checkIndexedCert rels U A (some B) (.branch x cIn cOut) = true := by
  unfold checkIndexedCert
  simp only [hx, hIn, hOut, Bool.and_self]

private def cert_M720_d6_c : IndexedCert := (.pack [0])
private theorem cert_M720_d6_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6] [] (some 5) cert_M720_d6_c = true := by decide
theorem bound_M720_d6 (S : List Nat) (huff : UnitFractionFreeList S) (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 6) : S.length ≤ 5 := by
  have hpref : prefixDivs divs720 6 = [1, 2, 3, 4, 5, 6] := by decide
  rw [hpref] at hsub
  have h1 := length_le_countP_of_subset S [1, 2, 3, 4, 5, 6] hnd hsub
  have h2 := checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d6_c [1, 2, 3, 4, 5, 6] [] (some 5) (by decide) (by simp) cert_M720_d6_ok
  exact Nat.le_trans h1 h2

private def cert_M720_d15_c : IndexedCert := (.branch 6 (.pack [0, 3, 7]) (.dual 2 [(1, 1), (1, 65), (1, 82)]))
private theorem cert_M720_d15_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15] [] (some 8) cert_M720_d15_c = true := by decide
theorem bound_M720_d15 (S : List Nat) (huff : UnitFractionFreeList S) (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 15) : S.length ≤ 8 := by
  have hpref : prefixDivs divs720 15 = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15] := by decide
  rw [hpref] at hsub
  have h1 := length_le_countP_of_subset S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15] hnd hsub
  have h2 := checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d15_c [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15] [] (some 8) (by decide) (by simp) cert_M720_d15_ok
  exact Nat.le_trans h1 h2

private def cert_M720_d30_c : IndexedCert := (.branch 6 (.pack [5, 7, 0, 3, 6, 4]) (.branch 12 (.branch 3 (.branch 4 (.contra 1) (.dual 1 [(1, 10), (1, 14), (1, 64), (1, 73)])) (.dual 2 [(2, 10), (1, 14), (1, 18), (2, 81), (1, 94)])) (.dual 8 [(7, 2), (6, 14), (4, 63), (2, 64), (1, 93), (2, 278), (1, 314), (2, 678)])))
private theorem cert_M720_d30_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30] [] (some 10) cert_M720_d30_c = true := by decide
theorem bound_M720_d30 (S : List Nat) (huff : UnitFractionFreeList S) (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 30) : S.length ≤ 10 := by
  have hpref : prefixDivs divs720 30 = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30] := by decide
  rw [hpref] at hsub
  have h1 := length_le_countP_of_subset S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30] hnd hsub
  have h2 := checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d30_c [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30] [] (some 10) (by decide) (by simp) cert_M720_d30_ok
  exact Nat.le_trans h1 h2

private def cert_M720_d60_c : IndexedCert := (.branch 60 (.branch 15 (.branch 12 (.contra 15) (.branch 20 (.contra 21) (.branch 36 (.branch 9 (.contra 128) (.branch 45 (.contra 171) (.branch 6 (.pack [77, 7, 398, 0, 4, 5, 396]) (.dual 2 [(1, 14), (2, 66), (2, 116), (1, 144), (2, 184), (1, 684)])))) (.branch 24 (.branch 40 (.contra 22) (.branch 8 (.contra 116) (.dual 2 [(1, 0), (1, 14), (2, 25), (1, 28), (1, 65), (1, 77), (1, 92), (1, 311)]))) (.branch 6 (.pack [7, 77, 97, 6, 0, 396, 4]) (.branch 30 (.pack [14, 28, 117, 75, 679]) (.dual 2 [(1, 9), (2, 66), (2, 92), (1, 141), (1, 184)]))))))) (.branch 30 (.branch 20 (.contra 30) (.branch 36 (.branch 18 (.branch 12 (.contra 17) (.branch 45 (.contra 28) (.branch 10 (.contra 144) (.dual 2 [(1, 4), (2, 25), (2, 64), (1, 75), (1, 79), (2, 439)])))) (.branch 45 (.branch 12 (.contra 160) (.branch 10 (.contra 524) (.dual 2 [(1, 4), (1, 75), (1, 100), (2, 184), (1, 243), (1, 265), (2, 444)]))) (.branch 12 (.pack [12, 13, 3, 16, 274, 10]) (.dual 4 [(3, 0), (1, 5), (2, 9), (2, 34), (1, 63), (4, 75), (4, 130)])))) (.branch 40 (.branch 24 (.contra 34) (.dual 2 [(1, 0), (1, 6), (1, 9), (1, 13), (1, 28), (2, 75), (1, 113), (2, 184), (1, 243)])) (.branch 5 (.pack [4, 75, 90, 13, 28, 682]) (.branch 12 (.pack [13, 10, 28, 16, 3]) (.dual 2 [(1, 0), (1, 5), (1, 28), (1, 63), (1, 141), (1, 307), (1, 313)])))))) (.branch 12 (.branch 10 (.contra 13) (.branch 36 (.branch 9 (.contra 12) (.branch 18 (.contra 17) (.dual 2 [(2, 3), (1, 10), (2, 16), (1, 31), (1, 34), (1, 73), (1, 113), (1, 275)]))) (.branch 8 (.branch 24 (.contra 10) (.branch 40 (.contra 113) (.dual 2 [(2, 1), (1, 6), (2, 16), (1, 250), (1, 664)]))) (.dual 2 [(2, 1), (1, 6), (2, 16), (2, 34), (1, 250), (1, 664)])))) (.branch 40 (.branch 24 (.contra 34) (.branch 8 (.pack [9, 97, 240, 89, 184, 439]) (.dual 6 [(5, 0), (3, 2), (1, 6), (1, 31), (1, 64), (1, 76), (4, 144), (6, 184), (2, 307), (2, 355)]))) (.branch 6 (.dual 2 [(2, 0), (2, 5), (2, 6), (1, 31), (2, 78), (1, 103), (1, 394)]) (.branch 36 (.dual 2 [(1, 2), (1, 31), (2, 63), (1, 76), (2, 130), (2, 144)]) (.dual 3 [(2, 2), (1, 25), (2, 63), (1, 64), (2, 141), (1, 307), (1, 355)]))))))) (.branch 30 (.branch 5 (.branch 6 (.contra 4) (.branch 20 (.branch 4 (.contra 2) (.branch 12 (.contra 18) (.dual 3 [(2, 14), (1, 22), (1, 25), (3, 28), (1, 72), (2, 89), (1, 90), (3, 131), (2, 276)]))) (.branch 45 (.branch 18 (.contra 28) (.branch 3 (.branch 9 (.contra 71) (.branch 10 (.contra 72) (.dual 2 [(1, 1), (2, 25), (1, 76), (2, 117), (1, 160)]))) (.dual 2 [(1, 9), (2, 16), (2, 76), (1, 90), (2, 92), (1, 145)]))) (.branch 10 (.branch 15 (.contra 14) (.branch 3 (.contra 72) (.dual 2 [(1, 9), (1, 12), (1, 16), (1, 90), (1, 93), (1, 145), (1, 685)]))) (.branch 18 (.branch 9 (.contra 93) (.dual 2 [(2, 17), (1, 22), (2, 67), (1, 90), (1, 117)])) (.dual 2 [(2, 12), (1, 22), (2, 67), (1, 90), (1, 117)])))))) (.branch 12 (.branch 20 (.contra 18) (.dual 2 [(1, 0), (1, 1), (1, 3), (1, 10), (2, 12), (1, 14), (2, 16), (2, 28), (1, 117), (1, 145)])) (.branch 6 (.branch 18 (.pack [28, 6, 0, 80, 5, 7, 399]) (.dual 2 [(2, 0), (2, 5), (2, 7), (1, 78), (1, 80), (2, 100), (1, 400)])) (.branch 24 (.dual 2 [(1, 14), (1, 22), (2, 25), (2, 28), (2, 63), (2, 131), (1, 145)]) (.dual 2 [(1, 9), (1, 14), (2, 28), (2, 69), (1, 117), (2, 130)]))))) (.branch 12 (.branch 4 (.branch 3 (.contra 1) (.branch 6 (.contra 3) (.dual 2 [(1, 2), (1, 9), (1, 10), (2, 16), (1, 22), (1, 31), (1, 76), (2, 81), (1, 82)]))) (.branch 36 (.branch 9 (.contra 12) (.branch 18 (.contra 17) (.dual 8 [(5, 0), (4, 9), (4, 10), (8, 16), (1, 22), (4, 31), (1, 65), (4, 94), (3, 104), (2, 275), (2, 359)]))) (.branch 24 (.branch 8 (.contra 10) (.branch 5 (.branch 20 (.pack [363, 94, 73, 16, 250]) (.dual 2 [(1, 0), (2, 22), (2, 25), (1, 71), (1, 249)])) (.dual 2 [(1, 0), (1, 6), (2, 22), (2, 25), (1, 64)]))) (.dual 2 [(1, 0), (1, 6), (2, 9), (2, 16), (1, 64), (2, 94)])))) (.branch 3 (.branch 18 (.branch 9 (.branch 6 (.contra 6) (.branch 2 (.contra 64) (.dual 2 [(1, 9), (1, 22), (1, 31), (2, 67), (1, 71), (1, 277), (1, 278), (1, 280)]))) (.branch 36 (.branch 4 (.contra 68) (.dual 8 [(3, 0), (5, 7), (2, 9), (2, 22), (4, 25), (4, 31), (1, 65), (2, 118), (4, 277), (4, 343), (4, 681)])) (.branch 24 (.dual 2 [(2, 0), (2, 2), (1, 9), (1, 22), (2, 25), (1, 279)]) (.dual 2 [(2, 0), (1, 2), (2, 9), (1, 67), (1, 276)])))) (.branch 5 (.branch 45 (.branch 9 (.contra 71) (.dual 2 [(2, 0), (1, 9), (1, 22), (2, 31), (2, 67), (1, 279)])) (.dual 2 [(2, 0), (2, 2), (1, 9), (1, 22), (2, 130), (1, 279)])) (.dual 2 [(2, 0), (1, 9), (1, 22), (2, 31), (2, 67), (1, 279)]))) (.branch 6 (.branch 24 (.branch 8 (.contra 5) (.dual 2 [(1, 2), (1, 6), (1, 7), (1, 22), (2, 25), (1, 31), (1, 79), (1, 104), (1, 249)])) (.dual 2 [(2, 6), (2, 7), (1, 31), (2, 78), (1, 89), (1, 343)])) (.branch 5 (.dual 12 [(9, 2), (10, 9), (2, 22), (8, 25), (1, 31), (3, 76), (8, 92), (2, 118), (4, 130), (2, 365)]) (.dual 7 [(5, 9), (2, 22), (3, 25), (5, 31), (1, 118), (2, 312), (4, 313), (1, 319), (1, 678)])))))))
private theorem cert_M720_d60_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60] [] (some 11) cert_M720_d60_c = true := by decide
theorem bound_M720_d60 (S : List Nat) (huff : UnitFractionFreeList S) (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 60) : S.length ≤ 11 := by
  have hpref : prefixDivs divs720 60 = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60] := by decide
  rw [hpref] at hsub
  have h1 := length_le_countP_of_subset S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60] hnd hsub
  have h2 := checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d60_c [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60] [] (some 11) (by decide) (by simp) cert_M720_d60_ok
  exact Nat.le_trans h1 h2

private def cert_M720_d360LLL_c : IndexedCert := (.contra 61)
private theorem cert_M720_d360LLL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 144, 240] [120, 360, 180] (some 9) cert_M720_d360LLL_c = true := by decide
private def cert_M720_d360LLRL_c : IndexedCert := (.branch 45 (.contra 47) (.branch 72 (.contra 52) (.branch 90 (.contra 54) (.branch 40 (.contra 224) (.branch 20 (.branch 15 (.contra 21) (.branch 18 (.contra 26) (.branch 30 (.contra 30) (.branch 24 (.contra 192) (.branch 36 (.contra 196) (.branch 240 (.pack [62, 53, 564, 49, 402, 98, 2]) (.dual 2 [(1, 0), (1, 2), (1, 13), (1, 98), (2, 174), (2, 200), (1, 266), (1, 308), (1, 402)]))))))) (.branch 240 (.branch 48 (.contra 49) (.branch 80 (.contra 53) (.branch 144 (.contra 62) (.branch 15 (.branch 12 (.contra 15) (.branch 16 (.contra 19) (.branch 24 (.contra 549) (.dual 1 [(1, 35), (1, 65), (1, 77), (1, 114), (1, 344)])))) (.branch 30 (.branch 36 (.contra 35) (.branch 18 (.contra 187) (.pack [201, 379, 402, 75, 149]))) (.branch 16 (.pack [149, 175, 172, 101, 254, 465]) (.dual 4 [(3, 0), (1, 6), (2, 12), (2, 17), (1, 64), (4, 281), (4, 402)]))))))) (.branch 30 (.branch 36 (.contra 35) (.branch 18 (.contra 187) (.branch 24 (.contra 201) (.dual 6 [(3, 0), (5, 15), (1, 66), (4, 75), (6, 181), (6, 216), (2, 267), (1, 305), (3, 379), (5, 402), (1, 406)])))) (.branch 15 (.branch 12 (.contra 15) (.branch 24 (.contra 549) (.branch 36 (.branch 9 (.contra 128) (.branch 10 (.contra 135) (.dual 1 [(1, 41), (1, 66), (1, 83), (1, 114), (1, 583)]))) (.dual 2 [(1, 0), (2, 23), (1, 66), (1, 77), (2, 232), (2, 344), (2, 402)])))) (.branch 48 (.branch 80 (.contra 232) (.branch 16 (.branch 12 (.contra 16) (.branch 24 (.contra 25) (.branch 10 (.contra 141) (.dual 2 [(1, 0), (1, 23), (1, 67), (1, 78), (2, 130), (1, 329), (1, 330)])))) (.branch 18 (.branch 36 (.pack [144, 41, 17, 79, 118, 349]) (.dual 2 [(1, 0), (1, 6), (1, 64), (2, 142), (2, 154), (2, 330)])) (.dual 2 [(2, 0), (1, 12), (1, 41), (1, 124), (2, 281), (2, 402)])))) (.branch 5 (.branch 36 (.branch 6 (.contra 83) (.branch 4 (.contra 285) (.dual 4 [(3, 13), (1, 17), (2, 23), (2, 58), (1, 144), (4, 266), (2, 583), (4, 677)]))) (.dual 6 [(4, 0), (2, 6), (4, 13), (3, 23), (3, 58), (3, 88), (2, 91), (2, 267), (6, 281), (1, 330), (2, 402)])) (.branch 12 (.branch 10 (.contra 13) (.dual 8 [(3, 0), (3, 1), (5, 3), (8, 10), (6, 12), (2, 17), (4, 23), (4, 58), (2, 64), (4, 527)])) (.branch 18 (.dual 8 [(8, 6), (4, 23), (4, 58), (1, 63), (7, 68), (1, 118), (2, 142), (6, 402), (4, 566)]) (.dual 2 [(2, 0), (1, 58), (1, 129), (2, 402), (1, 583)])))))))))))))
private theorem cert_M720_d360LLRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 72, 80, 90, 144, 240] [60, 360, 180] (some 9) cert_M720_d360LLRL_c = true := by decide
private def cert_M720_d360LLRRL_c : IndexedCert := (.branch 36 (.contra 35) (.branch 24 (.contra 201) (.branch 40 (.contra 212) (.branch 20 (.branch 12 (.contra 18) (.branch 18 (.contra 26) (.branch 72 (.contra 193) (.branch 90 (.contra 195) (.branch 240 (.pack [62, 564, 194, 630, 69, 366, 14, 353]) (.dual 3 [(1, 0), (2, 2), (3, 14), (3, 38), (1, 69), (3, 174), (1, 241), (1, 334), (2, 366), (2, 478)])))))) (.branch 80 (.branch 48 (.contra 38) (.branch 144 (.contra 58) (.branch 240 (.contra 237) (.branch 90 (.branch 45 (.contra 37) (.branch 72 (.contra 55) (.branch 16 (.contra 577) (.dual 1 [(1, 0), (1, 20), (1, 105), (1, 134), (1, 284)])))) (.branch 45 (.branch 18 (.contra 28) (.branch 72 (.contra 228) (.dual 4 [(3, 1), (4, 4), (1, 14), (1, 243), (1, 305), (1, 406), (3, 421), (2, 462), (2, 496)]))) (.dual 3 [(1, 0), (1, 1), (2, 4), (3, 14), (1, 266), (2, 406), (3, 462), (3, 596)])))))) (.branch 45 (.branch 18 (.contra 28) (.branch 90 (.contra 37) (.branch 72 (.contra 228) (.branch 240 (.branch 144 (.contra 62) (.branch 16 (.contra 570) (.pack [630, 4, 14, 406, 243]))) (.dual 2 [(1, 1), (2, 4), (1, 14), (1, 179), (1, 216), (1, 243), (1, 305), (1, 406), (1, 421), (1, 571)]))))) (.branch 48 (.branch 144 (.contra 216) (.branch 16 (.contra 571) (.branch 240 (.contra 630) (.dual 6 [(4, 0), (2, 4), (4, 14), (1, 55), (2, 64), (2, 127), (1, 282), (3, 284), (2, 305), (6, 406), (4, 596)])))) (.branch 10 (.branch 15 (.contra 14) (.dual 4 [(2, 23), (1, 55), (2, 62), (4, 72), (3, 132), (1, 134), (2, 139), (2, 143), (4, 305), (4, 366)])) (.branch 90 (.branch 72 (.contra 55) (.dual 2 [(2, 0), (2, 20), (1, 60), (1, 105), (2, 284), (1, 406), (1, 463), (1, 528)])) (.branch 8 (.pack [366, 406, 266, 62, 8, 114]) (.dual 8 [(5, 0), (3, 1), (3, 6), (4, 19), (4, 23), (2, 62), (3, 91), (2, 146), (5, 282), (2, 451), (1, 596)])))))))))))
private theorem cert_M720_d360LLRRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 45, 48, 72, 80, 90, 144, 240] [30, 360, 180] (some 9) cert_M720_d360LLRRL_c = true := by decide
private def cert_M720_d360LLRRRL_c : IndexedCert := (.branch 90 (.contra 55) (.branch 45 (.contra 228) (.branch 36 (.branch 24 (.contra 33) (.branch 40 (.contra 39) (.branch 20 (.contra 609) (.branch 48 (.branch 144 (.contra 41) (.branch 16 (.contra 183) (.branch 240 (.contra 219) (.branch 80 (.contra 232) (.dual 2 [(1, 8), (1, 12), (2, 68), (2, 83), (1, 112), (2, 135)]))))) (.branch 12 (.pack [112, 12, 17, 132, 146, 3, 237, 150]) (.branch 15 (.branch 10 (.contra 135) (.branch 9 (.contra 452) (.pack [19, 83, 114, 251, 58]))) (.branch 144 (.branch 80 (.contra 58) (.pack [62, 83, 8, 507, 255])) (.dual 3 [(1, 0), (2, 8), (1, 68), (2, 83), (2, 237), (1, 239), (1, 348), (1, 494), (2, 507)])))))))) (.branch 24 (.branch 18 (.contra 27) (.branch 20 (.contra 192) (.branch 40 (.contra 204) (.branch 16 (.pack [176, 25, 566, 565, 5, 281, 126, 132]) (.dual 2 [(1, 0), (1, 5), (2, 50), (1, 63), (2, 126), (2, 132), (2, 237), (2, 281)]))))) (.branch 12 (.branch 10 (.contra 132) (.branch 15 (.contra 146) (.branch 48 (.pack [231, 16, 50, 232, 1, 409, 26, 91]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 26), (2, 91), (2, 150), (2, 237), (2, 409)])))) (.branch 48 (.branch 144 (.contra 50) (.branch 240 (.contra 231) (.branch 80 (.contra 232) (.branch 15 (.branch 20 (.contra 163) (.dual 2 [(1, 0), (2, 114), (1, 251), (1, 290), (2, 347), (2, 486)])) (.dual 12 [(11, 0), (10, 2), (1, 6), (10, 8), (2, 26), (1, 64), (2, 331), (6, 499), (6, 511), (6, 587)]))))) (.branch 15 (.branch 20 (.contra 163) (.branch 40 (.branch 9 (.contra 456) (.branch 10 (.contra 486) (.pack [251, 19, 320, 114, 58]))) (.branch 144 (.pack [58, 62, 290, 8, 23, 65]) (.dual 2 [(1, 8), (2, 65), (1, 172), (1, 237), (2, 290), (1, 327), (1, 348)])))) (.branch 144 (.branch 80 (.contra 58) (.branch 240 (.contra 62) (.dual 2 [(2, 0), (2, 2), (2, 8), (1, 23), (1, 495), (1, 511)]))) (.branch 20 (.branch 18 (.contra 26) (.dual 2 [(2, 2), (1, 9), (1, 24), (1, 237), (2, 241), (1, 369), (1, 386), (1, 564)])) (.branch 8 (.branch 9 (.contra 8) (.dual 1 [(1, 0), (1, 9), (1, 237), (1, 331)])) (.dual 2 [(2, 0), (1, 172), (1, 237), (1, 306), (1, 348), (1, 511)])))))))))))
private theorem cert_M720_d360LLRRRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 45, 48, 80, 90, 144, 240] [72, 360, 180] (some 9) cert_M720_d360LLRRRL_c = true := by decide
private def cert_M720_d360LLRRRR_c : IndexedCert := (.branch 80 (.branch 144 (.contra 58) (.branch 48 (.contra 232) (.branch 240 (.contra 237) (.branch 24 (.branch 20 (.contra 192) (.branch 16 (.contra 566) (.branch 90 (.pack [625, 202, 206, 185, 281, 377, 134, 420]) (.dual 2 [(2, 0), (2, 10), (1, 39), (1, 40), (1, 43), (2, 126), (2, 142), (2, 281)])))) (.branch 12 (.branch 16 (.contra 527) (.branch 36 (.pack [39, 12, 40, 17, 156, 3, 135, 407]) (.branch 90 (.branch 10 (.contra 134) (.branch 15 (.contra 148) (.dual 2 [(1, 0), (1, 1), (1, 3), (1, 26), (2, 91), (1, 153), (1, 158), (2, 411)]))) (.dual 4 [(1, 0), (3, 1), (1, 3), (2, 7), (4, 91), (2, 107), (2, 114), (2, 153), (4, 536)])))) (.branch 36 (.branch 40 (.contra 39) (.branch 45 (.contra 40) (.branch 20 (.branch 16 (.contra 24) (.branch 18 (.contra 26) (.pack [2, 98, 135, 666]))) (.branch 15 (.branch 10 (.contra 135) (.dual 2 [(1, 0), (1, 68), (1, 79), (2, 327), (2, 454)])) (.dual 2 [(1, 0), (2, 11), (1, 68), (1, 79), (2, 88)]))))) (.branch 15 (.branch 90 (.branch 18 (.contra 20) (.branch 20 (.contra 165) (.dual 2 [(1, 0), (2, 11), (2, 43), (2, 88), (1, 253), (1, 292)]))) (.branch 8 (.branch 18 (.contra 114) (.branch 5 (.contra 327) (.branch 20 (.contra 417) (.dual 2 [(2, 0), (1, 9), (1, 43), (1, 107)])))) (.branch 40 (.pack [486, 43, 24, 320, 257]) (.dual 2 [(1, 2), (1, 6), (2, 24), (2, 65), (1, 92), (1, 297)])))) (.branch 45 (.branch 40 (.contra 43) (.dual 220 [(120, 0), (110, 2), (110, 26), (44, 71), (44, 85), (22, 88), (176, 105), (22, 107), (55, 258), (55, 297), (198, 496)])) (.dual 4 [(3, 0), (2, 2), (2, 11), (2, 26), (2, 88), (2, 105), (2, 140), (1, 257), (1, 296)]))))))))) (.branch 90 (.branch 24 (.branch 18 (.contra 185) (.branch 20 (.contra 192) (.branch 36 (.contra 202) (.branch 40 (.contra 206) (.branch 45 (.contra 625) (.dual 2 [(2, 0), (1, 10), (2, 11), (2, 25), (2, 60), (1, 148), (2, 281), (1, 420)])))))) (.branch 12 (.branch 10 (.contra 134) (.branch 15 (.contra 148) (.branch 36 (.pack [407, 39, 12, 40, 17, 156, 60, 3, 16]) (.branch 20 (.pack [536, 26, 158, 105, 1, 60, 16, 250]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 91), (2, 153), (2, 234), (2, 411), (2, 528)]))))) (.branch 36 (.branch 40 (.contra 39) (.branch 45 (.contra 40) (.branch 15 (.pack [454, 165, 135, 20, 367, 253, 60, 580]) (.branch 48 (.branch 144 (.contra 41) (.pack [219, 580, 105, 83, 509, 261])) (.branch 18 (.branch 20 (.contra 26) (.pack [509, 79, 349, 23, 666])) (.dual 2 [(1, 11), (1, 60), (2, 83), (1, 105), (1, 174), (1, 261), (1, 494), (1, 666)])))))) (.branch 15 (.branch 18 (.contra 20) (.branch 20 (.contra 165) (.dual 2 [(1, 0), (2, 11), (2, 19), (2, 43), (2, 233), (1, 253), (1, 292), (2, 327)]))) (.branch 48 (.branch 144 (.contra 233) (.branch 240 (.contra 234) (.branch 9 (.branch 10 (.contra 11) (.branch 8 (.contra 105) (.dual 1 [(1, 0), (1, 26), (1, 43), (1, 347)]))) (.dual 8 [(2, 0), (2, 2), (6, 26), (7, 43), (3, 78), (2, 102), (1, 107), (6, 266), (1, 371), (5, 501)])))) (.branch 6 (.branch 18 (.pack [6, 26, 102, 296, 0, 23, 85]) (.dual 2 [(2, 0), (1, 2), (1, 11), (1, 43), (2, 60), (1, 85), (1, 105), (1, 371), (1, 388)])) (.branch 240 (.branch 144 (.contra 60) (.dual 2 [(2, 2), (2, 43), (2, 105), (1, 172), (1, 244), (1, 245)])) (.dual 2 [(2, 11), (1, 23), (1, 26), (2, 43), (1, 174), (2, 266)])))))))) (.branch 36 (.branch 40 (.contra 39) (.branch 45 (.contra 40) (.branch 18 (.branch 12 (.contra 17) (.branch 20 (.contra 26) (.dual 2 [(2, 41), (1, 64), (1, 68), (1, 79), (1, 83), (2, 118), (2, 135), (2, 172), (1, 349)]))) (.branch 20 (.branch 12 (.contra 156) (.branch 24 (.contra 192) (.dual 2 [(1, 0), (2, 2), (1, 98), (2, 135), (2, 174), (2, 219), (1, 241)]))) (.branch 48 (.branch 144 (.contra 41) (.branch 240 (.contra 219) (.dual 6 [(2, 0), (4, 3), (1, 12), (1, 16), (2, 63), (5, 130), (6, 135), (2, 266), (2, 281), (2, 338)]))) (.branch 10 (.branch 15 (.contra 135) (.dual 2 [(2, 0), (2, 12), (1, 62), (2, 338), (1, 493), (1, 494)])) (.dual 8 [(5, 0), (3, 5), (8, 12), (4, 19), (4, 62), (1, 63), (4, 281), (2, 327), (2, 329), (2, 667)]))))))) (.branch 18 (.branch 20 (.contra 26) (.branch 40 (.branch 45 (.contra 43) (.branch 12 (.contra 152) (.dual 4 [(1, 9), (4, 64), (3, 114), (2, 142), (4, 172), (2, 281), (2, 296), (2, 320), (1, 486), (4, 599)]))) (.branch 144 (.branch 16 (.contra 23) (.branch 240 (.contra 62) (.branch 45 (.pack [604, 153, 297, 107, 166, 64]) (.dual 10 [(1, 3), (7, 6), (4, 65), (3, 81), (6, 114), (6, 142), (6, 154), (2, 259), (4, 266), (4, 281), (2, 324)])))) (.branch 9 (.branch 6 (.contra 6) (.dual 5 [(5, 64), (3, 81), (1, 91), (2, 92), (2, 107), (3, 114), (1, 123), (3, 142), (5, 172), (2, 281)])) (.branch 8 (.branch 15 (.contra 114) (.dual 2 [(2, 10), (1, 78), (1, 107), (1, 108), (1, 172), (2, 266), (1, 297)])) (.dual 2 [(1, 0), (1, 7), (1, 65), (2, 153), (2, 172), (2, 281)])))))) (.branch 20 (.branch 24 (.contra 192) (.branch 12 (.branch 40 (.contra 536) (.branch 5 (.pack [73, 2, 91, 94, 250, 334, 174]) (.dual 2 [(2, 0), (1, 82), (1, 107), (1, 123), (1, 308), (1, 417), (2, 540), (2, 564)]))) (.branch 5 (.branch 4 (.contra 2) (.branch 8 (.pack [266, 89, 327, 334, 98, 62]) (.dual 2 [(1, 0), (1, 98), (2, 198), (1, 241), (2, 486), (2, 564)]))) (.branch 240 (.branch 144 (.contra 62) (.branch 16 (.contra 564) (.dual 2 [(1, 0), (1, 44), (1, 98), (1, 107), (1, 241), (1, 417), (1, 486), (1, 612)]))) (.dual 2 [(1, 9), (1, 43), (1, 65), (1, 67), (2, 98), (1, 174), (1, 198), (1, 417)]))))) (.branch 24 (.branch 15 (.pack [166, 22, 126, 5, 281, 62, 25, 65]) (.branch 40 (.pack [43, 5, 281, 62, 122, 25, 247]) (.dual 2 [(2, 0), (1, 10), (2, 25), (1, 62), (1, 107), (1, 121), (1, 123), (2, 281)]))) (.branch 10 (.branch 15 (.pack [7, 486, 65, 107, 82, 62, 347]) (.branch 240 (.branch 144 (.contra 62) (.dual 2 [(1, 0), (2, 43), (2, 91), (1, 101), (2, 108), (1, 244)])) (.dual 8 [(5, 0), (3, 1), (1, 3), (2, 9), (2, 43), (2, 91), (6, 107), (2, 124), (2, 324), (4, 347), (4, 495)]))) (.branch 5 (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 43), (2, 62), (2, 327), (2, 347)]) (.branch 12 (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 16), (1, 43), (2, 62), (1, 122), (1, 123)]) (.dual 2 [(2, 0), (1, 43), (2, 62), (1, 468), (1, 471)]))))))))))
private theorem cert_M720_d360LLRRRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 45, 48, 80, 90, 144, 240] [360, 180] (some 10) cert_M720_d360LLRRRR_c = true := by decide
private def cert_M720_d360LLRRR_c : IndexedCert := .branch 72 cert_M720_d360LLRRRL_c cert_M720_d360LLRRRR_c
private theorem cert_M720_d360LLRRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 45, 48, 72, 80, 90, 144, 240] [360, 180] (some 10) cert_M720_d360LLRRR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 45, 48, 72, 80, 90, 144, 240] [360, 180] 10 72 cert_M720_d360LLRRRL_c cert_M720_d360LLRRRR_c
    (by decide) cert_M720_d360LLRRRL_ok cert_M720_d360LLRRRR_ok
private def cert_M720_d360LLRR_c : IndexedCert := .branch 30 cert_M720_d360LLRRL_c cert_M720_d360LLRRR_c
private theorem cert_M720_d360LLRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 72, 80, 90, 144, 240] [360, 180] (some 10) cert_M720_d360LLRR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 72, 80, 90, 144, 240] [360, 180] 10 30 cert_M720_d360LLRRL_c cert_M720_d360LLRRR_c
    (by decide) cert_M720_d360LLRRL_ok cert_M720_d360LLRRR_ok
private def cert_M720_d360LLR_c : IndexedCert := .branch 60 cert_M720_d360LLRL_c cert_M720_d360LLRR_c
private theorem cert_M720_d360LLR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 144, 240] [360, 180] (some 10) cert_M720_d360LLR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 144, 240] [360, 180] 10 60 cert_M720_d360LLRL_c cert_M720_d360LLRR_c
    (by decide) cert_M720_d360LLRL_ok cert_M720_d360LLRR_ok
private def cert_M720_d360LL_c : IndexedCert := .branch 120 cert_M720_d360LLL_c cert_M720_d360LLR_c
private theorem cert_M720_d360LL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] [360, 180] (some 10) cert_M720_d360LL_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] [360, 180] 10 120 cert_M720_d360LLL_c cert_M720_d360LLR_c
    (by decide) cert_M720_d360LLL_ok cert_M720_d360LLR_ok
private def cert_M720_d360LRLL_c : IndexedCert := (.contra 35)
private theorem cert_M720_d360LRLL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] [30, 36, 180] (some 9) cert_M720_d360LRLL_c = true := by decide
private def cert_M720_d360LRLRL_c : IndexedCert := (.contra 40)
private theorem cert_M720_d360LRLRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 40, 48, 60, 72, 80, 90, 120, 144, 240] [45, 36, 180] (some 9) cert_M720_d360LRLRL_c = true := by decide
private def cert_M720_d360LRLRRL_c : IndexedCert := (.branch 90 (.contra 42) (.branch 20 (.contra 196) (.branch 15 (.branch 12 (.contra 15) (.branch 9 (.contra 128) (.branch 10 (.contra 135) (.branch 24 (.branch 40 (.contra 22) (.branch 72 (.contra 33) (.branch 8 (.contra 116) (.branch 120 (.contra 168) (.dual 2 [(2, 19), (1, 41), (1, 58), (1, 66), (1, 83), (1, 285), (1, 398), (1, 557), (1, 680)]))))) (.branch 48 (.branch 144 (.contra 41) (.pack [49, 557, 398, 56, 285, 425, 679])) (.dual 2 [(1, 0), (2, 19), (2, 56), (2, 58), (2, 285), (1, 398), (2, 425), (1, 680)])))))) (.branch 16 (.branch 80 (.contra 583) (.branch 240 (.pack [149, 49, 465, 494, 578, 175, 582, 221, 254, 83]) (.branch 48 (.pack [16, 141, 41, 184, 581, 130, 25, 183, 67, 83]) (.branch 24 (.branch 72 (.contra 33) (.branch 40 (.contra 34) (.branch 120 (.contra 203) (.dual 1 [(1, 0), (1, 10), (1, 129), (1, 144), (1, 285)])))) (.branch 72 (.branch 120 (.contra 56) (.dual 2 [(2, 0), (1, 8), (1, 12), (1, 112), (2, 190), (2, 285), (2, 502)])) (.dual 2 [(2, 0), (1, 9), (1, 12), (1, 13), (2, 23), (1, 45), (1, 106), (2, 285)])))))) (.branch 120 (.branch 40 (.contra 45) (.branch 72 (.contra 56) (.branch 24 (.contra 203) (.dual 2 [(2, 0), (1, 12), (2, 41), (2, 53), (1, 106), (2, 144), (2, 285), (1, 408)])))) (.branch 18 (.branch 12 (.contra 17) (.branch 10 (.contra 144) (.dual 2 [(2, 27), (2, 41), (2, 53), (1, 64), (1, 68), (1, 79), (1, 83), (1, 349), (2, 439)]))) (.branch 240 (.pack [53, 221, 49, 285, 12, 33, 0, 9]) (.branch 24 (.branch 72 (.contra 33) (.branch 40 (.contra 34) (.dual 2 [(1, 0), (1, 5), (2, 12), (2, 41), (1, 63), (2, 285)]))) (.dual 12 [(11, 0), (6, 8), (6, 9), (4, 12), (4, 13), (12, 41), (1, 267), (11, 285), (1, 306), (1, 393), (4, 546)])))))))))
private theorem cert_M720_d360LRLRRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 40, 48, 72, 80, 90, 120, 144, 240] [60, 36, 180] (some 9) cert_M720_d360LRLRRL_c = true := by decide
private def cert_M720_d360LRLRRR_c : IndexedCert := (.branch 120 (.branch 72 (.contra 56) (.branch 24 (.contra 203) (.branch 80 (.branch 48 (.contra 51) (.branch 240 (.contra 57) (.branch 144 (.contra 58) (.branch 20 (.branch 16 (.contra 24) (.branch 18 (.contra 26) (.branch 12 (.contra 156) (.dual 1 [(1, 2), (1, 135), (1, 227), (1, 241), (1, 368)])))) (.branch 8 (.branch 9 (.contra 106) (.pack [408, 368, 88, 227, 135, 68])) (.dual 2 [(1, 12), (2, 68), (2, 83), (2, 135), (1, 151), (2, 227), (1, 467)])))))) (.branch 12 (.branch 9 (.contra 12) (.branch 18 (.contra 17) (.branch 20 (.contra 156) (.branch 8 (.contra 408) (.dual 2 [(2, 1), (1, 16), (1, 41), (1, 60), (2, 83), (2, 135), (1, 227), (1, 578)]))))) (.branch 15 (.branch 10 (.contra 135) (.branch 40 (.contra 553) (.branch 20 (.pack [165, 115, 26, 548, 261, 98, 581]) (.dual 2 [(2, 19), (1, 20), (2, 41), (1, 68), (2, 83), (2, 106), (1, 253)])))) (.branch 48 (.branch 144 (.contra 41) (.branch 16 (.contra 581) (.branch 6 (.pack [368, 83, 44, 0, 79, 98]) (.dual 2 [(1, 2), (1, 26), (1, 44), (1, 68), (2, 106), (1, 227), (1, 234), (1, 269)])))) (.branch 6 (.pack [368, 83, 0, 300, 6, 227, 101]) (.branch 40 (.branch 90 (.contra 227) (.dual 2 [(1, 2), (1, 26), (1, 68), (2, 106), (1, 269), (1, 495), (1, 578), (1, 635)])) (.dual 4 [(2, 2), (1, 23), (2, 60), (2, 68), (4, 106), (1, 173), (1, 174), (2, 269), (1, 494), (1, 509)]))))))))) (.branch 48 (.branch 144 (.contra 41) (.branch 90 (.branch 240 (.contra 234) (.branch 15 (.branch 18 (.contra 20) (.branch 10 (.contra 135) (.branch 12 (.contra 148) (.branch 20 (.contra 165) (.branch 9 (.contra 454) (.pack [557, 183, 253, 83, 22])))))) (.branch 20 (.branch 18 (.contra 26) (.branch 12 (.contra 156) (.branch 80 (.contra 620) (.dual 2 [(2, 0), (2, 2), (1, 11), (2, 46), (1, 130), (2, 440), (1, 501)])))) (.branch 10 (.branch 9 (.contra 11) (.branch 12 (.contra 134) (.branch 16 (.contra 501) (.branch 18 (.contra 509) (.dual 1 [(1, 0), (1, 110), (1, 206), (1, 656)]))))) (.branch 16 (.pack [16, 588, 183, 25, 130, 78, 681, 88]) (.branch 8 (.branch 24 (.pack [5, 10, 206, 33, 118, 338, 63]) (.dual 2 [(1, 0), (2, 8), (2, 17), (1, 371), (1, 654), (2, 656)])) (.dual 4 [(3, 0), (1, 6), (2, 12), (2, 17), (2, 33), (2, 46), (1, 64), (2, 206), (4, 656)]))))))) (.branch 16 (.branch 12 (.contra 16) (.branch 24 (.contra 25) (.branch 9 (.contra 130) (.branch 72 (.contra 183) (.dual 2 [(1, 0), (2, 26), (2, 44), (1, 67), (1, 78), (2, 88), (2, 135)]))))) (.branch 20 (.branch 18 (.contra 26) (.branch 12 (.contra 156) (.dual 4 [(1, 2), (2, 33), (4, 44), (3, 83), (1, 96), (4, 135), (1, 239), (3, 261), (2, 440), (4, 481)]))) (.branch 24 (.branch 72 (.contra 33) (.branch 10 (.branch 15 (.contra 135) (.branch 40 (.contra 519) (.branch 8 (.pack [108, 5, 10, 338, 118, 63]) (.dual 2 [(2, 12), (1, 79), (2, 269), (1, 390), (1, 508)])))) (.dual 2 [(1, 5), (2, 12), (2, 44), (2, 68), (1, 83), (1, 338), (2, 557)]))) (.branch 12 (.branch 9 (.contra 12) (.pack [17, 83, 1, 112, 44, 135])) (.branch 6 (.pack [83, 0, 79, 44, 96, 7]) (.dual 360 [(280, 8), (30, 9), (315, 44), (144, 68), (45, 135), (216, 269), (60, 331), (80, 349), (45, 508), (30, 511), (315, 557)])))))))) (.branch 12 (.branch 9 (.contra 12) (.branch 18 (.contra 17) (.branch 20 (.contra 156) (.branch 10 (.pack [134, 135, 83, 1, 58, 112, 494, 519]) (.dual 2 [(2, 1), (1, 10), (1, 33), (2, 58), (2, 83), (1, 112), (2, 148), (2, 578)]))))) (.branch 15 (.branch 10 (.contra 135) (.branch 20 (.branch 18 (.contra 26) (.branch 90 (.contra 165) (.dual 2 [(1, 0), (2, 2), (1, 98), (2, 164), (2, 170), (2, 174), (1, 241), (2, 440)]))) (.branch 24 (.branch 40 (.contra 22) (.branch 72 (.contra 33) (.dual 2 [(1, 0), (2, 19), (2, 58), (1, 68), (1, 79), (2, 338), (2, 454)]))) (.dual 4 [(1, 8), (4, 19), (1, 20), (4, 58), (3, 68), (4, 83), (2, 170), (1, 239), (2, 425), (3, 454)])))) (.branch 24 (.branch 72 (.contra 33) (.branch 18 (.branch 20 (.contra 26) (.branch 8 (.contra 118) (.dual 2 [(1, 0), (2, 58), (1, 68), (1, 79), (2, 349), (2, 519), (2, 568)]))) (.branch 40 (.branch 90 (.contra 206) (.branch 10 (.contra 519) (.dual 2 [(1, 63), (2, 83), (2, 129), (2, 205), (1, 261), (1, 440)]))) (.branch 20 (.branch 8 (.contra 440) (.dual 1 [(1, 0), (1, 2), (1, 11), (1, 174), (1, 611)])) (.dual 2 [(2, 0), (1, 11), (2, 58), (2, 338), (1, 494), (1, 568)]))))) (.branch 18 (.branch 20 (.contra 26) (.branch 10 (.branch 90 (.contra 509) (.dual 4 [(2, 9), (4, 58), (1, 64), (4, 79), (2, 239), (1, 269), (3, 349), (4, 494), (2, 511)])) (.dual 4 [(2, 23), (1, 46), (2, 58), (4, 79), (2, 222), (3, 239), (4, 349), (2, 578), (1, 654)]))) (.branch 20 (.branch 6 (.pack [300, 83, 98, 0, 611, 388, 174, 96]) (.dual 2 [(2, 2), (1, 9), (1, 11), (1, 46), (2, 174), (1, 239), (1, 241), (2, 611)])) (.branch 10 (.dual 2 [(1, 9), (2, 11), (2, 58), (1, 96), (2, 269), (1, 393), (2, 494)]) (.branch 144 (.branch 80 (.contra 58) (.dual 2 [(2, 60), (2, 83), (1, 239), (1, 466), (1, 674)])) (.dual 2 [(1, 8), (2, 83), (1, 222), (1, 239), (1, 470), (1, 578)]))))))))))
private theorem cert_M720_d360LRLRRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 40, 48, 72, 80, 90, 120, 144, 240] [36, 180] (some 10) cert_M720_d360LRLRRR_c = true := by decide
private def cert_M720_d360LRLRR_c : IndexedCert := .branch 60 cert_M720_d360LRLRRL_c cert_M720_d360LRLRRR_c
private theorem cert_M720_d360LRLRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 40, 48, 60, 72, 80, 90, 120, 144, 240] [36, 180] (some 10) cert_M720_d360LRLRR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 40, 48, 60, 72, 80, 90, 120, 144, 240] [36, 180] 10 60 cert_M720_d360LRLRRL_c cert_M720_d360LRLRRR_c
    (by decide) cert_M720_d360LRLRRL_ok cert_M720_d360LRLRRR_ok
private def cert_M720_d360LRLR_c : IndexedCert := .branch 45 cert_M720_d360LRLRL_c cert_M720_d360LRLRR_c
private theorem cert_M720_d360LRLR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] [36, 180] (some 10) cert_M720_d360LRLR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] [36, 180] 10 45 cert_M720_d360LRLRL_c cert_M720_d360LRLRR_c
    (by decide) cert_M720_d360LRLRL_ok cert_M720_d360LRLRR_ok
private def cert_M720_d360LRL_c : IndexedCert := .branch 30 cert_M720_d360LRLL_c cert_M720_d360LRLR_c
private theorem cert_M720_d360LRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] [36, 180] (some 10) cert_M720_d360LRL_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] [36, 180] 10 30 cert_M720_d360LRLL_c cert_M720_d360LRLR_c
    (by decide) cert_M720_d360LRLL_ok cert_M720_d360LRLR_ok
private def cert_M720_d360LRRLL_c : IndexedCert := (.contra 54)
private theorem cert_M720_d360LRRLL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 72, 80, 120, 144, 240] [60, 90, 180] (some 9) cert_M720_d360LRRLL_c = true := by decide
private def cert_M720_d360LRRLRL_c : IndexedCert := (.branch 72 (.contra 56) (.branch 40 (.contra 227) (.branch 20 (.branch 18 (.contra 26) (.branch 24 (.contra 29) (.branch 15 (.contra 165) (.branch 30 (.contra 195) (.branch 48 (.branch 80 (.contra 51) (.branch 240 (.contra 234) (.branch 144 (.contra 235) (.dual 2 [(1, 0), (2, 2), (1, 16), (1, 98), (1, 158), (1, 241), (2, 405), (1, 593)])))) (.dual 2 [(2, 0), (2, 2), (1, 11), (2, 58), (1, 106), (2, 158), (2, 173), (1, 405)])))))) (.branch 48 (.branch 80 (.contra 51) (.branch 240 (.contra 234) (.branch 144 (.contra 235) (.branch 45 (.branch 30 (.contra 37) (.branch 24 (.contra 210) (.branch 16 (.contra 593) (.dual 2 [(1, 1), (2, 85), (2, 106), (2, 137), (1, 153), (1, 258)])))) (.branch 10 (.pack [501, 134, 11, 405, 102, 32, 65]) (.dual 2 [(2, 0), (1, 16), (1, 20), (1, 25), (2, 106), (1, 148), (1, 186), (2, 284)])))))) (.branch 12 (.branch 10 (.contra 134) (.branch 15 (.contra 148) (.branch 45 (.pack [153, 210, 37, 123, 415, 1, 60, 85, 151]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 58), (2, 91), (2, 111), (2, 186), (2, 529)])))) (.branch 30 (.branch 24 (.contra 32) (.branch 45 (.contra 37) (.dual 2 [(2, 0), (1, 20), (2, 60), (1, 106), (1, 127), (1, 143), (2, 284), (1, 405), (2, 577)]))) (.branch 24 (.pack [186, 552, 210, 58, 74, 378, 568, 405]) (.branch 10 (.branch 9 (.contra 11) (.branch 8 (.contra 405) (.branch 15 (.pack [20, 137, 7, 65, 58, 19]) (.dual 2 [(1, 58), (1, 60), (1, 85), (2, 245), (1, 295), (1, 497)])))) (.branch 8 (.branch 9 (.contra 106) (.dual 2 [(1, 23), (2, 57), (2, 253), (1, 329), (1, 333), (2, 375)])) (.branch 240 (.pack [60, 57, 19, 0, 351]) (.dual 2 [(1, 23), (1, 58), (1, 64), (1, 85), (1, 92), (1, 253), (1, 295)])))))))))))
private theorem cert_M720_d360LRRLRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 72, 80, 144, 240] [120, 90, 180] (some 9) cert_M720_d360LRRLRL_c = true := by decide
private def cert_M720_d360LRRLRR_c : IndexedCert := (.branch 20 (.branch 18 (.contra 26) (.branch 15 (.contra 165) (.branch 30 (.contra 195) (.branch 48 (.branch 240 (.contra 234) (.branch 80 (.contra 620) (.branch 12 (.branch 16 (.contra 16) (.branch 10 (.contra 134) (.pack [540, 158, 1, 46, 10, 98]))) (.branch 16 (.pack [174, 501, 588, 25, 67, 98, 591]) (.dual 4 [(4, 2), (1, 5), (1, 9), (2, 46), (2, 50), (2, 198), (1, 206), (4, 241), (3, 388), (2, 441)]))))) (.branch 12 (.branch 10 (.contra 134) (.branch 45 (.contra 158) (.dual 2 [(1, 1), (1, 2), (2, 10), (2, 24), (2, 46), (2, 60), (1, 73), (2, 98)]))) (.branch 24 (.branch 40 (.contra 206) (.dual 2 [(1, 0), (2, 2), (1, 5), (2, 11), (2, 58), (1, 63), (2, 208), (2, 568)])) (.branch 6 (.branch 9 (.contra 98) (.branch 10 (.contra 388) (.pack [0, 2, 46, 24, 60]))) (.dual 2 [(2, 2), (1, 9), (1, 46), (1, 110), (2, 174), (2, 230), (2, 241)])))))))) (.branch 10 (.branch 9 (.contra 11) (.branch 12 (.contra 134) (.branch 40 (.branch 8 (.contra 9) (.branch 72 (.contra 46) (.branch 24 (.contra 206) (.branch 16 (.branch 80 (.contra 140) (.branch 144 (.contra 495) (.branch 48 (.contra 501) (.dual 1 [(1, 101), (1, 137), (1, 245), (1, 284)])))) (.dual 2 [(1, 0), (2, 44), (2, 58), (1, 102), (2, 137), (1, 245), (2, 284)]))))) (.branch 48 (.branch 240 (.contra 234) (.branch 16 (.contra 501) (.branch 15 (.pack [14, 7, 138, 490, 20, 137, 65, 169]) (.branch 18 (.pack [143, 102, 515, 245, 27, 604]) (.dual 2 [(1, 0), (1, 5), (2, 37), (2, 50), (1, 63), (2, 656)]))))) (.branch 30 (.pack [143, 14, 37, 284, 577, 110, 60, 0]) (.branch 15 (.pack [20, 7, 137, 65, 19, 420, 58]) (.branch 144 (.branch 80 (.contra 58) (.branch 240 (.contra 60) (.dual 2 [(1, 23), (1, 63), (2, 85), (1, 110), (1, 176), (1, 245)]))) (.branch 6 (.pack [102, 0, 101, 85, 110]) (.dual 2 [(1, 110), (1, 230), (2, 245), (1, 340), (1, 504), (1, 568)]))))))))) (.branch 45 (.branch 30 (.contra 37) (.branch 80 (.branch 144 (.contra 58) (.branch 240 (.contra 230) (.branch 9 (.branch 12 (.contra 123) (.branch 48 (.pack [383, 191, 471, 460, 656, 206, 8]) (.branch 72 (.pack [472, 46, 208, 8, 6, 71]) (.branch 5 (.pack [351, 85, 71, 92, 470, 340]) (.dual 2 [(1, 5), (1, 6), (1, 20), (1, 63), (1, 253), (2, 470)]))))) (.branch 15 (.pack [148, 20, 563, 253, 85, 169, 428]) (.branch 24 (.pack [206, 208, 153, 25, 85, 63]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 46), (2, 88), (2, 191)])))))) (.branch 24 (.branch 40 (.contra 206) (.branch 72 (.contra 208) (.branch 18 (.pack [434, 20, 153, 258, 568, 85, 604]) (.dual 2 [(1, 0), (2, 25), (2, 60), (2, 123), (1, 253), (1, 292), (2, 340)])))) (.branch 12 (.pack [148, 123, 153, 60, 1, 411, 85, 16]) (.branch 48 (.branch 240 (.contra 234) (.branch 16 (.pack [471, 588, 591, 20, 67, 85]) (.dual 4 [(2, 0), (2, 8), (3, 20), (2, 46), (1, 85), (3, 287), (1, 292), (1, 604), (2, 654)]))) (.branch 15 (.branch 18 (.contra 20) (.dual 6 [(3, 0), (2, 8), (2, 19), (4, 46), (4, 60), (4, 92), (3, 253), (3, 292), (2, 329), (2, 428)])) (.dual 8 [(1, 0), (6, 8), (4, 23), (2, 46), (4, 60), (1, 71), (7, 85), (4, 258), (4, 585), (2, 654)]))))))) (.branch 15 (.branch 18 (.contra 20) (.branch 12 (.contra 148) (.branch 24 (.branch 40 (.contra 22) (.branch 72 (.contra 169) (.branch 8 (.contra 420) (.dual 2 [(1, 0), (1, 19), (1, 25), (2, 58), (2, 127), (1, 167), (1, 253), (1, 292)])))) (.branch 80 (.branch 144 (.contra 58) (.dual 2 [(1, 0), (2, 46), (2, 88), (1, 253), (1, 292), (2, 460), (2, 634)])) (.dual 2 [(1, 0), (2, 46), (2, 127), (2, 234), (1, 253), (1, 292), (2, 329)]))))) (.branch 48 (.branch 240 (.contra 234) (.branch 16 (.branch 12 (.contra 16) (.branch 24 (.contra 25) (.branch 40 (.contra 588) (.dual 6 [(3, 0), (3, 8), (4, 23), (6, 38), (1, 50), (3, 67), (3, 78), (1, 329), (2, 331), (3, 347)])))) (.branch 144 (.pack [216, 50, 58, 124, 206, 324, 259]) (.branch 24 (.branch 40 (.contra 206) (.dual 8 [(2, 0), (2, 3), (4, 5), (4, 10), (5, 27), (5, 38), (3, 64), (2, 91), (3, 242), (3, 284), (3, 656)])) (.dual 770 [(350, 0), (308, 3), (110, 6), (154, 8), (539, 38), (385, 46), (420, 64), (77, 91), (231, 284), (231, 331), (385, 411), (231, 656)]))))) (.branch 40 (.branch 72 (.contra 46) (.branch 24 (.contra 206) (.branch 80 (.branch 144 (.contra 58) (.dual 2 [(1, 0), (2, 284), (1, 371), (2, 470), (2, 534), (1, 654)])) (.dual 2 [(1, 3), (1, 6), (1, 23), (1, 60), (1, 91), (1, 178), (1, 284), (2, 654)])))) (.branch 144 (.branch 80 (.contra 58) (.branch 240 (.contra 60) (.dual 9 [(8, 0), (1, 1), (1, 3), (5, 8), (4, 10), (6, 23), (3, 27), (2, 91), (2, 129), (1, 150), (7, 284)]))) (.branch 9 (.branch 12 (.branch 5 (.contra 91) (.dual 4 [(3, 0), (2, 8), (2, 10), (4, 81), (1, 99), (1, 242), (2, 529), (2, 577), (2, 634)])) (.dual 2 [(1, 0), (1, 6), (2, 8), (1, 64), (2, 284), (2, 568)])) (.dual 12 [(11, 0), (1, 1), (1, 3), (4, 10), (8, 27), (4, 88), (4, 284), (4, 331), (6, 529), (2, 577), (6, 634)])))))))))
private theorem cert_M720_d360LRRLRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 72, 80, 144, 240] [90, 180] (some 10) cert_M720_d360LRRLRR_c = true := by decide
private def cert_M720_d360LRRLR_c : IndexedCert := .branch 120 cert_M720_d360LRRLRL_c cert_M720_d360LRRLRR_c
private theorem cert_M720_d360LRRLR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 72, 80, 120, 144, 240] [90, 180] (some 10) cert_M720_d360LRRLR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 72, 80, 120, 144, 240] [90, 180] 10 120 cert_M720_d360LRRLRL_c cert_M720_d360LRRLRR_c
    (by decide) cert_M720_d360LRRLRL_ok cert_M720_d360LRRLRR_ok
private def cert_M720_d360LRRL_c : IndexedCert := .branch 60 cert_M720_d360LRRLL_c cert_M720_d360LRRLR_c
private theorem cert_M720_d360LRRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 144, 240] [90, 180] (some 10) cert_M720_d360LRRL_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 144, 240] [90, 180] 10 60 cert_M720_d360LRRLL_c cert_M720_d360LRRLR_c
    (by decide) cert_M720_d360LRRLL_ok cert_M720_d360LRRLR_ok
private def cert_M720_d360LRRRL_c : IndexedCert := (.branch 80 (.contra 58) (.branch 48 (.branch 72 (.contra 50) (.branch 30 (.contra 216) (.branch 120 (.contra 235) (.branch 60 (.branch 45 (.contra 47) (.branch 240 (.contra 49) (.branch 20 (.contra 617) (.branch 16 (.pack [16, 23, 25, 184, 141, 324, 67, 459]) (.branch 15 (.pack [459, 15, 490, 324, 22, 66]) (.dual 2 [(1, 34), (1, 63), (2, 124), (1, 240), (2, 324), (2, 514)])))))) (.branch 12 (.branch 16 (.contra 16) (.pack [540, 154, 124, 44, 1, 10, 324, 490])) (.branch 16 (.pack [174, 23, 25, 78, 44, 329, 471, 490]) (.branch 18 (.pack [26, 604, 259, 44, 324, 435, 490]) (.branch 240 (.branch 40 (.contra 44) (.dual 2 [(1, 0), (1, 5), (1, 63), (2, 121), (2, 287), (2, 548)])) (.dual 4 [(3, 0), (2, 2), (1, 5), (2, 9), (2, 22), (1, 63), (2, 198), (2, 287), (2, 490)]))))))))) (.branch 120 (.branch 72 (.contra 56) (.branch 30 (.branch 24 (.contra 32) (.branch 40 (.contra 36) (.branch 20 (.pack [26, 174, 18, 30, 608, 95, 69, 14, 478]) (.branch 60 (.branch 45 (.contra 47) (.branch 18 (.contra 187) (.pack [573, 236, 379, 75, 423, 13]))) (.branch 9 (.pack [106, 464, 305, 6, 91, 451, 243]) (.dual 2 [(1, 1), (2, 4), (2, 14), (2, 23), (1, 111), (2, 214), (1, 238)])))))) (.branch 60 (.branch 40 (.contra 45) (.branch 45 (.contra 47) (.branch 240 (.contra 236) (.branch 24 (.pack [569, 186, 29, 168, 391, 74, 10]) (.dual 8 [(7, 0), (6, 2), (6, 13), (2, 15), (2, 21), (8, 23), (1, 66), (1, 77), (6, 106), (2, 109), (2, 344)]))))) (.branch 24 (.branch 20 (.contra 29) (.branch 18 (.contra 186) (.branch 16 (.contra 569) (.dual 2 [(2, 10), (1, 22), (1, 65), (2, 74), (1, 247), (2, 378), (2, 626)])))) (.branch 20 (.branch 18 (.contra 26) (.branch 16 (.contra 174) (.branch 12 (.branch 40 (.contra 157) (.dual 1 [(1, 3), (1, 73), (1, 115), (1, 123), (1, 485)])) (.dual 2 [(2, 0), (2, 2), (2, 106), (1, 136), (1, 488), (1, 635)])))) (.branch 16 (.branch 18 (.contra 23) (.branch 12 (.contra 530) (.dual 2 [(2, 0), (1, 19), (1, 92), (1, 106), (1, 329), (1, 495), (1, 498), (1, 635)]))) (.branch 9 (.branch 8 (.contra 106) (.dual 2 [(1, 0), (1, 6), (1, 64), (1, 91), (1, 92), (1, 121), (1, 123), (1, 136), (1, 635)])) (.branch 40 (.pack [635, 189, 9, 84, 1]) (.dual 2 [(1, 0), (2, 87), (1, 258), (1, 297), (2, 485)]))))))))) (.branch 60 (.branch 45 (.contra 47) (.branch 240 (.contra 236) (.branch 20 (.branch 15 (.contra 21) (.branch 18 (.contra 26) (.branch 30 (.contra 30) (.branch 16 (.contra 174) (.dual 1 [(1, 0), (1, 2), (1, 8), (1, 13), (1, 34)]))))) (.branch 40 (.branch 24 (.contra 34) (.branch 16 (.pack [495, 23, 573, 589, 469, 97, 15]) (.branch 15 (.pack [15, 97, 190, 14, 66, 344]) (.dual 2 [(2, 0), (1, 9), (1, 75), (1, 91), (1, 113), (2, 190), (1, 305)])))) (.branch 9 (.branch 30 (.branch 18 (.contra 187) (.branch 6 (.contra 379) (.pack [573, 8, 305, 15, 267]))) (.dual 2 [(2, 6), (2, 8), (2, 13), (1, 66), (2, 129), (1, 267), (1, 344)])) (.branch 12 (.pack [13, 15, 23, 3, 10, 274]) (.dual 10 [(8, 0), (4, 23), (2, 27), (1, 63), (1, 65), (8, 75), (2, 77), (7, 116), (2, 187), (2, 331), (6, 502)]))))))) (.branch 9 (.branch 20 (.branch 18 (.contra 26) (.branch 6 (.contra 98) (.branch 16 (.contra 174) (.dual 2 [(1, 2), (2, 9), (1, 91), (2, 241), (1, 308), (2, 475), (2, 478), (2, 548)])))) (.branch 45 (.branch 12 (.contra 123) (.branch 30 (.pack [179, 100, 214, 28, 243, 305, 92, 8]) (.branch 72 (.branch 8 (.contra 8) (.branch 24 (.contra 208) (.dual 2 [(1, 6), (1, 23), (2, 71), (2, 121), (1, 294), (2, 456)]))) (.branch 18 (.pack [23, 6, 258, 92, 434, 121]) (.dual 5 [(5, 0), (3, 9), (1, 19), (4, 92), (2, 121), (3, 129), (1, 329), (2, 623)]))))) (.branch 10 (.branch 240 (.contra 121) (.dual 4 [(1, 0), (3, 6), (4, 8), (2, 22), (1, 64), (2, 65), (4, 91), (2, 129), (4, 305), (2, 495)])) (.branch 24 (.branch 16 (.contra 129) (.branch 72 (.pack [99, 8, 27, 309, 242, 226, 356]) (.dual 2 [(1, 4), (1, 6), (1, 22), (2, 63), (1, 81), (1, 91), (1, 451), (1, 623)]))) (.branch 18 (.pack [6, 23, 64, 81, 8, 93, 162]) (.dual 4 [(3, 0), (1, 1), (1, 4), (3, 8), (2, 19), (3, 91), (1, 117), (2, 178), (1, 456)])))))) (.branch 240 (.branch 15 (.branch 16 (.contra 19) (.branch 18 (.contra 162) (.branch 12 (.contra 525) (.branch 20 (.contra 548) (.branch 10 (.pack [488, 7, 14, 65, 404, 22]) (.dual 2 [(1, 0), (1, 5), (2, 214), (1, 226), (1, 551), (1, 657)])))))) (.branch 16 (.branch 18 (.contra 23) (.branch 20 (.contra 174) (.dual 2 [(2, 0), (1, 176), (2, 179), (1, 226), (2, 315), (2, 329), (1, 623)]))) (.branch 30 (.branch 45 (.contra 214) (.branch 20 (.contra 608) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 90), (2, 226), (2, 506)]))) (.branch 12 (.pack [485, 1, 10, 26, 226, 322]) (.dual 2 [(1, 0), (1, 2), (1, 26), (1, 258), (1, 322), (2, 404), (2, 623)]))))) (.branch 18 (.branch 16 (.contra 23) (.branch 20 (.contra 26) (.branch 45 (.branch 30 (.contra 28) (.branch 12 (.contra 153) (.dual 4 [(1, 0), (2, 7), (2, 22), (3, 258), (1, 297), (2, 331), (2, 434), (2, 511)]))) (.dual 4 [(1, 0), (3, 1), (1, 3), (2, 4), (2, 9), (2, 14), (2, 22), (2, 27), (2, 331)])))) (.branch 24 (.branch 8 (.pack [5, 10, 208, 63, 174, 90, 22]) (.branch 16 (.branch 20 (.contra 174) (.branch 72 (.contra 176) (.dual 4 [(3, 0), (1, 1), (1, 3), (2, 22), (2, 82), (4, 179), (2, 495)]))) (.dual 2 [(2, 0), (1, 2), (1, 18), (1, 22), (1, 82), (1, 145), (2, 208)]))) (.branch 20 (.branch 16 (.contra 174) (.dual 2 [(1, 0), (2, 2), (1, 9), (2, 18), (1, 65), (1, 373), (1, 559)])) (.branch 6 (.pack [0, 4, 3, 7, 373]) (.dual 2 [(2, 1), (1, 9), (1, 14), (1, 179), (1, 329), (1, 559)])))))))))))
private theorem cert_M720_d360LRRRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 240] [144, 180] (some 10) cert_M720_d360LRRRL_c = true := by decide
private def cert_M720_d360LRRRRL_c : IndexedCert := (.branch 72 (.contra 56) (.branch 30 (.branch 24 (.contra 32) (.branch 40 (.contra 36) (.branch 20 (.branch 12 (.contra 18) (.branch 18 (.contra 26) (.branch 60 (.contra 30) (.dual 2 [(1, 2), (1, 4), (2, 14), (2, 24), (1, 80), (2, 215), (2, 238), (2, 478)])))) (.branch 48 (.branch 80 (.contra 38) (.branch 16 (.contra 180) (.branch 240 (.contra 215) (.dual 2 [(2, 1), (2, 4), (2, 14), (1, 28), (1, 47), (2, 106), (1, 187)])))) (.branch 60 (.branch 45 (.contra 47) (.branch 18 (.contra 187) (.dual 2 [(2, 0), (1, 13), (1, 14), (1, 15), (1, 53), (2, 75), (2, 106), (1, 181), (1, 572)]))) (.branch 9 (.branch 8 (.contra 106) (.dual 4 [(2, 14), (2, 19), (1, 28), (2, 57), (3, 64), (4, 91), (3, 100), (1, 256), (1, 295), (2, 305)])) (.dual 4 [(1, 1), (4, 4), (3, 14), (1, 19), (4, 28), (2, 57), (3, 111), (1, 139), (1, 238), (2, 256)]))))))) (.branch 80 (.branch 48 (.contra 51) (.branch 240 (.contra 57) (.branch 24 (.branch 20 (.contra 29) (.branch 16 (.contra 177) (.branch 18 (.contra 186) (.dual 2 [(2, 10), (1, 22), (2, 47), (1, 65), (2, 74), (1, 247), (2, 378)])))) (.branch 60 (.branch 40 (.contra 45) (.branch 45 (.contra 47) (.branch 12 (.pack [151, 13, 15, 3, 26, 106]) (.dual 2 [(1, 0), (2, 26), (1, 66), (1, 106), (1, 109), (1, 295), (1, 344), (1, 503)])))) (.branch 9 (.branch 8 (.contra 106) (.branch 12 (.pack [151, 123, 91, 6, 1, 157]) (.branch 6 (.pack [6, 98, 7, 295, 0, 84]) (.dual 2 [(1, 2), (1, 24), (2, 64), (1, 92), (1, 136), (1, 140)])))) (.branch 20 (.pack [26, 24, 115, 2, 157, 0]) (.branch 16 (.branch 12 (.contra 151) (.dual 1 [(1, 7), (1, 88), (1, 189), (1, 256)])) (.dual 2 [(1, 1), (2, 136), (1, 153), (2, 248), (1, 258)])))))))) (.branch 60 (.branch 40 (.contra 45) (.branch 45 (.contra 47) (.branch 15 (.branch 12 (.contra 15) (.branch 20 (.contra 21) (.branch 24 (.contra 168) (.dual 4 [(3, 6), (1, 7), (2, 19), (2, 49), (4, 66), (3, 87), (1, 109), (2, 141), (1, 344)])))) (.branch 12 (.branch 10 (.contra 13) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 10), (1, 16), (2, 26), (1, 49), (2, 91), (1, 149)])) (.dual 8 [(5, 0), (5, 2), (2, 26), (4, 49), (1, 103), (5, 106), (3, 109), (4, 141), (2, 175), (6, 186), (3, 267), (2, 293)]))))) (.branch 5 (.branch 20 (.branch 4 (.contra 2) (.branch 18 (.contra 26) (.branch 24 (.contra 29) (.branch 8 (.pack [70, 89, 87, 106, 248, 335]) (.branch 12 (.pack [157, 73, 94, 91, 250, 539]) (.dual 2 [(1, 0), (1, 44), (1, 84), (2, 92), (1, 173), (1, 276)])))))) (.branch 9 (.branch 12 (.contra 91) (.branch 8 (.contra 106) (.branch 6 (.pack [6, 378, 84, 0, 92, 323]) (.dual 2 [(1, 65), (1, 71), (2, 74), (1, 346), (1, 347), (2, 350), (1, 489)])))) (.branch 8 (.branch 3 (.contra 70) (.branch 15 (.contra 87) (.dual 1 [(1, 9), (1, 74), (1, 153), (1, 248), (1, 328)]))) (.branch 24 (.branch 4 (.contra 74) (.branch 18 (.contra 186) (.dual 2 [(1, 19), (1, 25), (2, 84), (2, 273), (1, 489)]))) (.branch 6 (.pack [84, 0, 3, 323, 7]) (.dual 4 [(1, 1), (1, 16), (2, 19), (1, 67), (2, 153), (2, 189), (2, 270), (2, 489)])))))) (.branch 24 (.branch 20 (.contra 29) (.branch 18 (.contra 186) (.branch 6 (.pack [378, 5, 0, 3, 22, 25]) (.branch 48 (.branch 16 (.contra 25) (.dual 2 [(1, 63), (1, 106), (1, 123), (2, 167), (1, 247), (1, 317)])) (.dual 2 [(1, 10), (2, 19), (1, 106), (1, 123), (2, 247)]))))) (.branch 9 (.branch 8 (.contra 106) (.branch 18 (.pack [6, 26, 64, 189, 81, 19]) (.dual 4 [(1, 0), (2, 3), (1, 7), (1, 19), (2, 44), (2, 123), (2, 136), (1, 173), (3, 241), (2, 471)]))) (.branch 10 (.branch 15 (.pack [7, 136, 65, 115, 82, 489]) (.dual 4 [(2, 0), (2, 1), (1, 3), (2, 9), (1, 16), (2, 26), (1, 78), (2, 108), (2, 173), (2, 189)])) (.dual 4 [(2, 0), (1, 1), (2, 3), (1, 16), (2, 19), (2, 26), (2, 44), (1, 67), (2, 115), (2, 189)])))))))))
private theorem cert_M720_d360LRRRRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 240] [120, 180] (some 10) cert_M720_d360LRRRRL_c = true := by decide
private def cert_M720_d360LRRRRRL_c : IndexedCert := (.branch 5 (.branch 12 (.contra 91) (.branch 30 (.branch 6 (.contra 4) (.branch 18 (.contra 93) (.branch 20 (.contra 353) (.branch 60 (.pack [75, 47, 267, 344, 8, 53, 34, 347]) (.branch 24 (.branch 8 (.contra 90) (.branch 72 (.contra 356) (.dual 2 [(1, 19), (1, 22), (1, 25), (1, 38), (2, 71), (1, 205), (2, 305)]))) (.dual 4 [(3, 8), (2, 14), (2, 38), (4, 71), (1, 117), (2, 178), (2, 283), (2, 305), (2, 347), (1, 456)])))))) (.branch 48 (.branch 16 (.contra 347) (.branch 80 (.branch 6 (.contra 86) (.branch 18 (.contra 352) (.branch 60 (.pack [289, 47, 49, 267, 200, 344, 8, 34]) (.dual 2 [(2, 2), (1, 8), (2, 44), (2, 71), (2, 138), (1, 341), (1, 701)])))) (.branch 60 (.pack [49, 267, 344, 47, 2, 6, 34, 8]) (.branch 72 (.branch 8 (.contra 8) (.branch 20 (.pack [2, 699, 98, 26, 475, 354, 241, 92]) (.branch 24 (.pack [27, 99, 208, 167, 242, 306]) (.dual 4 [(1, 6), (2, 7), (4, 44), (3, 64), (1, 71), (2, 92), (1, 249)])))) (.branch 20 (.pack [2, 26, 98, 44, 92, 241]) (.branch 45 (.pack [92, 71, 44, 249, 434]) (.dual 2 [(1, 0), (1, 6), (2, 22), (1, 64), (2, 108)]))))))) (.branch 45 (.branch 60 (.contra 47) (.branch 3 (.contra 71) (.branch 15 (.contra 92) (.dual 4 [(4, 2), (4, 6), (3, 9), (1, 88), (3, 208), (2, 230), (2, 346), (1, 357), (1, 472)])))) (.branch 20 (.branch 4 (.contra 2) (.branch 18 (.contra 26) (.branch 6 (.contra 98) (.dual 1 [(1, 9), (1, 21), (1, 24), (1, 241), (1, 475)])))) (.branch 60 (.branch 3 (.contra 267) (.branch 15 (.contra 344) (.branch 40 (.branch 24 (.contra 34) (.dual 2 [(1, 6), (2, 9), (2, 53), (1, 190), (1, 382)])) (.dual 4 [(1, 5), (3, 6), (2, 8), (1, 27), (2, 53), (1, 88), (2, 175), (1, 348)])))) (.branch 72 (.branch 8 (.contra 8) (.dual 4 [(1, 7), (1, 19), (1, 27), (3, 64), (3, 99), (1, 252), (3, 306), (3, 348), (1, 456)])) (.branch 6 (.branch 18 (.contra 6) (.dual 4 [(4, 0), (3, 5), (2, 7), (2, 101), (1, 205), (1, 370), (2, 395)])) (.dual 6 [(2, 9), (3, 19), (2, 22), (6, 64), (3, 88), (2, 205), (1, 419)]))))))))) (.branch 60 (.branch 45 (.contra 47) (.branch 15 (.branch 12 (.contra 15) (.branch 20 (.contra 21) (.branch 40 (.branch 24 (.contra 22) (.branch 72 (.contra 456) (.dual 2 [(1, 0), (2, 9), (2, 53), (1, 66), (1, 77), (2, 184), (2, 187)]))) (.branch 240 (.pack [53, 19, 49, 8, 187, 77, 65]) (.dual 8 [(6, 6), (2, 7), (6, 8), (3, 14), (4, 25), (2, 27), (1, 38), (8, 66), (2, 116), (3, 138), (4, 181)]))))) (.branch 20 (.pack [26, 30, 98, 241, 8, 308, 24, 34, 49]) (.branch 40 (.branch 24 (.contra 34) (.branch 240 (.branch 48 (.contra 44) (.branch 80 (.contra 53) (.dual 6 [(2, 0), (1, 9), (1, 13), (4, 64), (5, 113), (4, 178), (2, 187), (2, 293), (4, 306), (2, 382)]))) (.branch 6 (.pack [97, 379, 382, 6, 0, 13, 184]) (.dual 2 [(2, 13), (1, 38), (1, 181), (1, 184), (2, 190), (2, 240)])))) (.branch 240 (.pack [53, 49, 8, 187, 13, 175, 0]) (.branch 18 (.pack [187, 6, 8, 13, 64, 606]) (.dual 2 [(1, 0), (1, 1), (2, 8), (1, 13), (2, 25), (1, 305), (1, 379)]))))))) (.branch 45 (.branch 12 (.contra 123) (.branch 72 (.branch 8 (.contra 8) (.branch 24 (.contra 208) (.branch 20 (.pack [478, 482, 98, 26, 241, 312, 702, 24]) (.dual 2 [(1, 0), (1, 6), (1, 64), (2, 230), (2, 305), (2, 456), (2, 471)])))) (.branch 30 (.pack [28, 478, 100, 243, 305, 471, 230, 117]) (.branch 6 (.pack [98, 6, 0, 5, 471, 7, 230]) (.branch 48 (.branch 16 (.contra 471) (.branch 80 (.branch 18 (.contra 191) (.branch 240 (.contra 230) (.dual 4 [(1, 63), (2, 138), (3, 241), (2, 429), (1, 442), (2, 522)]))) (.dual 2 [(2, 44), (1, 63), (1, 64), (2, 312), (1, 434)]))) (.branch 3 (.dual 4 [(3, 9), (2, 19), (1, 22), (2, 24), (1, 63), (1, 65), (2, 230), (2, 241), (4, 258)]) (.dual 2 [(1, 9), (1, 22), (1, 26), (2, 230), (1, 312), (1, 434)]))))))) (.branch 10 (.branch 15 (.pack [7, 14, 8, 65, 26, 82, 19, 22, 138]) (.branch 20 (.branch 18 (.contra 26) (.branch 6 (.contra 98) (.dual 2 [(1, 9), (1, 18), (2, 24), (1, 44), (1, 108), (2, 241), (1, 305), (1, 308), (2, 475)]))) (.branch 24 (.branch 40 (.pack [145, 9, 104, 247, 27, 317, 140, 44]) (.dual 2 [(1, 6), (2, 25), (1, 27), (2, 63), (1, 99), (2, 133), (2, 305)])) (.dual 2 [(1, 0), (1, 6), (2, 8), (1, 16), (1, 44), (1, 64), (1, 133), (1, 140), (2, 305)])))) (.branch 20 (.branch 18 (.contra 26) (.branch 6 (.contra 98) (.dual 8 [(6, 8), (4, 19), (4, 22), (3, 24), (5, 38), (3, 44), (2, 119), (1, 178), (8, 241), (8, 308), (2, 475)]))) (.branch 24 (.branch 8 (.pack [5, 8, 10, 63, 25, 22, 598]) (.branch 18 (.pack [6, 27, 64, 81, 25, 22, 598]) (.dual 2 [(2, 1), (1, 19), (1, 22), (1, 25), (1, 38), (2, 99), (1, 205)]))) (.branch 18 (.pack [6, 8, 64, 81, 38, 19]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 8), (2, 19), (2, 38)]))))))))
private theorem cert_M720_d360LRRRRRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 240] [9, 180] (some 10) cert_M720_d360LRRRRRL_c = true := by decide
private def cert_M720_d360LRRRRRR_c : IndexedCert := (.branch 60 (.branch 45 (.contra 47) (.branch 15 (.branch 12 (.contra 15) (.branch 20 (.contra 21) (.branch 40 (.branch 24 (.contra 22) (.branch 48 (.branch 240 (.contra 44) (.branch 16 (.contra 184) (.dual 2 [(2, 0), (1, 9), (1, 75), (1, 117), (1, 138), (2, 190), (1, 289)]))) (.dual 4 [(3, 7), (2, 19), (2, 53), (3, 75), (1, 77), (1, 140), (1, 181), (4, 190), (4, 240)]))) (.branch 48 (.branch 240 (.contra 49) (.branch 16 (.pack [396, 141, 25, 187, 679, 88]) (.dual 2 [(1, 0), (1, 7), (1, 65), (2, 75), (2, 116), (2, 606)]))) (.dual 4 [(2, 0), (3, 14), (2, 19), (3, 27), (2, 53), (1, 65), (1, 66), (1, 75), (2, 77), (2, 88), (1, 116), (1, 331)]))))) (.branch 48 (.branch 240 (.contra 49) (.branch 20 (.branch 18 (.contra 26) (.branch 30 (.contra 30) (.branch 80 (.contra 200) (.dual 4 [(1, 0), (4, 2), (3, 5), (1, 13), (2, 16), (1, 34), (1, 113), (2, 184), (3, 246)])))) (.branch 16 (.pack [16, 141, 25, 184, 78, 187, 88]) (.branch 40 (.branch 24 (.contra 34) (.dual 2 [(2, 0), (1, 9), (1, 13), (1, 38), (1, 75), (1, 113), (2, 190), (1, 289)])) (.dual 2 [(1, 0), (1, 5), (2, 13), (1, 63), (2, 75), (2, 606)]))))) (.branch 30 (.branch 20 (.contra 30) (.branch 18 (.contra 187) (.dual 4 [(4, 0), (3, 13), (4, 34), (2, 53), (4, 75), (1, 139), (1, 149), (2, 181)]))) (.branch 40 (.branch 24 (.contra 34) (.dual 2 [(2, 0), (2, 2), (1, 9), (1, 13), (2, 53), (1, 113), (2, 190)])) (.branch 12 (.branch 10 (.contra 13) (.dual 4 [(2, 0), (2, 1), (2, 3), (3, 10), (4, 26), (2, 53), (1, 88), (2, 149), (1, 361)])) (.branch 20 (.pack [26, 2, 103, 53, 63]) (.dual 2 [(2, 0), (1, 27), (1, 53), (1, 88), (1, 175), (1, 331)])))))))) (.branch 80 (.branch 240 (.branch 45 (.contra 230) (.branch 15 (.branch 16 (.contra 19) (.branch 12 (.contra 147) (.branch 20 (.contra 164) (.branch 24 (.pack [167, 419, 22, 291, 27, 14]) (.dual 2 [(1, 0), (2, 14), (2, 44), (1, 252), (1, 291), (2, 331)]))))) (.branch 20 (.branch 16 (.contra 24) (.branch 18 (.contra 26) (.branch 30 (.contra 194) (.dual 2 [(2, 0), (2, 2), (1, 108), (1, 133), (1, 159), (2, 205)])))) (.branch 10 (.branch 12 (.contra 133) (.branch 40 (.pack [9, 140, 44, 205, 511, 0, 283]) (.dual 2 [(1, 0), (2, 27), (1, 101), (2, 108), (1, 244), (2, 283)]))) (.branch 48 (.branch 30 (.contra 38) (.branch 40 (.contra 44) (.dual 2 [(1, 0), (2, 16), (1, 27), (1, 63), (1, 86), (1, 331)]))) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 88), (2, 205), (2, 598)])))))) (.branch 48 (.branch 30 (.contra 38) (.branch 16 (.branch 12 (.contra 16) (.branch 20 (.contra 24) (.branch 24 (.contra 25) (.dual 4 [(1, 0), (1, 67), (3, 78), (4, 88), (2, 138), (2, 140), (4, 591), (2, 647)])))) (.branch 20 (.branch 18 (.contra 26) (.branch 12 (.contra 159) (.dual 2 [(1, 9), (2, 86), (1, 138), (1, 208), (2, 264), (1, 442), (1, 559)]))) (.branch 24 (.dual 2 [(1, 0), (1, 1), (1, 3), (1, 22), (1, 27), (1, 138), (1, 191), (1, 208), (2, 341), (1, 522)]) (.dual 2 [(2, 1), (1, 9), (2, 86), (1, 138), (2, 191), (1, 429)]))))) (.branch 20 (.branch 16 (.contra 24) (.branch 18 (.contra 26) (.branch 12 (.branch 30 (.contra 18) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 9), (2, 94), (2, 208)])) (.dual 2 [(2, 0), (2, 2), (1, 9), (1, 14), (1, 119), (1, 208), (1, 559)])))) (.branch 24 (.branch 8 (.branch 6 (.contra 5) (.branch 12 (.contra 10) (.dual 2 [(1, 9), (1, 14), (1, 22), (1, 27), (1, 28), (2, 63), (2, 88), (1, 208)]))) (.branch 40 (.branch 15 (.contra 22) (.dual 4 [(3, 1), (4, 4), (2, 27), (4, 140), (1, 153), (2, 208), (1, 258)])) (.dual 4 [(3, 0), (1, 7), (2, 14), (2, 27), (2, 28), (1, 65), (2, 208), (4, 361)]))) (.branch 15 (.branch 10 (.pack [7, 14, 82, 65, 140, 331]) (.branch 40 (.branch 45 (.branch 72 (.contra 559) (.dual 4 [(1, 0), (3, 3), (4, 28), (2, 88), (2, 647), (1, 689), (1, 657)])) (.dual 2 [(2, 1), (1, 117), (1, 331), (2, 395), (1, 650)])) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 28), (2, 88)]))) (.branch 18 (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 28), (2, 88), (2, 511)]) (.dual 3 [(1, 0), (2, 1), (2, 4), (1, 9), (1, 88), (2, 140), (1, 413)]))))))) (.branch 24 (.branch 8 (.branch 6 (.contra 5) (.branch 12 (.contra 10) (.dual 2 [(1, 2), (2, 9), (1, 19), (1, 25), (1, 27), (2, 63), (1, 90), (1, 119), (1, 167), (1, 208), (1, 434)]))) (.branch 40 (.branch 15 (.contra 22) (.branch 10 (.pack [104, 145, 247, 44, 208, 317, 26]) (.dual 72 [(32, 0), (40, 1), (27, 2), (6, 3), (36, 4), (36, 25), (36, 26), (18, 27), (36, 44), (18, 153), (36, 178), (54, 208), (9, 363)]))) (.branch 16 (.branch 48 (.contra 25) (.branch 18 (.branch 20 (.contra 26) (.branch 72 (.contra 27) (.dual 2 [(1, 1), (2, 4), (2, 19), (1, 153), (1, 258)]))) (.dual 2 [(2, 0), (1, 2), (1, 18), (1, 19), (1, 82), (1, 139), (2, 208)]))) (.branch 18 (.branch 20 (.contra 26) (.branch 72 (.contra 27) (.dual 8 [(1, 0), (5, 3), (2, 14), (2, 28), (4, 72), (3, 153), (6, 167), (3, 258), (2, 390)]))) (.dual 4 [(1, 0), (2, 1), (2, 2), (1, 4), (2, 7), (1, 18), (1, 73), (2, 167), (4, 208), (2, 517)]))))) (.branch 20 (.branch 18 (.contra 26) (.branch 12 (.branch 30 (.contra 18) (.branch 5 (.pack [73, 2, 94, 250, 89, 360]) (.dual 8 [(3, 0), (3, 1), (5, 3), (2, 9), (4, 16), (4, 19), (4, 44), (2, 65), (6, 413), (2, 559)]))) (.branch 30 (.branch 6 (.pack [80, 4, 0, 7, 400, 373]) (.branch 15 (.branch 10 (.contra 14) (.dual 2 [(2, 2), (1, 19), (1, 117), (1, 422), (1, 559), (1, 591)])) (.dual 12 [(2, 2), (1, 9), (3, 44), (10, 69), (2, 72), (8, 89), (3, 108), (6, 139), (6, 591)]))) (.dual 2 [(2, 0), (2, 2), (1, 9), (1, 19), (1, 108), (1, 559), (1, 591)])))) (.branch 10 (.branch 15 (.branch 6 (.contra 7) (.branch 30 (.contra 14) (.dual 4 [(1, 9), (2, 19), (4, 65), (2, 82), (2, 108), (2, 153), (2, 318), (1, 331), (1, 511), (2, 559)]))) (.branch 16 (.branch 240 (.branch 6 (.contra 101) (.pack [139, 244, 315, 9, 591])) (.dual 4 [(1, 0), (2, 1), (3, 4), (3, 9), (2, 16), (1, 28), (1, 258), (1, 331), (1, 511), (2, 591)])) (.branch 18 (.dual 4 [(1, 0), (3, 3), (2, 28), (2, 72), (4, 108), (1, 153), (1, 258), (4, 511)]) (.dual 2 [(2, 3), (1, 9), (1, 44), (2, 72), (1, 108)])))) (.branch 18 (.branch 45 (.branch 30 (.contra 28) (.branch 12 (.contra 153) (.dual 6 [(3, 0), (3, 19), (3, 44), (3, 258), (3, 297), (4, 331), (1, 559), (1, 591), (2, 686)]))) (.branch 16 (.dual 4 [(4, 0), (4, 16), (2, 19), (1, 117), (2, 178), (3, 331), (1, 650)]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 44), (2, 331)]))) (.branch 16 (.branch 48 (.pack [16, 591, 67, 19, 4]) (.dual 4 [(3, 0), (1, 1), (1, 4), (2, 19), (1, 117), (2, 178), (3, 413), (1, 559)])) (.dual 2 [(1, 0), (1, 1), (1, 4), (1, 44), (1, 413), (1, 422), (1, 559)]))))))))
private theorem cert_M720_d360LRRRRRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 240] [180] (some 11) cert_M720_d360LRRRRRR_c = true := by decide
private def cert_M720_d360LRRRRR_c : IndexedCert := .branch 9 cert_M720_d360LRRRRRL_c cert_M720_d360LRRRRRR_c
private theorem cert_M720_d360LRRRRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 240] [180] (some 11) cert_M720_d360LRRRRR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 240] [180] 11 9 cert_M720_d360LRRRRRL_c cert_M720_d360LRRRRRR_c
    (by decide) cert_M720_d360LRRRRRL_ok cert_M720_d360LRRRRRR_ok
private def cert_M720_d360LRRRR_c : IndexedCert := .branch 120 cert_M720_d360LRRRRL_c cert_M720_d360LRRRRR_c
private theorem cert_M720_d360LRRRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 240] [180] (some 11) cert_M720_d360LRRRR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 240] [180] 11 120 cert_M720_d360LRRRRL_c cert_M720_d360LRRRRR_c
    (by decide) cert_M720_d360LRRRRL_ok cert_M720_d360LRRRRR_ok
private def cert_M720_d360LRRR_c : IndexedCert := .branch 144 cert_M720_d360LRRRL_c cert_M720_d360LRRRR_c
private theorem cert_M720_d360LRRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 144, 240] [180] (some 11) cert_M720_d360LRRR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 120, 144, 240] [180] 11 144 cert_M720_d360LRRRL_c cert_M720_d360LRRRR_c
    (by decide) cert_M720_d360LRRRL_ok cert_M720_d360LRRRR_ok
private def cert_M720_d360LRR_c : IndexedCert := .branch 90 cert_M720_d360LRRL_c cert_M720_d360LRRR_c
private theorem cert_M720_d360LRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] [180] (some 11) cert_M720_d360LRR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] [180] 11 90 cert_M720_d360LRRL_c cert_M720_d360LRRR_c
    (by decide) cert_M720_d360LRRL_ok cert_M720_d360LRRR_ok
private def cert_M720_d360LR_c : IndexedCert := .branch 36 cert_M720_d360LRL_c cert_M720_d360LRR_c
private theorem cert_M720_d360LR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] [180] (some 11) cert_M720_d360LR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240] [180] 11 36 cert_M720_d360LRL_c cert_M720_d360LRR_c
    (by decide) cert_M720_d360LRL_ok cert_M720_d360LRR_ok
private def cert_M720_d360L_c : IndexedCert := .branch 360 cert_M720_d360LL_c cert_M720_d360LR_c
private theorem cert_M720_d360L_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240, 360] [180] (some 11) cert_M720_d360L_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240, 360] [180] 11 360 cert_M720_d360LL_c cert_M720_d360LR_c
    (by decide) cert_M720_d360LL_ok cert_M720_d360LR_ok
private def cert_M720_d360RLL_c : IndexedCert := (.branch 60 (.contra 52) (.branch 90 (.contra 55) (.branch 120 (.branch 45 (.contra 48) (.branch 40 (.contra 225) (.branch 30 (.branch 24 (.contra 32) (.branch 18 (.contra 188) (.branch 20 (.contra 193) (.branch 80 (.branch 48 (.contra 38) (.branch 240 (.contra 57) (.branch 144 (.contra 217) (.branch 16 (.contra 574) (.dual 1 [(1, 14), (1, 95), (1, 282), (1, 543), (1, 651)]))))) (.branch 48 (.branch 144 (.contra 50) (.branch 16 (.contra 180) (.branch 240 (.contra 215) (.dual 1 [(1, 14), (1, 95), (1, 282), (1, 543), (1, 651)])))) (.dual 4 [(3, 14), (1, 19), (2, 62), (1, 139), (4, 238), (4, 282), (4, 380), (4, 543), (2, 576)])))))) (.branch 15 (.branch 12 (.contra 146) (.branch 18 (.contra 161) (.branch 20 (.contra 163) (.branch 24 (.contra 550) (.dual 4 [(1, 0), (2, 7), (4, 19), (2, 50), (2, 51), (2, 87), (2, 223), (3, 251), (1, 290), (2, 345), (2, 403), (2, 452)]))))) (.branch 48 (.branch 144 (.contra 50) (.branch 80 (.contra 51) (.branch 240 (.contra 231) (.branch 36 (.pack [197, 183, 33, 403, 286, 12, 0]) (.dual 2 [(2, 0), (2, 2), (2, 8), (1, 16), (2, 27), (1, 132), (1, 499)]))))) (.branch 24 (.pack [29, 27, 33, 5, 74, 132, 62, 177, 242]) (.branch 36 (.branch 20 (.contra 197) (.dual 2 [(1, 0), (2, 12), (2, 62), (1, 96), (1, 239), (2, 286), (2, 507), (2, 584)])) (.branch 10 (.branch 9 (.contra 120) (.branch 12 (.contra 132) (.branch 8 (.contra 403) (.dual 1 [(1, 0), (1, 2), (1, 23), (1, 57)])))) (.branch 16 (.dual 2 [(2, 0), (2, 2), (2, 8), (1, 23), (1, 57), (1, 150), (1, 151), (1, 172)]) (.dual 4 [(3, 0), (3, 2), (1, 3), (4, 8), (2, 57), (2, 62), (1, 73), (2, 535)])))))))))) (.branch 48 (.branch 144 (.contra 50) (.branch 240 (.contra 231) (.branch 40 (.branch 36 (.contra 39) (.branch 45 (.contra 43) (.branch 24 (.contra 204) (.branch 16 (.contra 587) (.branch 12 (.pack [409, 132, 152, 122, 146, 38, 1, 250]) (.branch 20 (.pack [618, 163, 193, 8, 386, 2]) (.dual 7 [(5, 0), (2, 6), (3, 8), (2, 9), (1, 38), (1, 64), (2, 114), (5, 138), (1, 257), (6, 282), (1, 352)]))))))) (.branch 36 (.branch 24 (.contra 33) (.branch 16 (.contra 183) (.branch 20 (.pack [618, 163, 193, 31, 386, 112, 2, 64]) (.branch 12 (.pack [112, 132, 17, 146, 12, 38, 3, 275]) (.dual 2 [(1, 0), (2, 38), (2, 76), (1, 96), (1, 239), (2, 452), (2, 507)]))))) (.branch 24 (.branch 16 (.contra 25) (.branch 18 (.contra 27) (.branch 15 (.pack [146, 418, 166, 126, 163, 138, 251, 4]) (.branch 30 (.pack [38, 193, 132, 5, 282, 484]) (.dual 2 [(1, 0), (2, 2), (1, 5), (1, 63), (2, 132), (2, 703)]))))) (.branch 20 (.branch 15 (.contra 163) (.branch 30 (.contra 193) (.branch 80 (.contra 618) (.dual 2 [(1, 0), (2, 2), (1, 6), (2, 16), (1, 64), (2, 107)])))) (.branch 10 (.branch 12 (.contra 132) (.branch 16 (.contra 499) (.dual 2 [(1, 0), (1, 7), (2, 8), (1, 65), (2, 191), (2, 282)]))) (.dual 6 [(5, 0), (4, 8), (4, 16), (2, 38), (1, 67), (1, 78), (2, 92), (2, 114), (2, 146), (4, 191), (4, 282)])))))))) (.branch 15 (.branch 12 (.contra 146) (.branch 20 (.contra 163) (.branch 24 (.branch 40 (.contra 22) (.branch 18 (.contra 27) (.branch 36 (.contra 33) (.branch 9 (.contra 126) (.pack [418, 166, 251, 7, 176, 631]))))) (.branch 36 (.branch 40 (.contra 39) (.branch 9 (.contra 452) (.branch 45 (.contra 554) (.branch 10 (.pack [7, 507, 14, 65, 19, 491]) (.dual 2 [(1, 4), (1, 19), (1, 62), (2, 114), (2, 251), (1, 325), (1, 574)]))))) (.branch 144 (.branch 240 (.contra 62) (.branch 80 (.branch 30 (.contra 217) (.branch 45 (.contra 229) (.pack [491, 8, 325, 23, 251]))) (.dual 2 [(1, 4), (1, 7), (2, 8), (1, 14), (2, 23), (2, 43), (2, 251)]))) (.branch 30 (.branch 10 (.contra 14) (.dual 4 [(3, 4), (1, 6), (2, 8), (2, 19), (2, 28), (2, 43), (1, 93), (2, 117), (4, 251), (2, 574), (2, 631)])) (.dual 3 [(3, 7), (1, 8), (2, 19), (2, 43), (1, 92), (2, 114), (3, 251), (1, 348), (1, 601)]))))))) (.branch 30 (.branch 20 (.contra 193) (.branch 24 (.branch 18 (.contra 27) (.branch 36 (.contra 33) (.branch 40 (.contra 204) (.dual 2 [(2, 0), (1, 8), (1, 10), (1, 132), (2, 176), (2, 282), (1, 484), (1, 516), (2, 631)])))) (.branch 144 (.branch 240 (.contra 62) (.branch 80 (.contra 217) (.dual 2 [(2, 0), (2, 8), (1, 23), (1, 28), (2, 39), (2, 132), (1, 179), (2, 282)]))) (.dual 4 [(4, 0), (4, 8), (4, 28), (4, 39), (3, 132), (1, 139), (4, 282), (1, 526), (2, 574), (2, 631)])))) (.branch 40 (.branch 36 (.contra 39) (.branch 45 (.contra 43) (.branch 24 (.contra 204) (.branch 12 (.pack [122, 409, 132, 152, 1, 150, 250]) (.dual 6 [(5, 0), (4, 2), (4, 8), (2, 9), (2, 23), (4, 62), (4, 140), (1, 257), (1, 296), (2, 354), (2, 601)]))))) (.branch 144 (.branch 240 (.contra 62) (.branch 24 (.pack [176, 27, 33, 132, 5, 209, 242, 2]) (.branch 80 (.branch 45 (.contra 229) (.dual 2 [(2, 0), (1, 2), (2, 8), (2, 23), (2, 132), (1, 610), (1, 642)])) (.dual 2 [(2, 0), (1, 2), (2, 8), (2, 23), (1, 31), (1, 76), (2, 132)])))) (.branch 24 (.branch 18 (.contra 27) (.branch 36 (.contra 33) (.dual 4 [(1, 0), (4, 2), (2, 5), (2, 10), (1, 99), (2, 132), (3, 242), (2, 496), (2, 565), (2, 624)]))) (.branch 12 (.branch 10 (.contra 132) (.branch 36 (.pack [112, 17, 12, 526, 3, 31]) (.branch 9 (.branch 8 (.contra 8) (.dual 4 [(3, 0), (1, 73), (4, 81), (1, 250), (2, 472), (2, 526), (2, 698)])) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 334), (2, 526)])))) (.branch 36 (.branch 45 (.branch 20 (.contra 31) (.dual 1 [(1, 0), (1, 8), (1, 76), (1, 182), (1, 507)])) (.dual 4 [(3, 0), (3, 2), (3, 8), (1, 24), (1, 101), (1, 172), (1, 239), (1, 348), (1, 507), (2, 508)])) (.dual 4 [(3, 0), (4, 2), (1, 6), (2, 8), (1, 64), (2, 107), (2, 172), (2, 496)]))))))))))))
private theorem cert_M720_d360RLL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240] [360, 72] (some 10) cert_M720_d360RLL_c = true := by decide
private def cert_M720_d360RLRLL_c : IndexedCert := (.contra 48)
private theorem cert_M720_d360RLRLL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 48, 60, 80, 90, 144, 240] [45, 120, 72] (some 9) cert_M720_d360RLRLL_c = true := by decide
private def cert_M720_d360RLRLRL_c : IndexedCert := (.branch 24 (.contra 32) (.branch 40 (.contra 36) (.branch 18 (.contra 188) (.branch 90 (.contra 218) (.branch 16 (.branch 48 (.contra 180) (.branch 144 (.contra 576) (.branch 60 (.branch 20 (.contra 30) (.branch 80 (.contra 181) (.branch 240 (.contra 572) (.pack [380, 13, 75, 558, 238])))) (.branch 20 (.pack [197, 18, 24, 173, 380, 14, 69]) (.dual 2 [(1, 4), (2, 14), (2, 57), (2, 111), (1, 286), (1, 380), (1, 651), (1, 652)]))))) (.branch 20 (.branch 12 (.contra 18) (.branch 60 (.contra 30) (.branch 36 (.contra 197) (.pack [69, 8, 50, 14, 4, 57])))) (.branch 8 (.pack [95, 8, 111, 238, 50, 342, 109, 57]) (.dual 2 [(1, 0), (2, 14), (2, 38), (2, 75), (1, 380), (2, 543), (2, 632), (1, 651)]))))))))
private theorem cert_M720_d360RLRLRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 60, 80, 90, 144, 240] [30, 120, 72] (some 9) cert_M720_d360RLRLRL_c = true := by decide
private def cert_M720_d360RLRLRR_c : IndexedCert := (.branch 60 (.branch 40 (.contra 45) (.branch 15 (.branch 12 (.contra 15) (.branch 20 (.contra 21) (.branch 24 (.contra 168) (.branch 36 (.contra 558) (.branch 10 (.branch 6 (.contra 7) (.branch 8 (.contra 109) (.branch 90 (.contra 492) (.dual 2 [(2, 23), (1, 49), (1, 53), (2, 65), (1, 289), (1, 345), (1, 653)])))) (.branch 4 (.branch 3 (.contra 66) (.branch 6 (.contra 77) (.dual 2 [(1, 8), (1, 19), (2, 20), (2, 50), (1, 53), (1, 88), (1, 345)]))) (.dual 2 [(2, 0), (1, 8), (2, 19), (2, 20), (2, 51), (1, 87), (1, 345)]))))))) (.branch 80 (.branch 48 (.contra 51) (.branch 240 (.contra 53) (.branch 24 (.pack [629, 29, 33, 177, 211, 27, 391, 74, 8]) (.branch 12 (.branch 10 (.contra 13) (.branch 16 (.contra 151) (.branch 90 (.pack [125, 42, 416, 542, 155, 1, 326]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 17), (2, 336), (2, 449)])))) (.branch 36 (.pack [223, 197, 42, 584, 286, 8, 144, 0]) (.branch 8 (.branch 9 (.contra 8) (.branch 10 (.contra 109) (.dual 2 [(1, 23), (1, 24), (2, 70), (2, 376), (1, 431)]))) (.dual 7 [(3, 0), (2, 2), (4, 23), (2, 64), (1, 260), (1, 268), (4, 326), (3, 503), (3, 621), (2, 622), (4, 653)]))))))) (.branch 90 (.branch 36 (.contra 42) (.branch 24 (.contra 211) (.branch 20 (.contra 622) (.branch 10 (.pack [109, 11, 13, 326, 49, 502, 245]) (.dual 2 [(1, 8), (2, 60), (1, 125), (2, 260), (2, 326), (1, 416), (2, 595)]))))) (.branch 36 (.branch 24 (.contra 33) (.branch 20 (.contra 197) (.dual 2 [(2, 0), (1, 8), (1, 12), (1, 17), (1, 109), (1, 144), (2, 183), (2, 221), (2, 286)]))) (.branch 24 (.pack [29, 27, 5, 74, 13, 50, 175, 242]) (.branch 16 (.branch 240 (.pack [173, 149, 49, 8, 101, 254, 23]) (.dual 2 [(2, 0), (2, 2), (2, 8), (1, 13), (1, 16), (2, 23), (1, 141)])) (.dual 4 [(3, 0), (4, 2), (1, 6), (2, 8), (2, 13), (2, 49), (2, 50), (1, 64), (2, 109), (2, 533)])))))))) (.branch 80 (.branch 48 (.contra 51) (.branch 240 (.contra 57) (.branch 24 (.branch 18 (.contra 27) (.branch 20 (.contra 29) (.pack [629, 33, 177, 10, 99, 46, 74, 65]))) (.branch 5 (.branch 9 (.branch 8 (.contra 8) (.branch 3 (.contra 268) (.pack [345, 348, 325, 2, 11, 12, 350]))) (.branch 20 (.branch 4 (.contra 2) (.branch 16 (.contra 24) (.branch 36 (.contra 197) (.branch 8 (.pack [70, 87, 89, 337, 248, 541]) (.dual 2 [(1, 0), (1, 20), (1, 46), (1, 73), (1, 250), (1, 491), (1, 512)]))))) (.branch 6 (.pack [325, 326, 84, 0, 3, 96, 7]) (.branch 8 (.pack [70, 88, 87, 112, 46, 332]) (.dual 2 [(1, 23), (2, 46), (2, 65), (1, 151), (2, 286), (1, 535)]))))) (.branch 16 (.pack [24, 151, 584, 8, 295, 23, 504, 647]) (.branch 36 (.branch 20 (.contra 197) (.branch 144 (.contra 223) (.dual 2 [(1, 8), (1, 12), (1, 17), (2, 46), (2, 65), (1, 79), (1, 96)]))) (.branch 90 (.branch 40 (.contra 46) (.dual 2 [(2, 0), (1, 8), (1, 11), (2, 20), (1, 110), (2, 541)])) (.branch 12 (.dual 1 [(1, 0), (1, 8), (1, 82), (1, 157), (1, 535)]) (.dual 2 [(1, 0), (2, 8), (1, 262), (1, 301), (2, 491)]))))))))) (.branch 24 (.branch 18 (.contra 27) (.branch 20 (.contra 29) (.branch 36 (.contra 33) (.branch 15 (.pack [169, 22, 50, 99, 10, 74, 19, 65]) (.branch 6 (.pack [99, 5, 326, 0, 3, 50, 104]) (.dual 2 [(2, 10), (1, 11), (1, 44), (1, 46), (1, 50), (2, 74), (1, 176), (1, 242), (1, 244)])))))) (.branch 5 (.branch 20 (.branch 4 (.contra 2) (.branch 36 (.contra 197) (.branch 8 (.pack [70, 8, 89, 87, 337, 248, 50, 173]) (.branch 12 (.pack [73, 157, 94, 542, 250, 50, 173]) (.branch 40 (.pack [84, 46, 354, 50, 173, 270]) (.dual 2 [(2, 50), (1, 64), (1, 65), (2, 173), (2, 326), (1, 345)])))))) (.branch 8 (.branch 9 (.contra 8) (.branch 3 (.contra 70) (.branch 15 (.contra 87) (.dual 2 [(1, 3), (2, 9), (2, 50), (1, 112), (1, 248), (1, 286), (2, 328), (2, 333)])))) (.branch 6 (.branch 40 (.contra 84) (.branch 90 (.contra 326) (.dual 1 [(1, 0), (1, 6), (1, 7), (1, 150), (1, 286), (1, 323)]))) (.branch 9 (.branch 3 (.contra 268) (.branch 15 (.contra 345) (.dual 2 [(2, 11), (1, 16), (1, 50), (1, 150), (2, 286), (2, 350)]))) (.branch 48 (.branch 144 (.contra 50) (.dual 2 [(2, 16), (1, 20), (2, 44), (1, 65), (1, 245), (2, 286)])) (.dual 4 [(2, 1), (2, 17), (2, 19), (2, 23), (1, 46), (1, 60), (1, 226), (2, 270), (2, 286), (2, 492)])))))) (.branch 36 (.branch 20 (.contra 197) (.branch 48 (.branch 144 (.contra 41) (.branch 16 (.contra 183) (.branch 15 (.pack [556, 170, 96, 12, 20, 65]) (.dual 2 [(2, 0), (1, 8), (1, 11), (2, 17), (1, 44), (1, 46), (1, 108)])))) (.branch 18 (.branch 12 (.contra 17) (.branch 6 (.pack [79, 96, 6, 0, 23, 46, 7]) (.dual 2 [(1, 8), (1, 9), (1, 19), (1, 23), (1, 46), (1, 60), (1, 64), (1, 68), (1, 319)]))) (.branch 8 (.pack [96, 112, 8, 239, 46, 19]) (.dual 4 [(1, 0), (3, 3), (1, 12), (1, 19), (3, 46), (1, 60), (2, 65), (1, 121), (1, 170), (1, 244), (2, 466)]))))) (.branch 90 (.branch 40 (.contra 46) (.branch 10 (.pack [110, 11, 492, 542, 102, 50, 244]) (.dual 2 [(2, 0), (2, 8), (1, 16), (2, 20), (1, 50), (1, 60), (1, 173), (1, 542)]))) (.branch 144 (.branch 48 (.contra 50) (.branch 240 (.branch 40 (.contra 226) (.dual 2 [(1, 0), (1, 1), (1, 3), (1, 8), (1, 121), (2, 162), (2, 173), (1, 404)])) (.dual 2 [(1, 1), (2, 7), (2, 8), (2, 23), (1, 157), (1, 262)]))) (.branch 16 (.branch 48 (.branch 12 (.contra 16) (.dual 2 [(1, 0), (2, 8), (1, 67), (1, 78), (2, 136), (2, 173)])) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 8), (2, 136), (2, 173)])) (.branch 40 (.pack [44, 8, 157, 136, 0]) (.dual 2 [(1, 1), (2, 6), (1, 65), (1, 108), (1, 115), (1, 539)]))))))))))
private theorem cert_M720_d360RLRLRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 60, 80, 90, 144, 240] [120, 72] (some 10) cert_M720_d360RLRLRR_c = true := by decide
private def cert_M720_d360RLRLR_c : IndexedCert := .branch 30 cert_M720_d360RLRLRL_c cert_M720_d360RLRLRR_c
private theorem cert_M720_d360RLRLR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 48, 60, 80, 90, 144, 240] [120, 72] (some 10) cert_M720_d360RLRLR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 48, 60, 80, 90, 144, 240] [120, 72] 10 30 cert_M720_d360RLRLRL_c cert_M720_d360RLRLRR_c
    (by decide) cert_M720_d360RLRLRL_ok cert_M720_d360RLRLRR_ok
private def cert_M720_d360RLRL_c : IndexedCert := .branch 45 cert_M720_d360RLRLL_c cert_M720_d360RLRLR_c
private theorem cert_M720_d360RLRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 144, 240] [120, 72] (some 10) cert_M720_d360RLRL_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 144, 240] [120, 72] 10 45 cert_M720_d360RLRLL_c cert_M720_d360RLRLR_c
    (by decide) cert_M720_d360RLRLL_ok cert_M720_d360RLRLR_ok
private def cert_M720_d360RLRRLL_c : IndexedCert := (.branch 12 (.contra 15) (.branch 20 (.contra 21) (.branch 24 (.branch 40 (.contra 22) (.branch 18 (.contra 27) (.branch 36 (.contra 33) (.branch 8 (.contra 116) (.branch 90 (.contra 169) (.branch 16 (.pack [176, 19, 25, 66, 7, 181, 92]) (.dual 2 [(1, 0), (2, 14), (2, 50), (2, 53), (1, 66), (1, 77), (2, 92)]))))))) (.branch 16 (.branch 240 (.contra 19) (.branch 48 (.branch 144 (.contra 50) (.branch 10 (.contra 141) (.branch 36 (.contra 183) (.branch 40 (.contra 184) (.branch 6 (.contra 396) (.branch 90 (.contra 595) (.dual 1 [(1, 8), (1, 28), (1, 289), (1, 679)]))))))) (.branch 36 (.pack [128, 42, 427, 170, 171, 66, 502, 181, 398]) (.branch 40 (.branch 90 (.contra 46) (.branch 18 (.contra 190) (.branch 144 (.contra 589) (.dual 2 [(1, 9), (1, 14), (2, 77), (2, 92), (1, 117), (2, 647)])))) (.branch 10 (.branch 6 (.contra 7) (.branch 30 (.contra 14) (.branch 144 (.contra 502) (.dual 1 [(1, 65), (1, 88), (1, 137), (1, 311)])))) (.branch 30 (.branch 80 (.contra 181) (.dual 1 [(1, 4), (1, 8), (1, 23), (1, 37), (1, 66)])) (.dual 4 [(1, 0), (3, 8), (4, 23), (3, 66), (1, 77), (2, 85), (1, 88), (1, 348), (2, 594)]))))))) (.branch 36 (.branch 90 (.contra 42) (.branch 9 (.contra 128) (.branch 40 (.contra 170) (.branch 45 (.contra 171) (.pack [427, 66, 7, 41, 53, 684]))))) (.branch 10 (.branch 6 (.contra 7) (.branch 30 (.contra 14) (.branch 90 (.pack [110, 11, 46, 137, 20, 65, 49, 491]) (.dual 3 [(1, 8), (1, 9), (3, 49), (2, 65), (1, 66), (2, 92), (2, 190), (3, 491), (1, 697)])))) (.branch 18 (.branch 90 (.contra 20) (.branch 40 (.contra 190) (.dual 2 [(1, 0), (2, 8), (2, 28), (2, 50), (2, 53), (1, 66), (1, 77)]))) (.branch 48 (.branch 240 (.contra 49) (.branch 144 (.contra 50) (.dual 4 [(2, 0), (2, 8), (1, 37), (2, 38), (2, 46), (2, 66), (1, 75), (1, 77), (1, 85), (2, 92), (2, 429)]))) (.branch 6 (.pack [77, 0, 53, 376, 382, 4]) (.dual 2 [(2, 8), (1, 37), (1, 46), (1, 53), (2, 66), (1, 92), (1, 217), (1, 226)]))))))))))
private theorem cert_M720_d360RLRRLL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24, 30, 36, 40, 45, 48, 80, 90, 144, 240] [15, 60, 72] (some 9) cert_M720_d360RLRRLL_c = true := by decide
private def cert_M720_d360RLRRLR_c : IndexedCert := (.branch 90 (.branch 36 (.contra 42) (.branch 40 (.contra 46) (.branch 24 (.contra 211) (.branch 48 (.branch 240 (.contra 49) (.branch 144 (.contra 50) (.branch 16 (.contra 595) (.branch 20 (.pack [200, 30, 199, 110, 125, 2, 0]) (.dual 2 [(2, 0), (1, 8), (1, 11), (2, 37), (1, 110), (2, 155), (2, 289)]))))) (.branch 12 (.pack [416, 125, 13, 155, 1, 150, 18, 53, 85]) (.branch 45 (.branch 30 (.contra 37) (.branch 20 (.contra 199) (.dual 2 [(1, 8), (1, 11), (2, 60), (2, 85), (1, 110), (2, 260), (2, 594)]))) (.branch 10 (.branch 9 (.contra 11) (.branch 8 (.contra 110) (.dual 2 [(1, 0), (1, 2), (1, 30), (2, 53), (1, 75), (1, 102), (1, 245), (2, 502)]))) (.dual 2 [(2, 0), (1, 2), (2, 8), (2, 23), (1, 30), (2, 53), (1, 75)])))))))) (.branch 48 (.branch 240 (.contra 49) (.branch 144 (.contra 50) (.branch 36 (.branch 24 (.contra 33) (.branch 16 (.contra 183) (.branch 20 (.branch 30 (.contra 30) (.branch 45 (.contra 31) (.branch 80 (.contra 200) (.dual 1 [(1, 2), (1, 12), (1, 103), (1, 190), (1, 239)])))) (.branch 12 (.pack [13, 546, 112, 12, 17, 38, 1]) (.dual 8 [(6, 0), (7, 8), (7, 38), (7, 76), (3, 144), (5, 190), (1, 239), (1, 272), (1, 306), (2, 393), (1, 524)]))))) (.branch 24 (.branch 16 (.contra 25) (.branch 18 (.contra 27) (.branch 40 (.contra 34) (.branch 30 (.pack [38, 30, 13, 5, 484, 75]) (.dual 2 [(1, 0), (2, 2), (1, 5), (2, 13), (1, 63), (2, 703)]))))) (.branch 20 (.branch 30 (.contra 30) (.branch 80 (.contra 200) (.dual 2 [(2, 0), (2, 2), (2, 8), (1, 13), (1, 16), (1, 141), (2, 190)]))) (.branch 16 (.branch 12 (.contra 16) (.branch 10 (.contra 141) (.branch 40 (.contra 184) (.dual 2 [(1, 0), (1, 8), (1, 28), (1, 38), (1, 67), (1, 78), (1, 348), (1, 687)])))) (.dual 2 [(2, 0), (2, 8), (2, 13), (1, 38), (1, 75), (2, 190), (1, 289)]))))))) (.branch 30 (.branch 20 (.contra 30) (.branch 24 (.branch 18 (.contra 27) (.branch 36 (.contra 33) (.branch 40 (.contra 34) (.dual 2 [(1, 0), (1, 5), (2, 13), (1, 63), (2, 75), (2, 181), (2, 484), (2, 627)])))) (.branch 36 (.branch 12 (.pack [12, 112, 13, 546, 17, 160, 1, 4, 217, 149]) (.branch 16 (.branch 80 (.contra 181) (.branch 240 (.contra 582) (.dual 2 [(1, 0), (2, 75), (1, 96), (2, 190), (1, 239), (2, 466), (2, 524)]))) (.dual 2 [(2, 0), (2, 8), (1, 53), (2, 75), (2, 190), (1, 217), (1, 221), (2, 524)]))) (.branch 16 (.branch 80 (.contra 181) (.dual 2 [(2, 0), (2, 8), (2, 13), (1, 23), (1, 28), (2, 75), (2, 178), (1, 179)])) (.dual 2 [(2, 0), (2, 8), (2, 13), (2, 28), (1, 53), (2, 75), (1, 217), (1, 226)]))))) (.branch 40 (.branch 24 (.contra 34) (.branch 18 (.contra 190) (.branch 12 (.branch 10 (.contra 13) (.branch 8 (.contra 113) (.branch 36 (.contra 546) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 53), (2, 150), (2, 482)])))) (.branch 16 (.branch 144 (.contra 589) (.branch 9 (.pack [8, 382, 306, 24, 465, 71]) (.dual 2 [(2, 0), (1, 2), (2, 9), (1, 31), (2, 53), (1, 76)]))) (.dual 16 [(15, 0), (5, 8), (11, 9), (4, 31), (8, 53), (1, 71), (11, 76), (1, 221), (7, 226), (5, 306), (4, 354), (1, 382), (8, 621)]))))) (.branch 144 (.branch 16 (.branch 18 (.contra 23) (.branch 12 (.contra 150) (.branch 24 (.contra 176) (.branch 10 (.contra 502) (.dual 6 [(5, 0), (4, 2), (4, 8), (2, 24), (2, 88), (6, 221), (1, 255), (1, 294), (2, 472)]))))) (.branch 240 (.branch 80 (.contra 53) (.branch 36 (.contra 221) (.branch 24 (.contra 627) (.dual 8 [(4, 0), (2, 1), (4, 2), (3, 8), (2, 64), (3, 121), (4, 322), (5, 404), (6, 533), (4, 614)])))) (.branch 12 (.branch 10 (.contra 13) (.branch 36 (.pack [33, 12, 112, 17, 3, 541, 275]) (.dual 2 [(2, 3), (2, 8), (1, 27), (2, 73), (1, 209), (1, 605)]))) (.branch 24 (.branch 18 (.contra 27) (.branch 36 (.contra 33) (.pack [5, 209, 2, 242]))) (.dual 2 [(2, 0), (1, 2), (2, 8), (1, 76), (1, 144), (1, 605), (1, 621)]))))) (.branch 36 (.branch 24 (.contra 33) (.dual 4 [(4, 0), (1, 2), (4, 8), (2, 13), (2, 17), (2, 24), (1, 31), (2, 53), (3, 76), (2, 144), (2, 582)])) (.branch 9 (.branch 8 (.contra 8) (.dual 8 [(7, 0), (6, 2), (1, 6), (6, 13), (6, 27), (4, 53), (1, 64), (2, 149), (2, 175), (2, 307), (2, 355), (4, 472)])) (.branch 12 (.branch 10 (.contra 13) (.dual 4 [(1, 0), (2, 1), (2, 3), (2, 10), (2, 24), (2, 27), (2, 53), (1, 73), (2, 149), (1, 250), (2, 690)])) (.branch 240 (.branch 80 (.contra 53) (.dual 2 [(1, 0), (2, 2), (2, 27), (1, 101), (1, 244)])) (.dual 2 [(2, 0), (1, 2), (1, 24), (2, 27), (1, 88)]))))))))))
private theorem cert_M720_d360RLRRLR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24, 30, 36, 40, 45, 48, 80, 90, 144, 240] [60, 72] (some 10) cert_M720_d360RLRRLR_c = true := by decide
private def cert_M720_d360RLRRL_c : IndexedCert := .branch 15 cert_M720_d360RLRRLL_c cert_M720_d360RLRRLR_c
private theorem cert_M720_d360RLRRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 80, 90, 144, 240] [60, 72] (some 10) cert_M720_d360RLRRL_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 80, 90, 144, 240] [60, 72] 10 15 cert_M720_d360RLRRLL_c cert_M720_d360RLRRLR_c
    (by decide) cert_M720_d360RLRRLL_ok cert_M720_d360RLRRLR_ok
private def cert_M720_d360RLRRRL_c : IndexedCert := (.branch 48 (.branch 30 (.contra 38) (.branch 144 (.contra 50) (.branch 16 (.branch 12 (.contra 16) (.branch 20 (.contra 24) (.branch 24 (.contra 25) (.branch 36 (.contra 183) (.dual 2 [(1, 0), (1, 8), (2, 19), (1, 46), (1, 67), (1, 78), (1, 88), (1, 140), (2, 191), (1, 348), (1, 504)]))))) (.branch 24 (.branch 18 (.contra 27) (.branch 36 (.contra 33) (.branch 240 (.branch 40 (.contra 44) (.branch 15 (.contra 167) (.branch 90 (.contra 628) (.dual 4 [(1, 0), (3, 2), (1, 3), (3, 63), (1, 86), (3, 133), (1, 390), (1, 442), (4, 703)])))) (.branch 8 (.pack [10, 5, 8, 442, 341, 63, 22, 110]) (.dual 2 [(1, 0), (1, 1), (1, 2), (1, 86), (1, 159), (2, 169), (2, 522), (2, 703)]))))) (.branch 20 (.branch 12 (.contra 159) (.branch 240 (.branch 40 (.contra 44) (.branch 15 (.contra 164) (.pack [619, 108, 264, 481, 191, 86]))) (.dual 4 [(1, 2), (2, 8), (4, 46), (3, 86), (1, 96), (4, 138), (4, 191), (1, 239), (3, 264), (2, 481)]))) (.branch 18 (.branch 45 (.contra 191) (.branch 10 (.branch 15 (.contra 138) (.branch 90 (.contra 515) (.dual 2 [(2, 9), (1, 64), (1, 68), (1, 79), (1, 86), (2, 133), (1, 352)]))) (.dual 2 [(1, 1), (2, 8), (1, 17), (2, 20), (2, 44), (1, 68), (2, 86)]))) (.branch 15 (.branch 10 (.contra 138) (.dual 2 [(1, 1), (2, 8), (2, 86), (1, 147), (2, 170), (1, 252), (2, 563)])) (.branch 8 (.branch 9 (.contra 8) (.dual 2 [(1, 1), (2, 46), (2, 86), (2, 108), (1, 112), (1, 239)])) (.dual 2 [(1, 0), (1, 1), (2, 11), (2, 44), (1, 76), (1, 86), (1, 547)]))))))))) (.branch 30 (.branch 144 (.contra 217) (.branch 90 (.branch 45 (.contra 37) (.branch 40 (.contra 46) (.branch 10 (.pack [504, 110, 14, 11, 518, 143, 4, 222, 18]) (.branch 20 (.branch 12 (.contra 18) (.branch 16 (.contra 24) (.pack [194, 69, 4, 20, 8, 33]))) (.branch 9 (.branch 8 (.contra 8) (.branch 15 (.contra 127) (.dual 2 [(1, 3), (2, 64), (1, 99), (2, 222), (1, 309), (2, 348)]))) (.dual 4 [(3, 1), (4, 4), (2, 20), (2, 27), (2, 33), (1, 112), (1, 239), (2, 424), (4, 575)])))))) (.branch 36 (.branch 24 (.contra 33) (.branch 20 (.pack [24, 443, 194, 18, 131, 31, 523, 80, 277]) (.branch 45 (.branch 18 (.contra 28) (.branch 12 (.contra 160) (.branch 16 (.contra 182) (.pack [8, 265, 523, 555, 4])))) (.branch 10 (.branch 15 (.contra 14) (.branch 40 (.contra 523) (.dual 2 [(1, 8), (1, 12), (1, 17), (2, 72), (1, 79), (1, 96), (2, 139)]))) (.branch 8 (.pack [8, 96, 112, 342, 239, 117]) (.dual 2 [(2, 4), (2, 12), (1, 19), (2, 68), (1, 170), (1, 178)])))))) (.branch 9 (.branch 8 (.contra 8) (.branch 5 (.pack [93, 4, 356, 348, 92, 72, 283, 18]) (.branch 6 (.pack [6, 99, 100, 0, 24, 3, 7]) (.dual 6 [(3, 1), (3, 14), (2, 18), (2, 22), (4, 27), (2, 64), (1, 147), (1, 178), (4, 194), (1, 243), (3, 306), (5, 472)])))) (.branch 20 (.branch 12 (.contra 18) (.pack [24, 194, 28, 2, 119, 14, 0])) (.branch 10 (.branch 15 (.contra 14) (.dual 4 [(4, 3), (2, 9), (4, 28), (1, 63), (3, 72), (1, 90), (4, 139), (2, 145)])) (.branch 24 (.branch 18 (.contra 27) (.branch 8 (.pack [5, 10, 90, 63, 205]) (.dual 2 [(2, 1), (2, 4), (1, 19), (1, 22), (1, 178)]))) (.dual 5 [(2, 0), (3, 1), (1, 3), (2, 4), (1, 19), (5, 28), (2, 88), (3, 117), (1, 147), (2, 178), (1, 283)])))))))) (.branch 24 (.branch 18 (.contra 27) (.branch 36 (.contra 33) (.branch 240 (.branch 40 (.contra 205) (.branch 90 (.contra 628) (.branch 15 (.pack [419, 164, 19, 147, 551, 252, 7, 92]) (.dual 4 [(4, 0), (3, 2), (3, 8), (1, 24), (1, 88), (4, 133), (1, 176), (3, 209), (1, 472)])))) (.branch 9 (.branch 8 (.contra 8) (.branch 6 (.contra 99) (.pack [242, 309, 11, 209, 348, 22]))) (.branch 8 (.pack [5, 10, 63, 176, 22, 110, 2]) (.dual 4 [(3, 0), (2, 2), (2, 24), (1, 46), (1, 65), (1, 104), (3, 169), (4, 209), (2, 317), (2, 361)])))))) (.branch 240 (.branch 15 (.branch 16 (.contra 19) (.branch 12 (.contra 147) (.branch 20 (.contra 164) (.branch 144 (.pack [60, 226, 162, 491, 252, 8, 325, 555]) (.dual 2 [(2, 8), (1, 20), (1, 46), (2, 65), (2, 291), (2, 555), (1, 601)]))))) (.branch 90 (.branch 40 (.contra 46) (.branch 144 (.contra 60) (.branch 36 (.contra 222) (.dual 9 [(7, 0), (4, 2), (7, 8), (2, 71), (2, 85), (1, 88), (1, 110), (8, 504), (9, 534), (5, 615)])))) (.branch 144 (.branch 40 (.contra 226) (.branch 16 (.pack [24, 23, 150, 404, 255, 466, 325]) (.branch 12 (.pack [133, 541, 1, 8, 17, 325]) (.dual 2 [(2, 0), (2, 2), (1, 8), (1, 121), (1, 404), (2, 605)])))) (.branch 12 (.branch 10 (.contra 133) (.branch 36 (.pack [112, 12, 17, 3, 24, 275]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 8), (2, 24), (2, 691)]))) (.branch 9 (.branch 8 (.contra 8) (.dual 2 [(2, 0), (1, 2), (1, 31), (1, 306), (1, 348), (1, 472), (1, 508), (1, 601)])) (.dual 4 [(4, 0), (3, 2), (2, 9), (1, 24), (1, 88), (2, 182), (2, 508), (2, 601)])))))) (.branch 9 (.branch 8 (.contra 8) (.branch 16 (.branch 20 (.contra 24) (.branch 5 (.contra 348) (.branch 45 (.contra 472) (.dual 2 [(2, 6), (2, 11), (2, 12), (1, 255), (1, 457), (1, 647)])))) (.branch 18 (.branch 6 (.contra 6) (.dual 10 [(4, 2), (8, 11), (4, 12), (2, 20), (1, 31), (10, 64), (6, 81), (1, 92), (5, 170), (5, 354), (2, 491), (8, 605)])) (.branch 5 (.dual 6 [(3, 0), (5, 2), (5, 11), (6, 12), (1, 46), (3, 71), (3, 92), (1, 306), (3, 325), (1, 354), (3, 457)]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 31), (2, 46), (2, 491)]))))) (.branch 20 (.branch 16 (.contra 24) (.branch 5 (.branch 4 (.contra 2) (.branch 12 (.pack [73, 541, 94, 250, 46, 112]) (.dual 2 [(1, 7), (1, 31), (1, 46), (1, 65), (1, 89), (1, 277), (1, 325), (1, 337), (1, 605)]))) (.branch 45 (.branch 36 (.contra 31) (.branch 90 (.pack [158, 46, 263, 110, 605]) (.dual 6 [(1, 0), (3, 1), (3, 3), (4, 9), (2, 65), (2, 560), (4, 605), (2, 694)]))) (.dual 4 [(2, 1), (3, 7), (4, 46), (1, 79), (2, 239), (1, 319), (2, 431), (2, 541)])))) (.branch 10 (.branch 40 (.branch 8 (.contra 9) (.branch 90 (.contra 46) (.branch 16 (.contra 140) (.dual 4 [(3, 0), (1, 1), (2, 76), (1, 82), (1, 170), (1, 393), (2, 491), (2, 512), (2, 691)])))) (.branch 90 (.branch 8 (.contra 110) (.branch 16 (.contra 504) (.dual 4 [(3, 0), (2, 17), (2, 76), (1, 137), (1, 271), (2, 316), (1, 325), (3, 491)]))) (.dual 10 [(8, 0), (1, 1), (2, 17), (1, 65), (2, 76), (2, 79), (5, 82), (8, 88), (2, 112), (2, 182), (4, 491), (6, 605)]))) (.branch 36 (.dual 4 [(1, 1), (2, 17), (2, 20), (2, 46), (2, 76), (2, 96), (1, 150), (2, 170), (2, 182), (2, 239), (1, 255), (2, 325)]) (.dual 2 [(1, 0), (1, 1), (1, 3), (1, 20), (1, 46), (2, 88), (1, 560), (1, 605)])))))))))
private theorem cert_M720_d360RLRRRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 90, 144, 240] [80, 72] (some 10) cert_M720_d360RLRRRL_c = true := by decide
private def cert_M720_d360RLRRRR_c : IndexedCert := (.branch 24 (.branch 18 (.contra 27) (.branch 36 (.contra 33) (.branch 9 (.branch 8 (.contra 8) (.branch 6 (.contra 99) (.branch 30 (.branch 5 (.contra 356) (.branch 45 (.contra 484) (.dual 2 [(1, 22), (2, 25), (1, 46), (2, 121), (1, 127), (2, 242), (2, 309)]))) (.dual 4 [(4, 11), (3, 25), (1, 92), (1, 129), (4, 242), (4, 309), (1, 354), (1, 357), (2, 482), (3, 551), (1, 699)])))) (.branch 90 (.branch 40 (.contra 46) (.branch 15 (.contra 169) (.dual 7 [(5, 0), (1, 1), (6, 2), (5, 10), (7, 25), (5, 37), (7, 60), (2, 110), (1, 158), (1, 271), (2, 392), (2, 518)]))) (.branch 16 (.branch 48 (.contra 25) (.branch 144 (.contra 176) (.branch 10 (.branch 30 (.pack [139, 14, 145, 5, 72, 18]) (.dual 2 [(1, 0), (2, 2), (2, 10), (2, 19), (1, 104), (1, 247)])) (.dual 4 [(3, 0), (3, 2), (1, 4), (3, 10), (1, 18), (2, 19), (2, 22), (1, 63), (2, 178)])))) (.branch 8 (.branch 6 (.contra 5) (.branch 12 (.contra 10) (.dual 2 [(1, 2), (1, 9), (1, 22), (1, 50), (2, 63), (1, 90), (1, 119), (1, 167), (1, 404)]))) (.branch 15 (.branch 40 (.contra 22) (.dual 4 [(3, 0), (1, 1), (2, 2), (1, 3), (4, 14), (2, 50), (2, 94), (2, 167), (2, 551)])) (.branch 30 (.dual 4 [(2, 1), (4, 4), (2, 18), (1, 44), (2, 50), (2, 69), (3, 145), (2, 214), (1, 517)]) (.dual 2 [(1, 0), (2, 2), (2, 50), (1, 104), (1, 247)]))))))))) (.branch 30 (.branch 45 (.branch 18 (.contra 28) (.branch 90 (.contra 37) (.branch 36 (.branch 20 (.contra 31) (.branch 12 (.contra 160) (.dual 2 [(2, 0), (2, 8), (1, 14), (2, 76), (1, 170), (2, 183), (2, 214), (1, 523)]))) (.branch 144 (.branch 48 (.contra 50) (.branch 16 (.contra 179) (.branch 240 (.contra 214) (.dual 6 [(2, 0), (2, 1), (2, 2), (4, 4), (2, 8), (1, 9), (3, 14), (4, 18), (3, 117), (2, 243), (2, 306)])))) (.branch 9 (.pack [8, 100, 243, 310, 14, 482, 346]) (.branch 10 (.branch 15 (.contra 14) (.dual 2 [(1, 0), (1, 1), (1, 2), (1, 4), (2, 9), (1, 18), (2, 139)])) (.dual 4 [(1, 1), (4, 4), (2, 16), (1, 18), (2, 19), (2, 44), (3, 69), (2, 117)]))))))) (.branch 36 (.branch 8 (.branch 9 (.contra 8) (.branch 6 (.contra 96) (.branch 12 (.contra 112) (.branch 5 (.contra 342) (.branch 20 (.contra 443) (.dual 2 [(1, 9), (1, 23), (1, 41), (1, 44), (1, 68), (1, 139), (2, 239), (2, 424)])))))) (.branch 18 (.branch 12 (.contra 17) (.branch 10 (.pack [523, 143, 14, 4, 68, 506, 131, 183]) (.branch 48 (.pack [41, 183, 46, 4, 556, 68, 131]) (.dual 2 [(2, 4), (1, 19), (1, 23), (2, 46), (2, 68), (2, 131), (1, 162)])))) (.branch 16 (.branch 48 (.contra 183) (.branch 240 (.pack [575, 178, 19, 139, 4, 150, 131]) (.dual 2 [(2, 4), (1, 12), (2, 14), (2, 46), (2, 69), (1, 150), (1, 466)]))) (.branch 20 (.pack [18, 131, 69, 46, 4, 41, 14]) (.dual 4 [(2, 0), (2, 4), (4, 12), (1, 14), (2, 41), (2, 46), (2, 60), (2, 72), (1, 170), (1, 523), (2, 556)]))))) (.branch 10 (.branch 15 (.contra 14) (.branch 90 (.pack [46, 110, 11, 143, 72, 50, 18, 139]) (.branch 240 (.branch 16 (.contra 139) (.dual 2 [(1, 0), (1, 4), (2, 18), (1, 72), (2, 108), (2, 306), (2, 506)])) (.dual 8 [(3, 0), (3, 4), (2, 8), (6, 9), (7, 18), (4, 23), (4, 50), (5, 72), (1, 78), (1, 80), (1, 81), (2, 306), (3, 313)])))) (.branch 20 (.branch 12 (.contra 18) (.branch 48 (.branch 144 (.contra 50) (.dual 3 [(1, 0), (2, 2), (3, 8), (3, 20), (3, 44), (1, 69), (1, 276), (2, 400)])) (.dual 2 [(2, 0), (2, 2), (2, 8), (1, 19), (1, 23), (2, 46), (1, 162)]))) (.branch 144 (.branch 48 (.contra 50) (.dual 2 [(2, 1), (2, 4), (1, 8), (2, 23), (1, 46), (1, 60), (1, 117), (1, 451)])) (.dual 4 [(3, 1), (4, 4), (4, 8), (1, 16), (4, 20), (2, 44), (1, 67), (2, 178)])))))) (.branch 36 (.branch 48 (.branch 144 (.contra 41) (.branch 16 (.contra 183) (.branch 12 (.branch 9 (.contra 12) (.branch 18 (.contra 17) (.branch 8 (.contra 112) (.dual 2 [(1, 0), (1, 3), (1, 31), (2, 46), (1, 73), (1, 76), (2, 556)])))) (.branch 40 (.pack [44, 170, 46, 393, 8, 31, 68]) (.branch 20 (.branch 45 (.contra 31) (.dual 6 [(5, 0), (6, 2), (1, 6), (2, 8), (2, 11), (4, 20), (1, 64), (4, 108), (2, 556)])) (.dual 2 [(1, 6), (1, 11), (2, 76), (1, 102), (2, 239), (2, 556)])))))) (.branch 12 (.branch 9 (.contra 12) (.branch 18 (.contra 17) (.branch 8 (.contra 112) (.branch 45 (.branch 20 (.contra 31) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 46), (2, 150), (2, 359)])) (.dual 2 [(1, 3), (1, 46), (1, 60), (2, 73), (1, 82), (1, 101), (1, 150), (1, 170)]))))) (.branch 90 (.branch 40 (.contra 46) (.branch 10 (.branch 9 (.contra 11) (.branch 8 (.contra 110) (.dual 2 [(1, 0), (2, 2), (1, 7), (1, 23), (1, 60), (1, 137), (1, 245), (1, 497)]))) (.dual 2 [(2, 0), (1, 2), (2, 8), (1, 19), (1, 20), (1, 23), (1, 31), (1, 60), (1, 76)]))) (.branch 6 (.branch 8 (.contra 96) (.dual 4 [(4, 0), (2, 2), (2, 6), (1, 7), (2, 19), (2, 31), (2, 79), (1, 170), (2, 322), (3, 393), (2, 466)])) (.branch 9 (.branch 8 (.contra 8) (.dual 4 [(2, 2), (1, 19), (2, 31), (4, 64), (1, 76), (2, 121), (3, 170), (1, 306), (1, 346), (2, 466)])) (.dual 2 [(1, 2), (2, 23), (1, 31), (1, 76), (2, 170), (2, 239)])))))) (.branch 144 (.branch 48 (.contra 50) (.branch 90 (.branch 40 (.contra 46) (.branch 240 (.contra 60) (.dual 2 [(1, 0), (1, 2), (1, 8), (1, 11), (2, 20), (1, 85), (1, 110), (1, 150), (1, 158), (1, 255)]))) (.branch 240 (.branch 40 (.contra 226) (.dual 2 [(1, 0), (1, 2), (1, 8), (1, 121), (1, 150), (2, 162), (1, 255), (1, 322), (1, 404), (1, 538)])) (.branch 9 (.branch 8 (.contra 8) (.dual 4 [(1, 0), (2, 2), (3, 6), (1, 64), (2, 65), (2, 92), (4, 150), (2, 306), (2, 482)])) (.dual 4 [(3, 0), (1, 1), (2, 2), (1, 3), (4, 9), (4, 23), (2, 94)]))))) (.branch 90 (.branch 40 (.contra 46) (.branch 10 (.branch 9 (.contra 11) (.branch 8 (.contra 110) (.dual 2 [(1, 2), (1, 3), (1, 16), (1, 19), (1, 85), (1, 137), (2, 245), (1, 619)]))) (.branch 20 (.pack [619, 20, 8, 158, 2, 0]) (.dual 2 [(1, 1), (2, 8), (1, 16), (2, 20), (1, 67), (2, 85)])))) (.branch 9 (.branch 8 (.contra 8) (.branch 5 (.branch 20 (.pack [354, 2, 6, 699, 92, 73]) (.dual 2 [(1, 0), (1, 6), (1, 16), (1, 44), (1, 81), (2, 92), (1, 244), (1, 306)])) (.dual 2 [(1, 0), (1, 6), (1, 16), (1, 19), (1, 65), (1, 81), (1, 306), (1, 482), (1, 702)]))) (.branch 12 (.branch 4 (.branch 3 (.contra 1) (.branch 6 (.contra 3) (.dual 4 [(2, 2), (2, 16), (1, 19), (2, 44), (3, 82), (1, 315), (2, 690), (2, 696)]))) (.branch 5 (.dual 2 [(1, 0), (1, 7), (1, 9), (2, 16), (1, 73), (1, 94), (1, 691), (1, 690)]) (.dual 8 [(3, 0), (2, 9), (4, 16), (4, 19), (2, 65), (4, 108), (4, 695), (2, 692), (1, 693), (1, 694)]))) (.branch 16 (.branch 15 (.branch 240 (.contra 19) (.dual 4 [(1, 0), (2, 2), (2, 9), (2, 65), (2, 78), (2, 688), (1, 693), (1, 694)])) (.dual 2 [(2, 0), (2, 2), (1, 9), (1, 44), (1, 108)])) (.dual 2 [(2, 0), (2, 2), (1, 9), (1, 44), (1, 108)])))))))))
private theorem cert_M720_d360RLRRRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 90, 144, 240] [72] (some 11) cert_M720_d360RLRRRR_c = true := by decide
private def cert_M720_d360RLRRR_c : IndexedCert := .branch 80 cert_M720_d360RLRRRL_c cert_M720_d360RLRRRR_c
private theorem cert_M720_d360RLRRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 80, 90, 144, 240] [72] (some 11) cert_M720_d360RLRRR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 80, 90, 144, 240] [72] 11 80 cert_M720_d360RLRRRL_c cert_M720_d360RLRRRR_c
    (by decide) cert_M720_d360RLRRRL_ok cert_M720_d360RLRRRR_ok
private def cert_M720_d360RLRR_c : IndexedCert := .branch 60 cert_M720_d360RLRRL_c cert_M720_d360RLRRR_c
private theorem cert_M720_d360RLRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 144, 240] [72] (some 11) cert_M720_d360RLRR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 144, 240] [72] 11 60 cert_M720_d360RLRRL_c cert_M720_d360RLRRR_c
    (by decide) cert_M720_d360RLRRL_ok cert_M720_d360RLRRR_ok
private def cert_M720_d360RLR_c : IndexedCert := .branch 120 cert_M720_d360RLRL_c cert_M720_d360RLRR_c
private theorem cert_M720_d360RLR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240] [72] (some 11) cert_M720_d360RLR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240] [72] 11 120 cert_M720_d360RLRL_c cert_M720_d360RLRR_c
    (by decide) cert_M720_d360RLRL_ok cert_M720_d360RLRR_ok
private def cert_M720_d360RL_c : IndexedCert := .branch 360 cert_M720_d360RLL_c cert_M720_d360RLR_c
private theorem cert_M720_d360RL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240, 360] [72] (some 11) cert_M720_d360RL_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240, 360] [72] 11 360 cert_M720_d360RLL_c cert_M720_d360RLR_c
    (by decide) cert_M720_d360RLL_ok cert_M720_d360RLR_ok
private def cert_M720_d360RRLL_c : IndexedCert := (.branch 18 (.contra 28) (.branch 90 (.contra 37) (.branch 120 (.branch 24 (.contra 32) (.branch 40 (.contra 36) (.branch 360 (.contra 213) (.branch 240 (.branch 80 (.contra 57) (.branch 144 (.contra 214) (.branch 48 (.contra 215) (.branch 60 (.pack [572, 30, 95, 524, 15, 75, 243]) (.dual 2 [(2, 4), (2, 14), (1, 31), (1, 173), (2, 238), (2, 310), (1, 579)]))))) (.branch 48 (.branch 80 (.contra 38) (.branch 16 (.contra 180) (.branch 20 (.pack [198, 31, 18, 30, 95, 69, 14]) (.dual 2 [(2, 14), (1, 41), (2, 75), (2, 95), (1, 160), (2, 243), (1, 544)])))) (.branch 20 (.branch 12 (.contra 18) (.branch 60 (.contra 30) (.pack [31, 14, 616, 2, 95, 243]))) (.branch 12 (.branch 8 (.contra 111) (.branch 36 (.contra 160) (.dual 4 [(3, 1), (4, 4), (2, 13), (2, 14), (2, 15), (2, 151), (2, 179), (1, 243), (1, 310), (2, 449)]))) (.dual 2 [(2, 14), (2, 75), (2, 100), (1, 179), (1, 182), (1, 223), (2, 238)])))))))) (.branch 80 (.branch 48 (.contra 38) (.branch 240 (.branch 60 (.contra 53) (.branch 20 (.contra 194) (.branch 144 (.contra 214) (.branch 15 (.pack [555, 147, 14, 19, 291, 421, 92, 22]) (.branch 16 (.pack [182, 570, 178, 139, 100, 283, 10]) (.dual 2 [(1, 0), (2, 9), (1, 100), (2, 160), (1, 243), (2, 283), (2, 624)])))))) (.branch 60 (.branch 20 (.contra 30) (.branch 16 (.contra 181) (.branch 15 (.branch 10 (.contra 14) (.branch 12 (.contra 15) (.branch 36 (.contra 171) (.dual 2 [(1, 4), (1, 22), (2, 66), (1, 92), (1, 100), (1, 209), (2, 421), (1, 560)])))) (.branch 24 (.pack [209, 34, 207, 75, 100, 13, 444]) (.dual 2 [(1, 0), (2, 75), (1, 100), (2, 113), (2, 229), (1, 243), (2, 524)]))))) (.branch 5 (.branch 6 (.contra 4) (.branch 36 (.pack [76, 31, 160, 182, 14, 209, 343, 71]) (.dual 4 [(1, 1), (2, 2), (4, 14), (2, 18), (4, 43), (3, 71), (4, 88), (4, 209), (1, 310)]))) (.branch 360 (.branch 40 (.contra 43) (.branch 144 (.contra 229) (.dual 2 [(1, 3), (1, 18), (1, 80), (2, 182), (2, 243), (2, 421), (2, 516)]))) (.branch 36 (.pack [182, 31, 160, 100, 265, 14, 209]) (.dual 2 [(2, 0), (1, 9), (1, 14), (2, 24), (1, 117), (2, 209), (2, 310)]))))))) (.branch 60 (.branch 20 (.contra 30) (.branch 15 (.branch 10 (.contra 14) (.branch 12 (.contra 15) (.branch 36 (.contra 171) (.dual 2 [(1, 0), (2, 22), (2, 49), (2, 75), (1, 100), (2, 179), (1, 243), (2, 421)])))) (.branch 240 (.branch 48 (.contra 49) (.branch 144 (.contra 214) (.branch 16 (.pack [570, 149, 178, 139, 175, 254, 100]) (.dual 2 [(1, 13), (2, 75), (2, 100), (1, 160), (2, 207), (2, 240), (1, 524)])))) (.branch 12 (.branch 10 (.contra 13) (.branch 36 (.contra 160) (.dual 2 [(1, 3), (1, 16), (2, 34), (1, 100), (1, 179), (2, 274), (1, 310), (2, 412), (1, 544)]))) (.branch 24 (.pack [207, 34, 75, 179, 5, 524, 243]) (.dual 4 [(1, 0), (1, 9), (2, 41), (1, 43), (4, 75), (2, 97), (1, 100), (1, 107), (2, 179), (3, 243), (2, 524), (2, 590)])))))) (.branch 5 (.branch 6 (.contra 4) (.branch 20 (.branch 4 (.contra 2) (.branch 12 (.contra 18) (.branch 36 (.contra 31) (.dual 2 [(2, 14), (2, 25), (1, 43), (2, 71), (1, 89), (2, 214), (1, 334)])))) (.branch 15 (.branch 10 (.contra 14) (.branch 9 (.contra 92) (.branch 36 (.branch 4 (.contra 76) (.pack [160, 22, 41, 19, 421])) (.dual 2 [(2, 1), (1, 19), (2, 22), (1, 179), (1, 214), (2, 421)])))) (.branch 36 (.branch 4 (.contra 76) (.branch 12 (.contra 160) (.dual 1 [(1, 39), (1, 41), (1, 90), (1, 139), (1, 243)]))) (.dual 2 [(1, 16), (2, 43), (1, 72), (2, 90), (1, 139), (1, 214), (1, 243), (1, 287), (1, 310)]))))) (.branch 240 (.branch 144 (.contra 214) (.branch 10 (.branch 15 (.contra 14) (.branch 16 (.contra 139) (.dual 2 [(2, 18), (1, 43), (2, 108), (1, 145), (2, 243), (2, 304), (1, 516)]))) (.branch 360 (.branch 40 (.contra 43) (.branch 16 (.contra 570) (.dual 4 [(1, 3), (2, 10), (3, 69), (3, 100), (1, 160), (2, 166), (3, 219), (1, 243), (2, 421), (1, 612)]))) (.dual 2 [(2, 5), (2, 19), (1, 31), (2, 44), (1, 69), (1, 160), (1, 243), (1, 310)])))) (.branch 12 (.pack [18, 160, 179, 3, 43, 10, 14, 243]) (.branch 24 (.dual 4 [(2, 25), (3, 31), (1, 41), (4, 63), (4, 100), (4, 145), (4, 166), (2, 179), (1, 198)]) (.dual 2 [(1, 14), (1, 31), (1, 41), (1, 43), (1, 67), (1, 69), (2, 100), (1, 107), (1, 117), (1, 179)]))))))))))
private theorem cert_M720_d360RRLL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [30, 45] (some 10) cert_M720_d360RRLL_c = true := by decide
private def cert_M720_d360RRLRLL_c : IndexedCert := (.branch 12 (.contra 15) (.branch 20 (.contra 21) (.branch 36 (.contra 171) (.branch 24 (.branch 40 (.contra 22) (.branch 8 (.contra 116) (.branch 360 (.contra 166) (.branch 120 (.contra 168) (.dual 2 [(1, 19), (2, 20), (1, 25), (1, 53), (2, 65), (2, 77), (2, 92), (1, 209), (1, 562)]))))) (.branch 10 (.branch 6 (.contra 7) (.branch 90 (.contra 137) (.branch 48 (.pack [49, 562, 138, 141, 65, 307, 107, 45]) (.branch 120 (.pack [109, 45, 487, 65, 307, 488, 503]) (.dual 2 [(1, 9), (2, 23), (1, 43), (2, 53), (2, 65), (2, 92), (1, 107), (2, 307)]))))) (.branch 48 (.branch 240 (.contra 49) (.branch 144 (.contra 562) (.branch 40 (.pack [43, 184, 45, 66, 429, 20, 92]) (.dual 2 [(2, 20), (2, 51), (1, 66), (1, 77), (2, 92), (1, 372), (1, 590), (1, 679)])))) (.branch 40 (.branch 360 (.contra 43) (.pack [45, 66, 560, 19, 20, 97, 92])) (.branch 18 (.branch 90 (.contra 20) (.dual 4 [(3, 0), (4, 23), (4, 53), (1, 66), (1, 77), (2, 87), (2, 92), (2, 114), (2, 161), (2, 311)])) (.branch 5 (.pack [92, 288, 87, 19, 0, 229]) (.branch 80 (.branch 240 (.contra 53) (.dual 2 [(1, 0), (1, 66), (1, 77), (2, 229), (2, 594)])) (.dual 2 [(2, 19), (1, 59), (2, 66), (1, 372), (1, 375)])))))))))))
private theorem cert_M720_d360RRLRLL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24, 36, 40, 48, 80, 90, 120, 144, 240, 360] [15, 60, 45] (some 9) cert_M720_d360RRLRLL_c = true := by decide
private def cert_M720_d360RRLRLR_c : IndexedCert := (.branch 360 (.branch 40 (.contra 43) (.branch 24 (.contra 207) (.branch 48 (.branch 240 (.contra 49) (.branch 16 (.contra 590) (.branch 20 (.pack [31, 198, 200, 613, 199, 103, 412, 2, 64]) (.branch 18 (.branch 80 (.contra 191) (.branch 90 (.pack [233, 42, 155, 59, 105, 260, 102]) (.branch 12 (.pack [154, 412, 17, 13, 532, 6, 1]) (.dual 2 [(2, 6), (1, 41), (1, 144), (2, 330), (1, 514), (2, 636)])))) (.branch 120 (.branch 80 (.contra 51) (.branch 90 (.contra 59) (.pack [220, 107, 446, 637, 0]))) (.dual 4 [(3, 0), (1, 13), (1, 41), (3, 42), (1, 71), (1, 107), (2, 229), (1, 233), (1, 249), (2, 289), (2, 307), (3, 412)])))))) (.branch 90 (.branch 36 (.contra 42) (.branch 120 (.contra 59) (.branch 20 (.contra 199) (.dual 2 [(2, 0), (1, 11), (2, 60), (1, 105), (1, 107), (2, 155), (2, 288), (2, 594)])))) (.branch 120 (.branch 36 (.contra 220) (.branch 20 (.contra 613) (.branch 10 (.branch 12 (.contra 13) (.pack [107, 120, 229, 637, 384, 244])) (.dual 4 [(2, 0), (2, 23), (3, 53), (1, 62), (2, 64), (1, 229), (2, 372), (2, 412), (2, 446), (4, 637)])))) (.branch 240 (.branch 80 (.contra 53) (.branch 144 (.contra 62) (.dual 4 [(4, 0), (1, 13), (2, 31), (2, 76), (1, 107), (4, 172), (2, 307), (2, 355), (3, 412)]))) (.branch 36 (.branch 20 (.contra 31) (.dual 6 [(5, 0), (5, 12), (3, 23), (1, 64), (6, 76), (4, 107), (2, 144), (3, 182), (3, 229), (1, 372), (1, 412)])) (.dual 8 [(5, 0), (6, 2), (3, 6), (2, 13), (4, 23), (2, 24), (1, 64), (2, 71), (2, 107), (4, 229), (2, 307), (6, 412), (2, 496)])))))))) (.branch 80 (.branch 240 (.contra 53) (.branch 48 (.branch 120 (.contra 51) (.branch 18 (.contra 191) (.branch 20 (.contra 200) (.branch 16 (.pack [592, 182, 594, 16, 141, 25, 184, 78, 88]) (.branch 5 (.branch 6 (.contra 86) (.branch 4 (.contra 289) (.dual 2 [(1, 9), (1, 13), (2, 42), (2, 71), (1, 113), (2, 209)]))) (.branch 12 (.branch 10 (.contra 13) (.pack [547, 1, 125, 34, 414])) (.dual 2 [(1, 0), (1, 34), (2, 42), (1, 209), (1, 240), (2, 307), (1, 374)]))))))) (.branch 120 (.branch 40 (.contra 45) (.branch 90 (.branch 36 (.contra 42) (.branch 20 (.contra 199) (.branch 24 (.contra 210) (.branch 16 (.contra 594) (.dual 3 [(2, 0), (1, 11), (1, 64), (2, 109), (1, 125), (2, 155), (3, 288), (1, 374)]))))) (.branch 16 (.pack [503, 24, 182, 177, 151, 295, 23, 88]) (.branch 20 (.branch 24 (.contra 29) (.branch 36 (.contra 31) (.branch 144 (.contra 616) (.dual 4 [(1, 0), (2, 1), (2, 2), (3, 6), (2, 13), (1, 64), (2, 109), (2, 336)])))) (.branch 12 (.branch 10 (.contra 13) (.dual 2 [(2, 3), (2, 10), (1, 17), (2, 71), (1, 223), (1, 535)])) (.dual 2 [(1, 0), (1, 6), (1, 64), (2, 74), (2, 109), (2, 223)])))))) (.branch 90 (.branch 36 (.contra 42) (.branch 20 (.contra 199) (.branch 16 (.contra 594) (.dual 2 [(1, 0), (2, 11), (1, 97), (2, 155), (2, 209), (1, 240), (2, 288)])))) (.branch 36 (.branch 20 (.contra 31) (.branch 16 (.contra 182) (.dual 2 [(2, 0), (1, 9), (2, 12), (2, 76), (1, 144), (2, 209), (1, 439)]))) (.branch 24 (.branch 40 (.contra 34) (.branch 144 (.contra 209) (.dual 4 [(1, 0), (2, 2), (1, 5), (2, 6), (2, 13), (2, 24), (3, 63), (2, 307), (2, 361)]))) (.branch 8 (.branch 40 (.pack [9, 97, 113, 240, 24, 332]) (.dual 6 [(1, 0), (2, 1), (2, 2), (1, 6), (4, 13), (4, 24), (3, 64), (2, 88), (2, 307), (2, 332), (4, 374)])) (.dual 4 [(3, 0), (4, 2), (1, 6), (4, 13), (2, 23), (1, 64), (2, 469)])))))))) (.branch 90 (.branch 36 (.contra 42) (.branch 20 (.contra 199) (.branch 10 (.branch 9 (.contra 11) (.branch 12 (.contra 13) (.dual 2 [(1, 0), (2, 34), (2, 60), (1, 102), (2, 109), (2, 141), (1, 245), (2, 288)]))) (.branch 18 (.branch 12 (.contra 155) (.dual 2 [(2, 23), (2, 45), (2, 49), (2, 64), (1, 85), (1, 288), (1, 299), (2, 436)])) (.branch 24 (.pack [34, 210, 125, 60, 5, 288, 25]) (.dual 2 [(1, 0), (2, 60), (1, 97), (2, 125), (1, 240), (2, 288), (2, 593)])))))) (.branch 40 (.branch 24 (.contra 34) (.branch 120 (.contra 45) (.branch 48 (.branch 240 (.contra 44) (.branch 16 (.contra 184) (.branch 36 (.pack [41, 31, 9, 12, 76, 0]) (.dual 2 [(1, 0), (1, 2), (1, 6), (1, 9), (1, 13), (1, 64), (1, 113), (1, 198), (1, 287)])))) (.branch 12 (.branch 10 (.contra 13) (.branch 8 (.contra 113) (.dual 2 [(2, 3), (1, 17), (1, 31), (1, 71), (1, 73), (1, 149), (1, 469), (1, 533)]))) (.branch 36 (.branch 20 (.contra 31) (.dual 2 [(2, 0), (1, 9), (2, 76), (1, 144), (1, 221), (1, 439), (1, 465), (1, 469)])) (.dual 3 [(2, 0), (2, 2), (1, 6), (2, 9), (2, 23), (1, 240), (1, 307), (1, 346), (1, 614)])))))) (.branch 240 (.branch 48 (.contra 49) (.branch 12 (.branch 10 (.contra 13) (.branch 16 (.contra 149) (.branch 144 (.pack [221, 447, 538, 533, 3, 626]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 10), (2, 17), (2, 355)])))) (.branch 16 (.branch 24 (.contra 175) (.dual 2 [(2, 23), (1, 31), (1, 173), (2, 244), (2, 293), (1, 328), (1, 346), (1, 465)])) (.branch 36 (.branch 20 (.contra 31) (.branch 144 (.contra 221) (.dual 4 [(1, 0), (2, 5), (1, 6), (3, 64), (4, 76), (2, 109), (2, 520)]))) (.branch 20 (.pack [614, 2, 29, 103, 64]) (.dual 8 [(1, 0), (1, 5), (3, 63), (4, 64), (2, 74), (4, 109), (4, 307), (6, 322), (2, 626)])))))) (.branch 36 (.branch 20 (.contra 31) (.branch 18 (.branch 12 (.contra 17) (.branch 10 (.contra 144) (.dual 4 [(1, 0), (3, 6), (2, 23), (2, 41), (1, 64), (4, 76), (4, 118), (2, 681)]))) (.dual 4 [(3, 0), (1, 5), (4, 12), (2, 25), (2, 41), (1, 63), (4, 76), (2, 109), (2, 498)]))) (.branch 12 (.branch 10 (.contra 13) (.branch 4 (.pack [3, 1, 10, 16, 2, 81]) (.dual 2 [(2, 0), (2, 10), (1, 16), (1, 23), (1, 154), (2, 355)]))) (.branch 48 (.branch 16 (.branch 24 (.contra 25) (.branch 10 (.contra 141) (.dual 2 [(1, 0), (2, 23), (1, 67), (1, 78), (2, 355)]))) (.dual 12 [(5, 0), (3, 2), (6, 5), (1, 6), (6, 29), (7, 64), (6, 109), (1, 198), (7, 287), (2, 307), (2, 355), (4, 514)])) (.dual 4 [(2, 0), (2, 2), (1, 5), (4, 23), (2, 29), (1, 63), (1, 71), (2, 109), (1, 249), (2, 307)])))))))))
private theorem cert_M720_d360RRLRLR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 18, 20, 24, 36, 40, 48, 80, 90, 120, 144, 240, 360] [60, 45] (some 10) cert_M720_d360RRLRLR_c = true := by decide
private def cert_M720_d360RRLRL_c : IndexedCert := .branch 15 cert_M720_d360RRLRLL_c cert_M720_d360RRLRLR_c
private theorem cert_M720_d360RRLRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 80, 90, 120, 144, 240, 360] [60, 45] (some 10) cert_M720_d360RRLRL_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 80, 90, 120, 144, 240, 360] [60, 45] 10 15 cert_M720_d360RRLRLL_c cert_M720_d360RRLRLR_c
    (by decide) cert_M720_d360RRLRLL_ok cert_M720_d360RRLRLR_ok
private def cert_M720_d360RRLRRLL_c : IndexedCert := (.branch 120 (.contra 51) (.branch 18 (.contra 191) (.branch 240 (.branch 40 (.contra 44) (.branch 20 (.pack [159, 31, 198, 615, 164, 612, 24, 303, 108, 698]) (.branch 15 (.pack [147, 563, 138, 167, 555, 19, 291, 92, 62]) (.branch 16 (.pack [16, 500, 25, 182, 592, 67, 383, 88]) (.branch 144 (.pack [41, 209, 60, 62, 287, 133, 374]) (.dual 4 [(3, 1), (1, 71), (1, 76), (2, 86), (4, 108), (3, 222), (2, 383), (1, 448), (4, 624)])))))) (.branch 16 (.branch 12 (.contra 16) (.branch 20 (.contra 24) (.branch 24 (.contra 25) (.branch 36 (.contra 182) (.pack [592, 67, 383, 496, 88, 563]))))) (.branch 20 (.branch 36 (.contra 31) (.branch 12 (.contra 159) (.branch 144 (.contra 198) (.dual 6 [(4, 0), (5, 2), (3, 11), (6, 43), (1, 71), (3, 138), (1, 264), (2, 383), (6, 442), (3, 563)])))) (.branch 15 (.branch 10 (.contra 138) (.branch 90 (.contra 563) (.dual 2 [(2, 1), (2, 41), (1, 86), (1, 92), (2, 166), (1, 383), (2, 429)]))) (.branch 5 (.branch 6 (.contra 86) (.dual 2 [(1, 11), (2, 43), (1, 71), (1, 271), (2, 287), (2, 341), (2, 547)])) (.branch 360 (.branch 40 (.contra 43) (.branch 144 (.contra 229) (.dual 1 [(1, 1), (1, 107), (1, 202), (1, 383)]))) (.dual 3 [(1, 0), (1, 1), (2, 9), (1, 11), (1, 41), (1, 63), (2, 209), (2, 383), (2, 547)])))))))))
private theorem cert_M720_d360RRLRRLL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 90, 120, 144, 240, 360] [48, 80, 45] (some 9) cert_M720_d360RRLRRLL_c = true := by decide
private def cert_M720_d360RRLRRLR_c : IndexedCert := (.branch 120 (.branch 240 (.contra 57) (.branch 40 (.branch 360 (.contra 43) (.branch 18 (.contra 189) (.branch 24 (.pack [209, 177, 210, 29, 22, 104, 545, 74, 63]) (.branch 15 (.branch 10 (.contra 136) (.branch 144 (.contra 560) (.branch 90 (.contra 561) (.dual 2 [(1, 0), (1, 87), (1, 92), (2, 157), (1, 182), (1, 256), (1, 381), (1, 426)])))) (.branch 20 (.pack [616, 24, 31, 157, 9, 262, 381]) (.branch 16 (.pack [140, 586, 151, 182, 256, 470, 84]) (.dual 3 [(2, 1), (2, 9), (1, 11), (1, 71), (1, 84), (1, 85), (3, 223), (1, 381), (1, 415)]))))))) (.branch 24 (.branch 20 (.contra 29) (.branch 16 (.contra 177) (.branch 144 (.contra 209) (.branch 90 (.contra 210) (.dual 2 [(1, 0), (1, 6), (2, 10), (1, 64), (2, 74), (2, 166), (2, 520)]))))) (.branch 5 (.branch 8 (.branch 3 (.contra 70) (.branch 15 (.contra 87) (.branch 16 (.contra 88) (.dual 2 [(1, 2), (1, 11), (1, 31), (1, 76), (1, 107), (1, 248), (1, 321), (1, 333), (2, 414), (1, 663)])))) (.branch 36 (.branch 20 (.contra 31) (.branch 4 (.contra 76) (.branch 16 (.contra 182) (.branch 144 (.contra 223) (.dual 2 [(2, 17), (1, 59), (1, 65), (1, 71), (1, 85), (1, 92), (1, 321)]))))) (.branch 360 (.branch 90 (.contra 59) (.branch 144 (.contra 229) (.branch 6 (.contra 321) (.pack [24, 161, 120, 1])))) (.branch 12 (.branch 16 (.contra 151) (.dual 6 [(1, 1), (1, 2), (2, 11), (5, 73), (4, 82), (4, 85), (2, 92), (2, 249), (6, 535)])) (.dual 4 [(2, 0), (4, 2), (1, 6), (3, 20), (2, 71), (1, 85), (1, 92), (4, 498)]))))) (.branch 360 (.branch 90 (.contra 59) (.branch 144 (.contra 229) (.branch 16 (.pack [24, 151, 182, 496, 295, 161]) (.dual 2 [(2, 0), (1, 31), (1, 81), (1, 107), (1, 120), (1, 161), (1, 426), (1, 537)])))) (.branch 12 (.branch 16 (.contra 151) (.dual 10 [(8, 0), (2, 1), (1, 3), (1, 7), (8, 17), (2, 31), (7, 82), (2, 115), (4, 158), (6, 415), (8, 449), (2, 535), (2, 665)])) (.branch 20 (.pack [616, 24, 31, 115, 0, 11]) (.branch 36 (.pack [223, 182, 426, 0, 11]) (.dual 3 [(1, 6), (2, 11), (1, 20), (1, 23), (1, 65), (2, 256), (2, 374)]))))))))) (.branch 240 (.branch 15 (.branch 16 (.contra 19) (.branch 12 (.contra 147) (.branch 20 (.contra 164) (.branch 36 (.contra 555) (.dual 2 [(1, 0), (2, 20), (2, 43), (2, 92), (1, 252), (1, 291), (2, 419), (2, 488)]))))) (.branch 90 (.branch 144 (.contra 60) (.branch 36 (.contra 222) (.branch 20 (.contra 615) (.branch 10 (.pack [133, 497, 11, 271, 107, 102, 205]) (.branch 9 (.branch 12 (.contra 448) (.dual 2 [(1, 0), (1, 6), (1, 64), (2, 105), (2, 205), (2, 346)])) (.dual 2 [(1, 0), (1, 43), (1, 63), (1, 85), (1, 88), (2, 534), (1, 585), (1, 624)])))))) (.branch 360 (.branch 40 (.contra 43) (.branch 144 (.contra 62) (.branch 24 (.contra 624) (.branch 16 (.pack [496, 172, 24, 182, 88, 0]) (.dual 4 [(1, 0), (2, 2), (2, 3), (1, 6), (2, 17), (2, 31), (1, 64), (2, 71), (4, 107)]))))) (.branch 12 (.branch 10 (.contra 133) (.branch 8 (.branch 24 (.contra 10) (.branch 40 (.contra 410) (.branch 144 (.contra 414) (.pack [3, 24, 17, 71])))) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 17), (2, 205), (2, 346), (2, 538)]))) (.branch 16 (.branch 20 (.contra 24) (.branch 36 (.contra 182) (.dual 2 [(1, 0), (1, 6), (1, 23), (2, 88), (1, 129), (1, 140), (1, 205), (1, 244)]))) (.branch 24 (.branch 40 (.contra 205) (.branch 144 (.contra 209) (.dual 2 [(1, 2), (1, 6), (2, 63), (1, 76), (1, 387), (1, 508)]))) (.dual 6 [(2, 0), (3, 2), (2, 9), (3, 31), (4, 64), (3, 76), (2, 121), (2, 370), (2, 374), (2, 512)]))))))) (.branch 360 (.branch 40 (.contra 43) (.branch 144 (.contra 229) (.branch 90 (.branch 24 (.branch 15 (.contra 166) (.branch 18 (.contra 185) (.branch 36 (.contra 202) (.dual 2 [(1, 0), (1, 1), (1, 2), (1, 105), (1, 158), (1, 340), (1, 377), (2, 496)])))) (.branch 5 (.branch 6 (.contra 85) (.dual 2 [(1, 20), (1, 71), (2, 76), (2, 88), (1, 137), (2, 158), (1, 271), (1, 351)])) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 20), (2, 31), (2, 105), (2, 496)]))) (.branch 36 (.pack [182, 31, 107, 12, 76, 166, 0]) (.branch 24 (.branch 15 (.contra 166) (.dual 6 [(1, 0), (4, 2), (2, 3), (2, 5), (4, 10), (2, 24), (4, 64), (1, 71), (2, 142), (1, 249), (4, 496)])) (.dual 132 [(44, 0), (88, 1), (36, 2), (11, 3), (84, 6), (60, 24), (12, 88), (48, 92), (36, 94), (72, 107), (48, 114), (60, 496)])))))) (.branch 5 (.branch 20 (.branch 4 (.contra 2) (.branch 16 (.contra 24) (.branch 36 (.contra 31) (.branch 90 (.pack [85, 158, 71, 209, 20, 89]) (.dual 2 [(2, 6), (1, 9), (1, 65), (1, 73), (1, 89), (1, 94), (2, 209)]))))) (.branch 9 (.branch 3 (.contra 71) (.branch 15 (.contra 92) (.dual 6 [(3, 11), (2, 12), (4, 76), (2, 81), (3, 88), (3, 140), (3, 209), (6, 249), (1, 332), (3, 351), (3, 357), (2, 414)]))) (.branch 8 (.branch 16 (.contra 88) (.dual 2 [(1, 0), (1, 9), (2, 10), (1, 65), (2, 76), (1, 85), (2, 332), (1, 428)])) (.dual 8 [(5, 0), (3, 1), (1, 3), (2, 17), (6, 20), (4, 76), (2, 85), (8, 140), (8, 209), (2, 359)])))) (.branch 10 (.branch 15 (.branch 6 (.contra 7) (.branch 90 (.contra 137) (.dual 2 [(1, 9), (1, 24), (1, 31), (1, 65), (2, 82), (1, 182), (1, 209), (1, 280), (1, 560), (1, 678)]))) (.branch 40 (.pack [140, 9, 31, 11, 104, 512, 1]) (.branch 36 (.pack [182, 31, 11, 209, 17, 0]) (.dual 6 [(6, 3), (5, 11), (2, 23), (4, 24), (4, 63), (1, 64), (2, 209), (1, 245), (2, 431)])))) (.branch 144 (.branch 24 (.contra 209) (.branch 18 (.branch 16 (.contra 23) (.dual 2 [(1, 3), (1, 20), (1, 31), (2, 64), (1, 79), (1, 414), (1, 431), (1, 560), (1, 602)])) (.dual 2 [(1, 0), (1, 1), (1, 31), (1, 182), (1, 312), (1, 374), (1, 414), (1, 470), (1, 560)]))) (.branch 36 (.branch 20 (.contra 31) (.branch 16 (.contra 182) (.dual 4 [(1, 0), (4, 12), (2, 22), (2, 63), (1, 68), (3, 79), (2, 428)]))) (.dual 10 [(7, 0), (3, 5), (2, 20), (4, 22), (8, 24), (3, 63), (8, 81), (2, 158), (4, 428), (2, 470)]))))))))
private theorem cert_M720_d360RRLRRLR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 90, 120, 144, 240, 360] [80, 45] (some 10) cert_M720_d360RRLRRLR_c = true := by decide
private def cert_M720_d360RRLRRL_c : IndexedCert := .branch 48 cert_M720_d360RRLRRLL_c cert_M720_d360RRLRRLR_c
private theorem cert_M720_d360RRLRRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 90, 120, 144, 240, 360] [80, 45] (some 10) cert_M720_d360RRLRRL_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 90, 120, 144, 240, 360] [80, 45] 10 48 cert_M720_d360RRLRRLL_c cert_M720_d360RRLRRLR_c
    (by decide) cert_M720_d360RRLRRLL_ok cert_M720_d360RRLRRLR_ok
private def cert_M720_d360RRLRRRL_c : IndexedCert := (.branch 40 (.contra 43) (.branch 90 (.branch 120 (.contra 59) (.branch 18 (.branch 15 (.contra 20) (.branch 24 (.contra 185) (.branch 12 (.branch 36 (.contra 17) (.branch 20 (.contra 158) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 107), (2, 154), (2, 172), (2, 351)]))) (.branch 144 (.branch 16 (.contra 23) (.branch 240 (.contra 60) (.branch 48 (.contra 233) (.dual 2 [(1, 2), (1, 31), (1, 79), (1, 85), (2, 105), (2, 245)])))) (.branch 9 (.pack [105, 11, 6, 351, 64, 172, 31]) (.dual 2 [(1, 31), (1, 67), (2, 85), (2, 107), (1, 172), (1, 219), (1, 263)])))))) (.branch 5 (.branch 6 (.contra 85) (.branch 20 (.pack [2, 334, 158, 31, 11, 166, 60, 276]) (.branch 9 (.pack [105, 71, 11, 92, 76, 60, 16]) (.dual 4 [(1, 1), (3, 16), (1, 19), (3, 60), (3, 76), (2, 137), (1, 166), (1, 233), (2, 271), (3, 340), (1, 666)])))) (.branch 10 (.branch 9 (.contra 11) (.branch 8 (.contra 107) (.branch 15 (.contra 137) (.dual 1 [(1, 0), (1, 158), (1, 202), (1, 233), (1, 497)])))) (.branch 24 (.branch 15 (.contra 166) (.branch 36 (.contra 202) (.dual 2 [(1, 1), (1, 5), (2, 25), (2, 60), (1, 105), (1, 158), (1, 263), (1, 377)]))) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 19), (2, 31), (2, 105), (2, 233)])))))) (.branch 15 (.branch 24 (.contra 166) (.branch 5 (.branch 9 (.contra 92) (.branch 20 (.pack [334, 2, 94, 31, 7, 198, 161, 19]) (.branch 120 (.pack [87, 321, 161, 487, 359, 62, 67]) (.dual 2 [(1, 0), (1, 7), (2, 19), (1, 65), (2, 114), (2, 287), (2, 359)])))) (.branch 10 (.branch 6 (.contra 7) (.branch 8 (.contra 107) (.branch 120 (.contra 487) (.dual 2 [(2, 19), (1, 31), (1, 41), (2, 82), (1, 198), (2, 280)])))) (.branch 18 (.branch 8 (.contra 114) (.branch 120 (.contra 161) (.dual 2 [(1, 0), (2, 19), (1, 31), (1, 64), (1, 79), (2, 154), (1, 312)]))) (.branch 240 (.branch 16 (.contra 19) (.branch 144 (.contra 62) (.dual 4 [(3, 0), (1, 1), (1, 3), (2, 312), (4, 426), (2, 445), (2, 612)]))) (.branch 36 (.pack [31, 426, 12, 41, 0]) (.branch 12 (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 124), (2, 537)]) (.dual 2 [(1, 0), (1, 67), (1, 78), (2, 115)])))))))) (.branch 240 (.branch 144 (.contra 62) (.branch 48 (.branch 36 (.contra 219) (.branch 20 (.contra 612) (.branch 16 (.pack [16, 25, 172, 67, 107, 346]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 107), (2, 603), (2, 700)])))) (.branch 5 (.branch 120 (.branch 6 (.contra 321) (.dual 3 [(1, 17), (1, 29), (3, 71), (2, 74), (1, 76), (3, 107), (2, 172), (2, 537), (1, 579)])) (.dual 4 [(4, 0), (3, 2), (2, 10), (2, 17), (1, 31), (1, 76), (2, 107), (2, 142), (4, 346)])) (.branch 18 (.branch 16 (.contra 172) (.dual 2 [(1, 1), (2, 6), (1, 17), (2, 29), (1, 68), (2, 107)])) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 31), (2, 107), (2, 461)]))))) (.branch 18 (.branch 36 (.branch 12 (.contra 17) (.branch 20 (.contra 31) (.dual 4 [(3, 0), (1, 6), (2, 23), (2, 41), (1, 64), (4, 76), (2, 107), (2, 118), (2, 130), (2, 142)]))) (.branch 6 (.branch 9 (.contra 6) (.dual 4 [(4, 0), (2, 2), (2, 3), (3, 5), (2, 16), (2, 23), (1, 107), (1, 142), (2, 198), (2, 321), (2, 384)])) (.branch 24 (.branch 10 (.contra 142) (.dual 4 [(2, 2), (3, 10), (2, 23), (2, 25), (2, 29), (4, 64), (2, 74), (1, 154), (1, 435)])) (.dual 2 [(1, 2), (1, 16), (1, 23), (2, 64), (2, 107), (1, 287), (1, 537)])))) (.branch 5 (.branch 20 (.branch 4 (.contra 2) (.branch 36 (.contra 31) (.branch 8 (.contra 334) (.pack [198, 71, 29, 250])))) (.dual 8 [(3, 10), (5, 16), (2, 25), (1, 41), (8, 71), (1, 74), (7, 76), (5, 107), (6, 321), (2, 389), (1, 498)])) (.branch 12 (.dual 4 [(1, 0), (3, 1), (1, 3), (2, 10), (4, 12), (4, 16), (2, 107), (2, 389), (4, 537)]) (.dual 4 [(2, 0), (2, 5), (3, 31), (1, 41), (2, 67), (2, 107), (2, 120), (2, 129), (1, 198)]))))))))
private theorem cert_M720_d360RRLRRRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 90, 120, 144, 240] [360, 45] (some 10) cert_M720_d360RRLRRRL_c = true := by decide
private def cert_M720_d360RRLRRRR_c : IndexedCert := (.branch 5 (.branch 120 (.branch 40 (.branch 6 (.contra 84) (.branch 18 (.contra 189) (.branch 15 (.pack [92, 22, 136, 561, 87, 76, 44, 586, 94]) (.branch 20 (.pack [2, 31, 89, 29, 157, 198, 71, 173]) (.dual 5 [(1, 1), (4, 9), (1, 11), (5, 44), (4, 71), (2, 74), (2, 76), (3, 210), (1, 415), (3, 545), (5, 586)]))))) (.branch 20 (.branch 4 (.contra 2) (.branch 24 (.contra 29) (.branch 36 (.contra 31) (.branch 90 (.branch 6 (.contra 85) (.branch 12 (.contra 158) (.pack [198, 70, 351, 137, 173]))) (.branch 240 (.branch 16 (.contra 173) (.dual 4 [(1, 7), (1, 65), (3, 70), (1, 87), (1, 92), (3, 249), (4, 538), (4, 603)])) (.dual 4 [(1, 16), (2, 23), (3, 71), (4, 87), (2, 198), (1, 249), (3, 250), (1, 276)])))))) (.branch 90 (.branch 6 (.contra 85) (.branch 24 (.contra 210) (.dual 2 [(1, 20), (2, 60), (1, 71), (2, 76), (1, 137), (1, 271), (1, 351), (2, 415), (2, 593)]))) (.branch 9 (.branch 3 (.contra 71) (.branch 15 (.contra 92) (.dual 4 [(2, 6), (3, 12), (1, 41), (4, 74), (2, 108), (1, 124), (2, 249), (2, 346), (2, 498), (2, 663)]))) (.branch 4 (.branch 24 (.contra 74) (.branch 36 (.contra 76) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 87), (2, 498), (2, 603)]))) (.branch 8 (.pack [70, 87, 248, 10, 328, 41]) (.dual 9 [(9, 0), (1, 16), (1, 19), (2, 23), (1, 41), (4, 358), (4, 359), (5, 498), (4, 520), (7, 603), (1, 626)]))))))) (.branch 9 (.branch 3 (.contra 71) (.branch 15 (.contra 92) (.branch 90 (.branch 10 (.contra 11) (.branch 6 (.contra 85) (.branch 18 (.contra 351) (.dual 4 [(4, 2), (1, 12), (1, 41), (3, 124), (2, 340), (4, 346), (2, 357), (2, 655)])))) (.branch 36 (.pack [31, 76, 12, 249, 343, 346, 41]) (.dual 5 [(4, 2), (1, 6), (4, 9), (1, 10), (2, 23), (1, 25), (1, 81), (1, 121), (2, 124), (4, 249), (2, 346), (1, 357), (1, 664), (2, 700)]))))) (.branch 20 (.branch 4 (.contra 2) (.branch 36 (.contra 31) (.branch 12 (.pack [73, 94, 158, 250, 198, 89, 360]) (.branch 90 (.branch 6 (.contra 85) (.dual 1 [(1, 20), (1, 198), (1, 271), (1, 340), (1, 585)])) (.branch 48 (.branch 144 (.contra 198) (.dual 2 [(1, 0), (1, 7), (2, 25), (1, 44), (1, 65), (1, 89), (1, 335)])) (.dual 2 [(1, 0), (1, 7), (1, 23), (2, 89), (1, 162), (1, 244)])))))) (.branch 15 (.branch 10 (.branch 6 (.contra 7) (.branch 90 (.contra 137) (.dual 2 [(2, 22), (2, 23), (2, 65), (1, 76), (1, 82), (2, 108), (1, 359)]))) (.branch 36 (.branch 4 (.contra 76) (.branch 12 (.contra 359) (.dual 4 [(3, 0), (1, 5), (4, 19), (4, 20), (2, 22), (4, 41), (1, 63), (2, 343)]))) (.dual 4 [(3, 0), (2, 10), (1, 16), (3, 19), (3, 20), (2, 22), (1, 85), (1, 162), (3, 287), (1, 689), (1, 657)]))) (.branch 6 (.branch 90 (.contra 85) (.dual 2 [(2, 0), (1, 5), (1, 9), (2, 17), (2, 78), (1, 104), (2, 322)])) (.branch 36 (.branch 4 (.contra 76) (.dual 4 [(4, 17), (2, 25), (2, 41), (2, 60), (1, 63), (2, 244), (1, 271), (3, 343), (1, 521)])) (.branch 48 (.dual 8 [(1, 9), (2, 10), (6, 16), (2, 25), (7, 44), (2, 63), (1, 108), (6, 245), (8, 287), (2, 340)]) (.dual 2 [(2, 1), (1, 9), (2, 23), (1, 340), (1, 521)])))))))) (.branch 10 (.branch 90 (.branch 9 (.contra 11) (.branch 15 (.contra 137) (.branch 120 (.branch 24 (.contra 210) (.branch 16 (.pack [498, 497, 593, 9, 31, 102, 1]) (.branch 18 (.pack [189, 102, 245, 60, 415, 31]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 9), (2, 31), (2, 60)])))) (.branch 240 (.branch 144 (.contra 60) (.branch 16 (.contra 497) (.dual 1 [(1, 0), (1, 31), (1, 108), (1, 316), (1, 521)]))) (.dual 8 [(7, 0), (1, 5), (6, 9), (4, 23), (4, 25), (4, 31), (4, 41), (1, 63), (4, 158), (4, 316), (2, 521)]))))) (.branch 15 (.branch 6 (.contra 7) (.branch 240 (.branch 16 (.contra 19) (.branch 144 (.contra 488) (.dual 2 [(1, 9), (1, 22), (2, 31), (1, 65), (2, 82), (1, 280), (2, 489), (1, 678)]))) (.branch 36 (.branch 20 (.contra 31) (.dual 1 [(1, 12), (1, 22), (1, 41), (1, 65), (1, 319), (1, 426)])) (.dual 4 [(1, 9), (1, 22), (2, 23), (2, 25), (3, 65), (4, 82), (2, 115), (2, 136), (2, 198), (1, 280), (1, 678)])))) (.branch 48 (.branch 16 (.branch 12 (.contra 16) (.branch 24 (.contra 25) (.dual 2 [(1, 9), (2, 31), (1, 44), (2, 64), (2, 78), (1, 108), (2, 498)]))) (.branch 144 (.branch 36 (.contra 41) (.branch 20 (.contra 198) (.dual 2 [(1, 0), (2, 9), (2, 124), (1, 259), (1, 298), (2, 626)]))) (.branch 40 (.pack [44, 9, 31, 104, 189, 1]) (.dual 2 [(2, 0), (1, 29), (1, 31), (2, 81), (2, 108), (1, 520)])))) (.branch 120 (.branch 24 (.branch 20 (.contra 29) (.branch 36 (.contra 520) (.dual 4 [(3, 1), (2, 6), (4, 9), (1, 64), (1, 81), (2, 101), (2, 498), (2, 626)]))) (.branch 16 (.branch 144 (.contra 498) (.dual 2 [(2, 3), (2, 9), (1, 31), (2, 64), (1, 173), (1, 579)])) (.dual 2 [(1, 0), (1, 1), (2, 9), (2, 31), (1, 81), (1, 121), (1, 385)]))) (.branch 12 (.dual 4 [(1, 0), (2, 1), (1, 6), (2, 9), (2, 10), (2, 23), (4, 31), (1, 64), (2, 101), (2, 121), (2, 317)]) (.dual 2 [(1, 0), (1, 6), (2, 9), (1, 23), (2, 31), (1, 121), (1, 244)])))))) (.branch 120 (.branch 20 (.branch 24 (.contra 29) (.branch 36 (.contra 31) (.branch 90 (.branch 12 (.contra 158) (.dual 2 [(1, 0), (2, 115), (2, 173), (2, 189), (2, 198), (1, 263), (1, 302)])) (.dual 4 [(1, 0), (3, 3), (2, 64), (4, 115), (1, 157), (4, 173), (2, 189), (4, 198), (1, 262)])))) (.branch 18 (.branch 40 (.contra 189) (.branch 48 (.branch 240 (.contra 603) (.branch 16 (.pack [593, 23, 25, 16, 6, 67, 426]) (.dual 2 [(2, 6), (1, 17), (2, 20), (1, 41), (2, 63), (1, 154)]))) (.branch 36 (.pack [17, 20, 579, 79, 118, 64]) (.dual 2 [(1, 1), (1, 6), (1, 10), (1, 19), (1, 20), (1, 23), (1, 64), (1, 375), (1, 626)])))) (.branch 16 (.branch 48 (.pack [16, 25, 593, 67, 19, 41, 381]) (.branch 40 (.branch 144 (.contra 586) (.dual 2 [(2, 1), (1, 22), (1, 210), (2, 381), (1, 561), (2, 579)])) (.dual 8 [(3, 0), (5, 1), (1, 3), (2, 12), (4, 19), (2, 60), (6, 129), (2, 210), (4, 375), (4, 426), (2, 579)]))) (.branch 24 (.branch 90 (.contra 210) (.dual 2 [(1, 3), (1, 12), (1, 22), (1, 41), (2, 63), (1, 167), (1, 381), (1, 626)])) (.dual 8 [(6, 0), (2, 1), (1, 12), (1, 41), (4, 44), (4, 60), (3, 124), (2, 381), (2, 415), (6, 426), (2, 458)]))))) (.branch 48 (.branch 16 (.branch 12 (.contra 16) (.branch 24 (.contra 25) (.dual 2 [(1, 0), (2, 20), (2, 44), (1, 67), (1, 78), (2, 130), (2, 198)]))) (.branch 144 (.branch 36 (.contra 41) (.branch 20 (.contra 198) (.dual 2 [(1, 0), (2, 22), (2, 60), (2, 124), (1, 259), (1, 298)]))) (.branch 12 (.dual 4 [(3, 0), (1, 1), (1, 3), (4, 10), (2, 12), (2, 17), (2, 20), (4, 44), (2, 158), (2, 312)]) (.dual 2 [(1, 0), (1, 5), (2, 20), (2, 31), (2, 44), (1, 63)])))) (.branch 18 (.branch 12 (.branch 36 (.contra 17) (.dual 2 [(2, 0), (2, 10), (1, 19), (1, 20), (1, 23), (2, 81), (1, 158), (1, 538)])) (.branch 15 (.branch 90 (.contra 20) (.dual 2 [(1, 0), (1, 19), (2, 22), (1, 23), (1, 31), (1, 64), (1, 79), (1, 162), (1, 312)])) (.dual 2 [(2, 6), (1, 23), (2, 31), (1, 60), (2, 63), (1, 585)]))) (.branch 20 (.branch 36 (.contra 31) (.branch 90 (.branch 12 (.contra 158) (.dual 4 [(3, 0), (2, 60), (2, 129), (1, 263), (1, 302), (2, 312), (2, 428), (2, 441), (2, 585)])) (.dual 2 [(1, 0), (1, 5), (1, 63), (2, 312), (2, 538)]))) (.branch 24 (.dual 4 [(1, 0), (2, 1), (3, 5), (2, 12), (1, 19), (3, 22), (2, 60), (1, 63), (2, 129), (1, 585)]) (.dual 2 [(1, 0), (1, 3), (1, 12), (1, 19), (1, 60), (1, 428), (1, 674)]))))))))
private theorem cert_M720_d360RRLRRRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 90, 120, 144, 240] [45] (some 11) cert_M720_d360RRLRRRR_c = true := by decide
private def cert_M720_d360RRLRRR_c : IndexedCert := .branch 360 cert_M720_d360RRLRRRL_c cert_M720_d360RRLRRRR_c
private theorem cert_M720_d360RRLRRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 90, 120, 144, 240, 360] [45] (some 11) cert_M720_d360RRLRRR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 90, 120, 144, 240, 360] [45] 11 360 cert_M720_d360RRLRRRL_c cert_M720_d360RRLRRRR_c
    (by decide) cert_M720_d360RRLRRRL_ok cert_M720_d360RRLRRRR_ok
private def cert_M720_d360RRLRR_c : IndexedCert := .branch 80 cert_M720_d360RRLRRL_c cert_M720_d360RRLRRR_c
private theorem cert_M720_d360RRLRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 80, 90, 120, 144, 240, 360] [45] (some 11) cert_M720_d360RRLRR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 80, 90, 120, 144, 240, 360] [45] 11 80 cert_M720_d360RRLRRL_c cert_M720_d360RRLRRR_c
    (by decide) cert_M720_d360RRLRRL_ok cert_M720_d360RRLRRR_ok
private def cert_M720_d360RRLR_c : IndexedCert := .branch 60 cert_M720_d360RRLRL_c cert_M720_d360RRLRR_c
private theorem cert_M720_d360RRLR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [45] (some 11) cert_M720_d360RRLR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [45] 11 60 cert_M720_d360RRLRL_c cert_M720_d360RRLRR_c
    (by decide) cert_M720_d360RRLRL_ok cert_M720_d360RRLRR_ok
private def cert_M720_d360RRL_c : IndexedCert := .branch 30 cert_M720_d360RRLL_c cert_M720_d360RRLR_c
private theorem cert_M720_d360RRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [45] (some 11) cert_M720_d360RRL_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [45] 11 30 cert_M720_d360RRLL_c cert_M720_d360RRLR_c
    (by decide) cert_M720_d360RRLL_ok cert_M720_d360RRLR_ok
private def cert_M720_d360RRRLL_c : IndexedCert := (.branch 15 (.branch 12 (.contra 15) (.branch 90 (.contra 20) (.branch 20 (.contra 21) (.branch 10 (.branch 6 (.contra 7) (.branch 30 (.contra 14) (.branch 36 (.contra 144) (.branch 40 (.pack [510, 45, 9, 22, 311, 65, 162, 138]) (.dual 2 [(1, 23), (1, 53), (2, 65), (2, 87), (1, 138), (1, 141), (2, 142), (1, 162), (2, 311)]))))) (.branch 16 (.branch 240 (.contra 19) (.branch 144 (.contra 23) (.branch 40 (.branch 24 (.contra 22) (.branch 120 (.contra 45) (.branch 48 (.contra 184) (.dual 2 [(1, 66), (1, 114), (2, 181), (1, 240), (1, 311), (2, 398), (1, 455)])))) (.branch 48 (.branch 24 (.contra 25) (.pack [396, 114, 679, 51, 311, 683])) (.dual 2 [(1, 64), (1, 66), (2, 114), (2, 168), (2, 181), (1, 311), (2, 398)]))))) (.branch 8 (.branch 360 (.contra 114) (.branch 24 (.contra 116) (.branch 30 (.pack [117, 423, 66, 128, 162, 38, 4]) (.dual 2 [(1, 49), (1, 51), (1, 87), (2, 97), (1, 162), (2, 311), (1, 332), (2, 680)])))) (.branch 9 (.pack [6, 128, 311, 64, 22, 49, 93, 161]) (.branch 240 (.pack [162, 49, 53, 22, 398, 66, 161]) (.branch 120 (.pack [168, 45, 161, 51, 398, 66]) (.dual 4 [(2, 4), (3, 22), (1, 41), (2, 66), (2, 289), (1, 397), (1, 398), (2, 597), (1, 599), (2, 680)])))))))))) (.branch 12 (.branch 10 (.contra 13) (.branch 36 (.contra 17) (.branch 90 (.contra 155) (.branch 48 (.branch 16 (.contra 16) (.branch 240 (.contra 49) (.branch 144 (.contra 154) (.branch 20 (.branch 30 (.contra 18) (.branch 80 (.contra 159) (.dual 4 [(2, 2), (2, 3), (1, 6), (2, 29), (2, 34), (2, 45), (3, 64), (1, 73), (1, 250), (4, 430)]))) (.dual 2 [(2, 0), (2, 10), (1, 38), (1, 45), (1, 81), (1, 93), (1, 152), (1, 289), (1, 532)]))))) (.branch 120 (.branch 40 (.contra 45) (.branch 360 (.contra 532) (.branch 30 (.pack [32, 111, 18, 3, 533, 93, 151]) (.dual 2 [(2, 0), (1, 10), (1, 29), (2, 81), (2, 151), (1, 336), (2, 533)])))) (.branch 30 (.branch 20 (.contra 18) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 10), (2, 93), (2, 152), (2, 181), (2, 533)])) (.dual 4 [(1, 0), (2, 1), (2, 3), (1, 6), (4, 10), (4, 23), (4, 53), (1, 73), (4, 152), (3, 664)]))))))) (.branch 30 (.branch 20 (.contra 30) (.branch 16 (.branch 144 (.contra 23) (.branch 80 (.contra 181) (.branch 40 (.pack [178, 184, 34, 36, 75, 6, 42, 510, 240]) (.branch 48 (.branch 24 (.contra 25) (.branch 240 (.contra 49) (.branch 10 (.contra 141) (.branch 120 (.contra 180) (.pack [6, 67, 42, 330]))))) (.branch 10 (.branch 240 (.contra 139) (.branch 90 (.contra 143) (.pack [144, 6, 75, 142, 109]))) (.dual 2 [(1, 0), (1, 6), (2, 32), (2, 42), (1, 64), (2, 75), (2, 172)])))))) (.branch 40 (.branch 24 (.contra 34) (.branch 120 (.contra 36) (.branch 90 (.pack [438, 143, 42, 600, 6, 260, 44, 602]) (.branch 48 (.branch 80 (.contra 38) (.branch 240 (.contra 44) (.pack [514, 6, 39, 75, 240]))) (.dual 2 [(1, 0), (1, 6), (1, 9), (1, 53), (1, 62), (1, 64), (2, 75), (1, 144), (1, 439), (1, 597)]))))) (.branch 10 (.branch 90 (.contra 143) (.branch 36 (.contra 144) (.dual 2 [(1, 0), (1, 6), (2, 38), (1, 64), (2, 75), (2, 109), (2, 142), (2, 506)]))) (.branch 36 (.branch 90 (.contra 42) (.dual 2 [(1, 0), (1, 6), (2, 41), (2, 53), (1, 64), (2, 75), (2, 118), (2, 220)])) (.branch 5 (.branch 6 (.contra 4) (.branch 4 (.contra 75) (.branch 9 (.contra 93) (.dual 1 [(1, 32), (1, 38), (1, 60), (1, 330)])))) (.branch 48 (.branch 80 (.contra 38) (.branch 240 (.contra 49) (.dual 2 [(1, 32), (1, 59), (2, 64), (1, 185), (2, 298)]))) (.dual 2 [(2, 6), (2, 32), (1, 53), (1, 62), (2, 260), (1, 597)])))))))) (.branch 48 (.branch 240 (.contra 49) (.branch 40 (.branch 24 (.contra 34) (.branch 120 (.contra 45) (.branch 16 (.contra 184) (.branch 36 (.pack [144, 439, 41, 39, 42, 6, 68, 200]) (.dual 2 [(1, 2), (2, 6), (1, 200), (2, 240), (1, 289), (2, 514), (2, 600)]))))) (.branch 16 (.branch 144 (.contra 23) (.branch 24 (.contra 25) (.branch 10 (.contra 141) (.dual 4 [(1, 2), (1, 6), (1, 42), (4, 51), (3, 78), (1, 276), (2, 330), (2, 430), (3, 473), (3, 681)])))) (.branch 90 (.branch 36 (.contra 42) (.branch 144 (.contra 607) (.dual 2 [(1, 11), (1, 64), (2, 185), (2, 200), (1, 245), (2, 299), (2, 333)]))) (.branch 80 (.branch 120 (.contra 51) (.branch 20 (.contra 200) (.dual 2 [(2, 5), (1, 41), (2, 64), (1, 144), (2, 289), (1, 514)]))) (.branch 10 (.pack [514, 144, 6, 142, 109, 2]) (.dual 2 [(1, 2), (1, 5), (1, 29), (1, 41), (2, 64), (1, 220), (1, 298), (1, 330)]))))))) (.branch 40 (.branch 24 (.contra 34) (.branch 120 (.contra 45) (.branch 36 (.pack [439, 42, 144, 39, 79, 221, 64, 24]) (.dual 2 [(1, 0), (2, 2), (1, 6), (2, 9), (2, 23), (2, 53), (1, 64), (2, 600)])))) (.branch 36 (.branch 90 (.contra 42) (.branch 10 (.contra 144) (.dual 2 [(1, 0), (2, 2), (1, 6), (2, 23), (2, 53), (1, 64), (2, 118), (2, 220)]))) (.branch 120 (.branch 360 (.branch 90 (.contra 59) (.dual 2 [(1, 6), (2, 23), (2, 29), (2, 53), (1, 120), (2, 330), (1, 384), (2, 636)])) (.dual 6 [(3, 0), (2, 2), (3, 6), (2, 11), (6, 23), (4, 29), (6, 53), (1, 64), (2, 74), (4, 109), (2, 260), (2, 333)])) (.branch 240 (.branch 80 (.contra 53) (.branch 16 (.branch 144 (.contra 23) (.branch 360 (.contra 172) (.branch 24 (.contra 175) (.dual 1 [(1, 0), (1, 2), (1, 11)])))) (.dual 8 [(6, 2), (5, 5), (6, 60), (2, 62), (8, 64), (1, 103), (3, 142), (2, 299), (2, 330), (1, 430)]))) (.branch 90 (.dual 40 [(28, 0), (15, 2), (40, 11), (20, 23), (20, 24), (30, 185), (12, 260), (12, 299), (5, 330), (20, 332), (5, 430), (10, 436)]) (.dual 2 [(1, 0), (1, 2), (1, 6), (1, 23), (1, 64), (1, 88), (2, 142), (1, 431)]))))))))))
private theorem cert_M720_d360RRRLL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 20, 24, 30, 36, 40, 48, 80, 90, 120, 144, 240, 360] [60, 18] (some 10) cert_M720_d360RRRLL_c = true := by decide
private def cert_M720_d360RRRLRL_c : IndexedCert := (.branch 48 (.branch 30 (.contra 38) (.branch 120 (.contra 51) (.branch 16 (.branch 12 (.contra 16) (.branch 144 (.contra 23) (.branch 20 (.contra 24) (.branch 24 (.contra 25) (.dual 2 [(2, 20), (1, 64), (2, 78), (2, 88), (1, 130), (2, 140), (2, 172), (1, 681)]))))) (.branch 12 (.branch 36 (.contra 17) (.branch 144 (.contra 154) (.branch 20 (.contra 159) (.dual 2 [(2, 1), (1, 6), (2, 10), (1, 86), (2, 147), (2, 152), (1, 352), (2, 515)])))) (.branch 10 (.branch 15 (.contra 138) (.branch 90 (.contra 515) (.branch 40 (.pack [44, 9, 512, 522, 352, 39, 0]) (.dual 2 [(1, 0), (2, 2), (1, 6), (2, 41), (1, 64), (2, 108), (2, 142)])))) (.branch 144 (.branch 36 (.contra 41) (.dual 4 [(1, 0), (2, 20), (2, 62), (2, 86), (2, 162), (3, 259), (1, 298), (2, 352), (2, 431), (2, 435), (2, 476), (2, 599), (2, 602)])) (.branch 15 (.branch 90 (.contra 20) (.dual 2 [(1, 6), (2, 22), (2, 68), (1, 86), (2, 114), (2, 164), (1, 352)])) (.branch 6 (.pack [86, 6, 0, 44, 303, 5]) (.dual 9 [(9, 2), (1, 39), (8, 44), (7, 64), (2, 105), (5, 118), (4, 185), (1, 222), (2, 666)]))))))))) (.branch 120 (.branch 240 (.contra 57) (.branch 40 (.branch 30 (.contra 36) (.branch 360 (.branch 36 (.contra 39) (.branch 90 (.contra 59) (.branch 12 (.contra 152) (.branch 15 (.contra 161) (.dual 2 [(2, 9), (2, 23), (2, 29), (1, 64), (1, 84), (1, 257), (1, 296), (1, 350)]))))) (.branch 5 (.branch 6 (.contra 84) (.branch 9 (.contra 350) (.branch 8 (.pack [332, 333, 88, 9, 89, 70, 87, 339, 17]) (.dual 2 [(1, 2), (2, 20), (1, 29), (1, 74), (2, 151), (2, 223), (2, 270)])))) (.branch 16 (.pack [24, 151, 23, 177, 140, 295, 20, 467]) (.branch 10 (.pack [512, 513, 9, 136, 157, 6, 247]) (.branch 12 (.pack [535, 17, 157, 20, 3, 10, 64]) (.dual 2 [(2, 22), (2, 64), (1, 79), (1, 223), (1, 301), (1, 432), (1, 602)]))))))) (.branch 360 (.branch 90 (.contra 59) (.branch 15 (.contra 161) (.branch 30 (.branch 24 (.contra 32) (.branch 10 (.contra 505) (.branch 144 (.contra 597) (.dual 6 [(2, 2), (4, 4), (1, 18), (1, 24), (4, 64), (2, 79), (5, 151), (2, 238), (2, 314), (4, 437)])))) (.branch 16 (.pack [24, 23, 151, 177, 384, 256, 467, 88]) (.branch 12 (.pack [17, 535, 384, 29, 81, 70]) (.dual 2 [(2, 2), (1, 6), (2, 63), (1, 120), (2, 223), (1, 384)])))))) (.branch 12 (.branch 36 (.contra 17) (.branch 16 (.contra 151) (.branch 144 (.contra 535) (.branch 30 (.pack [32, 18, 111, 3, 20, 93]) (.dual 2 [(1, 3), (2, 20), (2, 29), (1, 64), (1, 70), (1, 81), (1, 248)]))))) (.branch 30 (.branch 24 (.contra 32) (.branch 8 (.pack [95, 437, 23, 143, 238, 115, 93]) (.dual 2 [(1, 4), (1, 14), (1, 20), (1, 24), (1, 64), (1, 80), (1, 93), (1, 143), (2, 223), (1, 256)]))) (.branch 16 (.pack [23, 24, 177, 295, 20, 467, 88]) (.branch 5 (.dual 2 [(2, 0), (1, 2), (2, 11), (1, 29), (1, 74), (2, 87), (2, 223)]) (.dual 2 [(2, 6), (2, 20), (1, 29), (1, 63), (1, 68), (1, 223), (1, 431)])))))))) (.branch 15 (.branch 90 (.contra 20) (.branch 240 (.branch 16 (.contra 19) (.branch 12 (.contra 147) (.branch 144 (.contra 162) (.branch 20 (.contra 164) (.dual 2 [(1, 0), (1, 6), (2, 22), (1, 65), (2, 114), (2, 283), (1, 453), (1, 508)]))))) (.branch 40 (.branch 24 (.contra 22) (.branch 10 (.pack [7, 9, 140, 512, 14, 82, 65, 39]) (.branch 360 (.branch 36 (.contra 39) (.branch 8 (.contra 114) (.branch 12 (.contra 152) (.dual 2 [(1, 2), (1, 4), (1, 6), (1, 23), (1, 24), (1, 64), (1, 257), (1, 597)])))) (.dual 2 [(1, 0), (2, 2), (2, 17), (2, 117), (1, 395), (2, 457), (1, 647)])))) (.branch 9 (.branch 6 (.contra 6) (.dual 3 [(3, 14), (2, 23), (1, 24), (3, 64), (3, 81), (1, 114), (1, 118), (2, 126), (1, 332), (2, 365)])) (.branch 20 (.branch 16 (.contra 24) (.dual 3 [(1, 0), (3, 2), (1, 14), (2, 17), (1, 18), (2, 65), (1, 119), (2, 397), (2, 431), (1, 610)])) (.branch 10 (.pack [7, 14, 65, 82, 23, 114]) (.dual 2 [(1, 1), (1, 4), (1, 17), (2, 23), (1, 68), (1, 90), (1, 114), (1, 397)]))))))) (.branch 30 (.branch 20 (.branch 12 (.contra 18) (.branch 16 (.contra 24) (.branch 240 (.contra 194) (.branch 9 (.pack [314, 6, 93, 131, 64, 11, 476, 477]) (.dual 12 [(5, 0), (7, 2), (3, 39), (5, 69), (3, 89), (9, 119), (9, 143), (3, 145), (2, 277), (7, 401), (9, 597), (3, 602)]))))) (.branch 10 (.branch 90 (.contra 143) (.branch 40 (.branch 8 (.contra 9) (.branch 16 (.contra 140) (.pack [145, 512, 4, 133, 39, 64]))) (.branch 240 (.pack [133, 508, 139, 506, 4, 142, 64]) (.branch 5 (.pack [4, 93, 72, 17, 88, 142]) (.dual 2 [(1, 3), (1, 17), (2, 23), (2, 64), (1, 79), (2, 142)]))))) (.branch 360 (.branch 144 (.contra 597) (.branch 9 (.pack [6, 462, 93, 64, 81, 39, 185]) (.branch 40 (.pack [152, 39, 172, 257, 4, 185]) (.dual 2 [(1, 1), (2, 4), (1, 17), (1, 68), (2, 172), (2, 185)])))) (.branch 9 (.branch 6 (.contra 6) (.branch 5 (.contra 93) (.dual 2 [(2, 23), (2, 64), (2, 81), (1, 118), (1, 205), (1, 222), (1, 438)]))) (.branch 8 (.dual 2 [(2, 0), (1, 10), (1, 17), (2, 23), (1, 118), (2, 283), (2, 438)]) (.dual 2 [(1, 1), (2, 4), (1, 17), (2, 23), (1, 68), (2, 205)])))))) (.branch 12 (.branch 36 (.contra 17) (.branch 240 (.branch 10 (.contra 133) (.branch 90 (.contra 534) (.dual 4 [(1, 0), (3, 1), (1, 3), (2, 6), (1, 10), (2, 24), (4, 62), (2, 88), (3, 205), (1, 410), (2, 664)]))) (.branch 40 (.branch 360 (.contra 152) (.dual 6 [(6, 0), (5, 10), (2, 24), (6, 81), (1, 88), (2, 140), (1, 361), (4, 362), (4, 512), (2, 602)])) (.dual 4 [(2, 0), (1, 1), (4, 24), (1, 64), (3, 81), (2, 102), (2, 142), (2, 185), (4, 332)])))) (.branch 144 (.branch 16 (.contra 23) (.branch 40 (.branch 10 (.contra 512) (.branch 90 (.contra 602) (.dual 4 [(1, 0), (2, 2), (2, 6), (3, 39), (2, 64), (1, 79), (4, 205), (1, 257), (2, 332), (2, 431)]))) (.dual 10 [(2, 0), (3, 2), (7, 6), (9, 60), (1, 64), (7, 68), (1, 102), (8, 142), (7, 332), (3, 431), (2, 476), (1, 508), (2, 610)]))) (.branch 6 (.branch 9 (.contra 6) (.dual 4 [(4, 0), (2, 2), (3, 5), (2, 24), (2, 39), (2, 79), (4, 102), (2, 172), (1, 205), (1, 370)])) (.branch 24 (.dual 2 [(1, 2), (1, 11), (1, 24), (1, 64), (1, 68), (1, 88), (1, 118), (1, 142), (1, 185), (2, 205)]) (.dual 440 [(330, 2), (275, 9), (80, 11), (110, 24), (165, 39), (308, 64), (55, 68), (110, 88), (55, 105), (220, 172), (220, 222), (80, 245)])))))))))
private theorem cert_M720_d360RRRLRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 20, 24, 30, 36, 40, 48, 90, 120, 144, 240, 360] [80, 18] (some 10) cert_M720_d360RRRLRL_c = true := by decide
private def cert_M720_d360RRRLRR_c : IndexedCert := (.branch 30 (.branch 120 (.branch 24 (.contra 32) (.branch 40 (.contra 36) (.branch 10 (.branch 15 (.contra 14) (.branch 90 (.contra 143) (.branch 360 (.contra 505) (.branch 16 (.pack [23, 139, 180, 437, 6, 72, 18]) (.dual 4 [(4, 18), (1, 41), (3, 68), (4, 93), (4, 95), (2, 215), (1, 259), (2, 506)]))))) (.branch 8 (.branch 6 (.contra 95) (.branch 12 (.contra 111) (.pack [437, 238, 215, 115, 93, 59, 23]))) (.branch 48 (.branch 16 (.contra 180) (.branch 240 (.contra 215) (.dual 2 [(1, 0), (1, 18), (1, 20), (1, 41), (1, 59), (1, 69), (1, 79), (2, 93), (1, 154), (1, 161)]))) (.branch 9 (.pack [6, 93, 64, 81, 20, 23, 131]) (.dual 2 [(2, 0), (2, 2), (2, 17), (1, 19), (1, 20), (1, 23), (1, 59), (1, 62)]))))))) (.branch 10 (.branch 15 (.contra 14) (.branch 90 (.contra 143) (.branch 24 (.branch 360 (.contra 142) (.branch 40 (.contra 145) (.branch 48 (.branch 16 (.contra 25) (.branch 240 (.contra 517) (.dual 2 [(2, 3), (2, 41), (1, 64), (1, 72), (1, 93), (2, 119)]))) (.dual 2 [(1, 6), (2, 17), (1, 23), (1, 63), (1, 72), (1, 80), (1, 90), (1, 139), (1, 314), (1, 506)])))) (.branch 16 (.branch 144 (.contra 23) (.branch 240 (.contra 139) (.branch 9 (.pack [6, 93, 9, 64, 16, 131]) (.dual 4 [(1, 2), (4, 9), (4, 17), (1, 69), (3, 72), (2, 78), (2, 400)])))) (.branch 12 (.branch 36 (.contra 17) (.branch 20 (.contra 18) (.dual 2 [(2, 1), (1, 4), (1, 6), (2, 9), (1, 62), (1, 93), (1, 154), (1, 531)]))) (.branch 6 (.pack [4, 6, 0, 9, 385, 79]) (.dual 2 [(2, 2), (1, 9), (1, 39), (1, 41), (2, 64), (1, 108), (1, 506)]))))))) (.branch 9 (.branch 6 (.contra 6) (.branch 5 (.contra 93) (.branch 360 (.branch 12 (.pack [18, 81, 122, 12, 64, 126, 445, 105, 23]) (.dual 2 [(2, 39), (1, 62), (2, 64), (2, 105), (2, 126), (1, 172), (1, 313), (1, 314), (1, 479)])) (.dual 2 [(1, 10), (1, 12), (2, 20), (2, 23), (2, 44), (2, 64), (1, 118), (2, 314)])))) (.branch 36 (.branch 12 (.contra 17) (.branch 360 (.branch 40 (.contra 39) (.dual 4 [(1, 2), (2, 4), (4, 20), (4, 23), (3, 68), (4, 118), (4, 219), (1, 277), (2, 401)])) (.dual 4 [(1, 2), (2, 4), (4, 20), (4, 23), (4, 44), (3, 68), (4, 118), (1, 277), (2, 401)]))) (.branch 12 (.branch 20 (.contra 18) (.dual 2 [(2, 1), (2, 4), (2, 10), (1, 16), (1, 19), (1, 20), (1, 60), (2, 152), (1, 154)])) (.branch 15 (.branch 90 (.contra 20) (.dual 2 [(2, 0), (2, 2), (1, 19), (2, 22), (1, 23), (2, 114), (1, 162)])) (.branch 16 (.branch 144 (.contra 23) (.pack [172, 4, 25, 438, 69])) (.dual 2 [(2, 4), (1, 44), (1, 62), (2, 69), (1, 185), (1, 435), (1, 438)])))))))) (.branch 360 (.branch 15 (.branch 90 (.contra 20) (.branch 8 (.contra 114) (.branch 120 (.contra 161) (.branch 12 (.branch 36 (.contra 17) (.branch 40 (.contra 152) (.dual 1 [(1, 1), (1, 6), (1, 23), (1, 94), (1, 142), (1, 531)]))) (.branch 16 (.branch 240 (.contra 19) (.branch 144 (.contra 23) (.dual 1 [(1, 2), (1, 6), (1, 25), (1, 39), (1, 65)]))) (.dual 2 [(1, 0), (2, 2), (1, 7), (2, 39), (2, 62), (1, 65), (2, 126)])))))) (.branch 12 (.branch 36 (.contra 17) (.branch 40 (.contra 152) (.branch 48 (.branch 16 (.contra 16) (.branch 144 (.contra 154) (.branch 240 (.contra 531) (.dual 2 [(2, 1), (2, 10), (1, 11), (1, 59), (1, 120), (2, 250)])))) (.branch 90 (.pack [185, 59, 3, 60, 105, 362, 245]) (.dual 2 [(2, 0), (2, 2), (2, 10), (1, 23), (1, 62), (2, 120), (1, 172)]))))) (.branch 24 (.branch 10 (.contra 142) (.branch 90 (.contra 185) (.dual 2 [(1, 0), (1, 2), (1, 6), (2, 25), (1, 29), (1, 39), (2, 62), (1, 64), (1, 74), (1, 118), (1, 433)]))) (.branch 16 (.branch 144 (.contra 23) (.branch 240 (.contra 172) (.branch 6 (.branch 9 (.contra 6) (.dual 2 [(2, 0), (1, 59), (1, 78), (1, 79), (2, 89), (1, 102), (1, 384), (1, 399)])) (.dual 2 [(2, 2), (2, 9), (2, 59), (1, 64), (1, 130), (1, 681)])))) (.branch 40 (.branch 36 (.contra 39) (.dual 2 [(1, 0), (2, 2), (1, 6), (2, 9), (1, 44), (2, 59), (1, 62), (1, 64), (1, 599)])) (.branch 90 (.branch 120 (.contra 59) (.dual 2 [(2, 2), (1, 60), (1, 64), (2, 102), (1, 105), (1, 219), (1, 233), (1, 666)])) (.dual 2 [(2, 0), (2, 2), (1, 41), (1, 62), (2, 120), (1, 219)]))))))) (.branch 12 (.branch 36 (.contra 17) (.branch 4 (.branch 3 (.contra 1) (.branch 6 (.contra 3) (.branch 9 (.contra 81) (.dual 2 [(2, 2), (2, 10), (1, 20), (2, 23), (2, 44), (1, 82), (1, 316)])))) (.branch 15 (.branch 90 (.contra 20) (.dual 2 [(2, 6), (2, 16), (2, 22), (2, 65), (1, 87), (1, 94), (1, 115), (2, 162)])) (.branch 48 (.branch 16 (.contra 16) (.branch 144 (.contra 154) (.dual 2 [(1, 0), (1, 10), (1, 29), (1, 44), (1, 64), (1, 102), (1, 108), (1, 350), (1, 362)]))) (.branch 8 (.branch 24 (.contra 10) (.dual 4 [(2, 0), (2, 6), (4, 9), (3, 23), (1, 60), (1, 64), (1, 73), (1, 328), (1, 362), (2, 432), (1, 663)])) (.dual 4 [(1, 6), (2, 23), (1, 29), (2, 60), (3, 64), (2, 101), (1, 250), (1, 273), (2, 363), (2, 513)])))))) (.branch 15 (.branch 90 (.contra 20) (.branch 10 (.branch 6 (.contra 7) (.branch 3 (.branch 2 (.contra 65) (.branch 9 (.contra 280) (.dual 1 [(1, 68), (1, 136), (1, 162), (1, 276), (1, 279)]))) (.branch 240 (.branch 16 (.contra 19) (.branch 144 (.contra 162) (.dual 2 [(1, 2), (1, 108), (2, 136), (1, 167), (1, 319), (1, 365), (1, 678)]))) (.dual 2 [(1, 2), (2, 23), (2, 136), (1, 319), (1, 365), (2, 678)])))) (.branch 16 (.branch 240 (.contra 19) (.branch 144 (.contra 23) (.dual 8 [(1, 0), (4, 2), (1, 6), (8, 22), (5, 64), (2, 68), (4, 87), (4, 115), (2, 313), (6, 399)]))) (.dual 4 [(1, 0), (2, 2), (1, 6), (3, 22), (2, 41), (1, 44), (3, 64), (2, 79), (2, 87), (2, 115), (2, 162), (1, 167)])))) (.branch 6 (.branch 9 (.contra 6) (.dual 2 [(2, 0), (1, 5), (2, 23), (1, 29), (1, 44), (2, 79), (1, 84), (2, 102), (1, 335)])) (.branch 8 (.branch 3 (.dual 4 [(1, 2), (1, 9), (4, 23), (3, 44), (1, 63), (1, 64), (3, 68), (2, 70), (1, 108), (2, 245), (1, 277), (3, 278), (2, 432)]) (.dual 4 [(2, 2), (3, 9), (2, 23), (1, 44), (2, 60), (1, 108), (4, 118), (2, 313), (2, 432), (2, 663)])) (.branch 16 (.branch 144 (.contra 23) (.branch 3 (.dual 2 [(1, 11), (2, 25), (1, 64), (2, 68), (2, 173), (1, 245)]) (.dual 2 [(1, 2), (2, 11), (1, 29), (2, 44), (1, 74)]))) (.dual 8 [(4, 2), (3, 11), (4, 29), (4, 41), (4, 44), (4, 60), (3, 64), (2, 68), (2, 74), (1, 245), (2, 247), (2, 350)]))))))))
private theorem cert_M720_d360RRRLRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 20, 24, 30, 36, 40, 48, 90, 120, 144, 240, 360] [18] (some 11) cert_M720_d360RRRLRR_c = true := by decide
private def cert_M720_d360RRRLR_c : IndexedCert := .branch 80 cert_M720_d360RRRLRL_c cert_M720_d360RRRLRR_c
private theorem cert_M720_d360RRRLR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 20, 24, 30, 36, 40, 48, 80, 90, 120, 144, 240, 360] [18] (some 11) cert_M720_d360RRRLR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 20, 24, 30, 36, 40, 48, 80, 90, 120, 144, 240, 360] [18] 11 80 cert_M720_d360RRRLRL_c cert_M720_d360RRRLRR_c
    (by decide) cert_M720_d360RRRLRL_ok cert_M720_d360RRRLRR_ok
private def cert_M720_d360RRRL_c : IndexedCert := .branch 60 cert_M720_d360RRRLL_c cert_M720_d360RRRLR_c
private theorem cert_M720_d360RRRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [18] (some 11) cert_M720_d360RRRL_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [18] 11 60 cert_M720_d360RRRLL_c cert_M720_d360RRRLR_c
    (by decide) cert_M720_d360RRRLL_ok cert_M720_d360RRRLR_ok
private def cert_M720_d360RRRRLL_c : IndexedCert := (.branch 20 (.contra 24) (.branch 48 (.branch 12 (.contra 16) (.branch 24 (.contra 25) (.branch 30 (.contra 38) (.branch 120 (.contra 51) (.branch 240 (.pack [500, 44, 49, 19, 86, 60, 67, 219]) (.dual 2 [(1, 0), (1, 67), (1, 78), (2, 88), (2, 130), (2, 138), (2, 184), (2, 233)])))))) (.branch 240 (.branch 15 (.contra 19) (.branch 60 (.contra 53) (.branch 120 (.contra 57) (.branch 10 (.pack [101, 133, 140, 139, 244, 88, 60, 461]) (.branch 90 (.branch 144 (.contra 60) (.branch 36 (.contra 222) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 88), (2, 178), (2, 461)]))) (.dual 4 [(3, 0), (1, 5), (4, 12), (4, 62), (1, 63), (2, 88), (2, 178), (2, 205), (2, 283)])))))) (.branch 120 (.branch 12 (.contra 151) (.branch 24 (.contra 177) (.branch 40 (.pack [140, 45, 36, 295, 470, 223, 88, 647]) (.dual 4 [(1, 0), (4, 59), (2, 65), (2, 87), (2, 88), (2, 181), (2, 223), (1, 256), (3, 295), (2, 464), (2, 467), (2, 503)])))) (.branch 40 (.branch 10 (.contra 140) (.branch 15 (.branch 24 (.contra 22) (.branch 6 (.contra 395) (.dual 2 [(2, 15), (2, 39), (1, 88), (1, 117), (2, 457), (2, 647), (1, 649)]))) (.branch 8 (.branch 5 (.contra 88) (.branch 60 (.pack [97, 181, 113, 34, 240, 42, 469]) (.branch 24 (.pack [5, 10, 63, 129, 39]) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 39), (2, 470)])))) (.branch 60 (.branch 24 (.contra 34) (.branch 30 (.contra 181) (.dual 3 [(2, 0), (1, 1), (1, 3), (2, 39), (1, 42), (2, 469), (1, 470), (1, 528)]))) (.branch 12 (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 12), (2, 361), (2, 528)]) (.dual 4 [(2, 0), (2, 4), (3, 39), (2, 129), (2, 470), (1, 567), (1, 648), (1, 660)])))))) (.branch 30 (.branch 60 (.contra 181) (.branch 360 (.branch 9 (.contra 462) (.branch 5 (.branch 6 (.contra 4) (.branch 8 (.contra 88) (.dual 10 [(6, 1), (9, 14), (1, 72), (5, 202), (4, 361), (5, 633), (3, 642), (2, 669), (1, 658)]))) (.branch 90 (.branch 144 (.contra 633) (.dual 2 [(2, 0), (1, 10), (2, 14), (1, 202), (1, 407)])) (.dual 2 [(1, 0), (1, 3), (1, 10), (2, 14), (1, 640), (1, 645)])))) (.branch 5 (.branch 6 (.contra 4) (.branch 8 (.contra 88) (.branch 10 (.pack [72, 14, 11, 361]) (.dual 2 [(2, 1), (1, 127), (1, 129), (1, 662)])))) (.branch 15 (.branch 10 (.contra 14) (.branch 9 (.pack [127, 12, 129, 0]) (.dual 2 [(1, 0), (1, 3), (1, 10), (1, 661), (1, 670)]))) (.branch 12 (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 10), (2, 11)]) (.dual 2 [(1, 0), (1, 5), (2, 11), (1, 63)])))))) (.branch 12 (.dual 4 [(3, 0), (1, 1), (1, 3), (2, 10), (4, 12), (2, 13), (2, 15), (2, 82), (2, 88), (2, 361), (4, 528)]) (.branch 8 (.branch 5 (.contra 88) (.branch 24 (.pack [5, 63, 129, 116, 202]) (.dual 8 [(3, 0), (2, 11), (2, 42), (2, 65), (1, 66), (5, 77), (4, 105), (4, 493), (2, 674)]))) (.branch 9 (.branch 24 (.branch 144 (.contra 129) (.dual 2 [(2, 0), (2, 11), (1, 126), (1, 128), (1, 677)])) (.dual 2 [(1, 0), (2, 11), (1, 77), (1, 128), (1, 641), (1, 642)])) (.dual 4 [(1, 0), (3, 7), (2, 42), (1, 65), (2, 567), (2, 642), (2, 676)]))))))))))
private theorem cert_M720_d360RRRRLL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 20, 24, 30, 36, 40, 48, 60, 90, 120, 144, 240, 360] [80, 16] (some 10) cert_M720_d360RRRRLL_c = true := by decide
private def cert_M720_d360RRRRLRL_c : IndexedCert := (.branch 48 (.branch 12 (.contra 16) (.branch 24 (.contra 25) (.branch 240 (.contra 49) (.branch 10 (.contra 141) (.branch 40 (.contra 184) (.branch 30 (.branch 20 (.contra 30) (.branch 120 (.contra 180) (.dual 2 [(2, 41), (1, 67), (1, 75), (2, 105), (2, 396), (1, 682)]))) (.branch 15 (.pack [396, 21, 66, 459, 42, 87]) (.dual 2 [(1, 0), (2, 41), (1, 67), (1, 78), (2, 336), (2, 473)])))))))) (.branch 15 (.branch 12 (.contra 15) (.branch 240 (.contra 19) (.branch 20 (.contra 21) (.branch 24 (.branch 40 (.contra 22) (.branch 8 (.contra 116) (.branch 120 (.contra 168) (.dual 8 [(3, 0), (8, 14), (6, 42), (3, 66), (5, 77), (4, 126), (4, 129), (2, 567), (2, 667)])))) (.branch 120 (.branch 40 (.contra 45) (.dual 2 [(1, 0), (2, 14), (2, 59), (1, 66), (1, 77), (2, 87), (2, 128)])) (.branch 36 (.branch 90 (.contra 42) (.branch 9 (.contra 128) (.dual 2 [(1, 4), (2, 9), (1, 75), (1, 77), (2, 667)]))) (.branch 10 (.pack [7, 14, 11, 65, 9]) (.dual 4 [(3, 4), (4, 66), (1, 97), (2, 105), (1, 117), (2, 469)])))))))) (.branch 240 (.branch 12 (.contra 149) (.branch 24 (.contra 175) (.branch 30 (.branch 20 (.contra 30) (.branch 10 (.contra 139) (.pack [178, 572, 254, 60, 4, 465]))) (.branch 120 (.pack [173, 45, 293, 60, 220, 328, 244]) (.dual 4 [(1, 0), (4, 2), (2, 11), (2, 42), (4, 62), (3, 97), (1, 240), (2, 244), (2, 465)]))))) (.branch 40 (.branch 24 (.contra 34) (.branch 120 (.contra 45) (.branch 12 (.branch 10 (.contra 13) (.branch 8 (.contra 113) (.dual 6 [(6, 3), (3, 18), (4, 39), (2, 42), (3, 73), (2, 125), (3, 274), (4, 469), (2, 528)]))) (.dual 2 [(2, 0), (1, 2), (2, 9), (1, 30), (2, 39), (1, 75), (2, 469)])))) (.branch 30 (.branch 20 (.contra 30) (.branch 120 (.branch 24 (.contra 32) (.dual 2 [(1, 0), (2, 13), (1, 42), (1, 59), (2, 75), (1, 95), (1, 220), (1, 238), (2, 464)])) (.branch 12 (.pack [13, 3, 274, 10, 12, 528]) (.dual 3 [(2, 0), (1, 5), (1, 11), (1, 42), (1, 63), (3, 75), (1, 105), (1, 129), (2, 493)])))) (.branch 12 (.branch 10 (.contra 13) (.branch 90 (.pack [42, 125, 3, 528, 10, 73]) (.dual 2 [(2, 3), (2, 10), (1, 12), (2, 73), (1, 220), (1, 446)]))) (.branch 90 (.branch 36 (.contra 42) (.dual 2 [(2, 0), (2, 2), (1, 11), (1, 59), (1, 109), (1, 129), (1, 567)])) (.dual 4 [(3, 0), (4, 2), (1, 5), (1, 63), (2, 109), (2, 129), (2, 220), (2, 493)]))))))))
private theorem cert_M720_d360RRRRLRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 20, 24, 30, 36, 40, 48, 90, 120, 144, 240, 360] [60, 16] (some 10) cert_M720_d360RRRRLRL_c = true := by decide
private def cert_M720_d360RRRRLRR_c : IndexedCert := (.branch 30 (.branch 120 (.branch 24 (.contra 32) (.branch 40 (.contra 36) (.branch 48 (.contra 180) (.branch 240 (.branch 15 (.contra 19) (.branch 10 (.contra 139) (.branch 20 (.contra 173) (.dual 2 [(1, 0), (1, 1), (1, 4), (2, 62), (1, 111), (1, 328), (2, 463)])))) (.branch 8 (.pack [95, 111, 14, 464, 238, 59, 2]) (.dual 2 [(1, 0), (1, 1), (1, 2), (1, 4), (2, 14), (1, 18), (2, 59), (2, 464)])))))) (.branch 48 (.branch 12 (.contra 16) (.branch 24 (.contra 25) (.branch 240 (.branch 15 (.contra 19) (.branch 40 (.contra 44) (.branch 10 (.contra 139) (.dual 2 [(1, 4), (1, 60), (1, 62), (2, 67), (1, 130), (1, 219), (1, 335), (1, 400), (1, 463)])))) (.branch 36 (.branch 144 (.contra 41) (.branch 9 (.contra 130) (.dual 4 [(2, 4), (1, 9), (3, 14), (4, 67), (2, 89), (1, 117), (2, 400), (4, 580)]))) (.dual 70 [(10, 2), (49, 4), (21, 9), (14, 11), (35, 14), (60, 67), (14, 105), (35, 117), (42, 233), (10, 276), (21, 400), (14, 468), (28, 479)]))))) (.branch 10 (.branch 15 (.contra 14) (.branch 240 (.contra 139) (.branch 24 (.branch 40 (.contra 145) (.branch 8 (.pack [5, 10, 90, 119, 63, 129, 202]) (.dual 2 [(1, 3), (1, 18), (2, 72), (1, 80), (2, 129), (2, 202)]))) (.dual 2 [(1, 3), (2, 9), (2, 11), (1, 18), (2, 72), (1, 80), (2, 493)])))) (.branch 20 (.branch 12 (.contra 18) (.branch 9 (.branch 36 (.contra 131) (.dual 4 [(4, 0), (4, 2), (2, 19), (3, 105), (1, 117), (1, 127), (4, 129), (2, 178), (1, 477)])) (.branch 8 (.branch 24 (.contra 119) (.dual 2 [(2, 4), (1, 19), (1, 39), (1, 60), (2, 69), (1, 117), (1, 673)])) (.dual 2 [(2, 4), (1, 19), (1, 22), (1, 39), (1, 60), (2, 69), (1, 567)])))) (.branch 360 (.branch 90 (.branch 9 (.branch 8 (.contra 105) (.branch 15 (.contra 127) (.branch 240 (.contra 463) (.pack [4, 39, 129, 1])))) (.branch 144 (.branch 240 (.contra 60) (.branch 12 (.contra 528) (.branch 24 (.contra 567) (.dual 4 [(3, 0), (1, 4), (1, 39), (3, 117), (1, 671), (1, 669), (1, 672)])))) (.dual 4 [(1, 0), (3, 1), (3, 4), (1, 10), (2, 19), (2, 117), (2, 178), (3, 202), (1, 671)]))) (.branch 240 (.pack [62, 178, 19, 4, 461, 1]) (.dual 6 [(3, 0), (3, 1), (1, 3), (2, 4), (2, 12), (2, 39), (2, 90), (4, 117), (4, 129), (2, 672)]))) (.branch 240 (.branch 15 (.contra 19) (.branch 40 (.contra 178) (.dual 1 [(1, 4), (1, 12), (1, 60), (1, 63)]))) (.branch 24 (.dual 2 [(1, 1), (2, 4), (1, 10), (1, 22), (1, 63), (1, 129), (1, 483), (1, 661)]) (.dual 3 [(2, 1), (3, 4), (1, 12), (2, 117), (1, 127), (1, 674)])))))))) (.branch 48 (.branch 12 (.contra 16) (.branch 24 (.contra 25) (.branch 240 (.branch 15 (.contra 19) (.branch 40 (.contra 44) (.dual 4 [(3, 0), (2, 2), (2, 11), (2, 60), (2, 62), (1, 67), (1, 78), (2, 108), (2, 130), (2, 173), (2, 219), (2, 328)]))) (.branch 36 (.branch 144 (.contra 41) (.branch 9 (.contra 130) (.dual 2 [(1, 0), (2, 9), (1, 67), (1, 78), (2, 364), (2, 580)]))) (.branch 4 (.branch 3 (.contra 67) (.branch 6 (.contra 78) (.dual 40 [(28, 2), (15, 9), (15, 11), (10, 59), (12, 87), (12, 115), (10, 233), (10, 318), (5, 458), (20, 468)]))) (.dual 8 [(7, 0), (4, 9), (4, 11), (4, 59), (1, 87), (2, 115), (1, 248), (1, 276), (5, 364), (4, 468)])))))) (.branch 24 (.branch 120 (.branch 20 (.contra 29) (.branch 8 (.pack [5, 10, 74, 129, 19, 63, 59, 9]) (.branch 360 (.branch 90 (.contra 59) (.dual 12 [(9, 0), (3, 1), (3, 3), (2, 19), (2, 22), (10, 39), (10, 62), (6, 74), (10, 120), (2, 126), (6, 358), (2, 493)])) (.branch 15 (.branch 240 (.contra 19) (.branch 40 (.contra 22) (.dual 4 [(3, 0), (1, 7), (1, 65), (2, 74), (2, 82), (4, 129), (2, 358)]))) (.dual 2 [(1, 0), (2, 12), (2, 60), (2, 74), (1, 104), (1, 247)]))))) (.branch 15 (.branch 240 (.contra 19) (.branch 40 (.contra 22) (.dual 2 [(1, 0), (2, 2), (1, 7), (2, 10), (1, 65), (2, 129), (2, 202)]))) (.branch 12 (.branch 8 (.contra 10) (.branch 9 (.pack [12, 129, 1, 122, 11, 360]) (.dual 4 [(1, 0), (1, 1), (3, 3), (2, 60), (2, 202), (2, 244), (4, 363), (2, 493)]))) (.dual 4 [(1, 0), (4, 2), (1, 5), (2, 11), (4, 39), (2, 60), (3, 63), (2, 101), (2, 129)])))) (.branch 240 (.branch 15 (.contra 19) (.branch 10 (.branch 6 (.contra 101) (.dual 1 [(1, 9), (1, 11), (1, 173), (1, 244), (1, 315), (1, 493)])) (.branch 20 (.branch 120 (.contra 173) (.dual 6 [(5, 0), (1, 1), (2, 2), (1, 3), (4, 12), (2, 39), (4, 60), (2, 62), (4, 89), (2, 105)])) (.dual 2 [(2, 0), (1, 12), (1, 39), (2, 60), (1, 122), (2, 328)])))) (.branch 40 (.branch 120 (.branch 20 (.branch 12 (.contra 157) (.dual 2 [(1, 0), (2, 59), (2, 89), (2, 136), (1, 262), (1, 301), (2, 480)])) (.branch 10 (.pack [136, 9, 84, 11, 39, 1]) (.branch 360 (.branch 36 (.contra 39) (.branch 90 (.contra 59) (.dual 1 [(1, 0), (1, 87), (1, 122)]))) (.branch 5 (.branch 6 (.contra 84) (.dual 2 [(1, 1), (1, 12), (1, 70), (1, 458), (1, 668)])) (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 458)]))))) (.branch 12 (.dual 2 [(1, 0), (1, 1), (1, 3), (2, 9), (2, 12), (2, 94), (2, 528)]) (.dual 9 [(8, 0), (8, 2), (1, 7), (4, 9), (4, 11), (6, 39), (3, 105), (1, 674), (1, 668), (1, 675)]))) (.branch 12 (.branch 3 (.branch 4 (.contra 1) (.dual 4 [(3, 0), (1, 7), (1, 11), (3, 12), (1, 65), (2, 70), (2, 73), (2, 115), (1, 493), (3, 528)])) (.dual 4 [(1, 2), (3, 3), (2, 11), (2, 12), (2, 87), (2, 115), (1, 250), (2, 493), (2, 528)])) (.branch 360 (.dual 4 [(3, 0), (3, 2), (1, 7), (2, 59), (1, 87), (2, 105), (1, 115), (3, 493), (1, 667)]) (.dual 2 [(2, 0), (1, 2), (2, 11), (1, 87), (1, 115)]))))))))
private theorem cert_M720_d360RRRRLRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 20, 24, 30, 36, 40, 48, 90, 120, 144, 240, 360] [16] (some 11) cert_M720_d360RRRRLRR_c = true := by decide
private def cert_M720_d360RRRRLR_c : IndexedCert := .branch 60 cert_M720_d360RRRRLRL_c cert_M720_d360RRRRLRR_c
private theorem cert_M720_d360RRRRLR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 20, 24, 30, 36, 40, 48, 60, 90, 120, 144, 240, 360] [16] (some 11) cert_M720_d360RRRRLR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 20, 24, 30, 36, 40, 48, 60, 90, 120, 144, 240, 360] [16] 11 60 cert_M720_d360RRRRLRL_c cert_M720_d360RRRRLRR_c
    (by decide) cert_M720_d360RRRRLRL_ok cert_M720_d360RRRRLRR_ok
private def cert_M720_d360RRRRL_c : IndexedCert := .branch 80 cert_M720_d360RRRRLL_c cert_M720_d360RRRRLR_c
private theorem cert_M720_d360RRRRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [16] (some 11) cert_M720_d360RRRRL_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [16] 11 80 cert_M720_d360RRRRLL_c cert_M720_d360RRRRLR_c
    (by decide) cert_M720_d360RRRRLL_ok cert_M720_d360RRRRLR_ok
private def cert_M720_d360RRRRRL_c : IndexedCert := (.branch 60 (.branch 12 (.contra 15) (.branch 20 (.contra 21) (.branch 24 (.branch 40 (.contra 22) (.branch 8 (.contra 116) (.branch 120 (.contra 168) (.branch 240 (.branch 48 (.contra 49) (.branch 80 (.contra 53) (.dual 2 [(1, 0), (2, 14), (1, 42), (1, 60), (1, 66), (1, 77), (2, 126), (1, 221)]))) (.branch 9 (.branch 360 (.contra 126) (.branch 36 (.contra 128) (.pack [66, 459, 11, 4]))) (.branch 10 (.pack [7, 14, 65, 42, 138]) (.dual 2 [(1, 4), (1, 38), (2, 42), (2, 66), (1, 86)]))))))) (.branch 120 (.branch 40 (.contra 45) (.branch 240 (.branch 48 (.contra 49) (.branch 80 (.contra 53) (.dual 2 [(1, 0), (2, 14), (1, 59), (1, 60), (1, 62), (1, 66), (1, 77), (2, 87), (2, 128)]))) (.dual 2 [(1, 0), (2, 14), (2, 51), (2, 59), (1, 66), (1, 77), (2, 87), (2, 128)]))) (.branch 240 (.branch 48 (.contra 49) (.branch 80 (.contra 53) (.dual 10 [(1, 0), (1, 7), (4, 42), (4, 60), (6, 62), (9, 65), (10, 75), (8, 97), (2, 105), (6, 128), (2, 455)]))) (.branch 10 (.branch 6 (.contra 7) (.branch 30 (.contra 14) (.dual 2 [(2, 9), (1, 11), (1, 41), (1, 42), (2, 65), (1, 289), (1, 643)]))) (.branch 36 (.branch 90 (.contra 42) (.branch 9 (.contra 128) (.pack [41, 39, 66, 4]))) (.branch 4 (.branch 3 (.contra 66) (.branch 6 (.contra 77) (.dual 2 [(1, 75), (1, 105), (1, 117), (1, 233), (1, 289), (1, 457)]))) (.dual 2 [(2, 0), (1, 117), (1, 127), (1, 233), (1, 429), (1, 643)]))))))))) (.branch 80 (.branch 240 (.branch 120 (.contra 57) (.branch 12 (.contra 147) (.branch 20 (.contra 164) (.branch 48 (.branch 30 (.contra 38) (.branch 40 (.contra 44) (.branch 10 (.contra 138) (.branch 24 (.contra 167) (.dual 2 [(2, 62), (2, 86), (1, 222), (2, 252), (1, 453), (1, 460)]))))) (.branch 24 (.branch 40 (.contra 22) (.branch 8 (.contra 419) (.dual 2 [(1, 0), (1, 14), (1, 60), (1, 62), (1, 65), (1, 126), (1, 222), (1, 283), (1, 291), (1, 453)]))) (.dual 4 [(1, 11), (3, 14), (4, 62), (1, 127), (2, 222), (4, 252), (4, 370), (2, 453)])))))) (.branch 30 (.branch 10 (.contra 14) (.branch 48 (.contra 38) (.branch 120 (.branch 24 (.contra 32) (.branch 40 (.contra 36) (.dual 2 [(2, 0), (2, 2), (1, 59), (2, 111), (1, 127), (2, 223), (1, 450)]))) (.branch 20 (.branch 12 (.contra 18) (.dual 2 [(2, 0), (2, 2), (1, 22), (1, 117), (1, 119), (2, 127), (2, 610)])) (.branch 24 (.branch 40 (.contra 22) (.branch 8 (.pack [10, 5, 90, 63, 127, 645]) (.dual 2 [(1, 1), (1, 3), (1, 4), (2, 126), (1, 659), (1, 662)]))) (.dual 2 [(1, 0), (1, 1), (1, 4), (1, 12), (2, 117), (1, 127), (1, 633), (1, 642)])))))) (.branch 120 (.branch 48 (.contra 51) (.branch 40 (.branch 24 (.contra 22) (.branch 10 (.contra 136) (.dual 2 [(2, 0), (1, 39), (1, 59), (2, 87), (2, 157), (1, 223), (1, 457), (1, 458)]))) (.branch 8 (.branch 5 (.contra 87) (.branch 20 (.contra 115) (.dual 2 [(2, 0), (1, 10), (1, 11), (1, 59), (1, 82), (1, 126), (2, 223)]))) (.dual 2 [(1, 0), (1, 2), (1, 7), (1, 12), (1, 29), (2, 59), (1, 65), (1, 74), (1, 223), (1, 449)])))) (.branch 48 (.branch 10 (.contra 138) (.branch 20 (.branch 12 (.contra 159) (.dual 2 [(2, 0), (2, 2), (1, 22), (1, 429), (1, 442), (2, 460), (2, 610)])) (.dual 24 [(24, 1), (2, 5), (3, 22), (18, 41), (22, 86), (12, 126), (6, 202), (6, 233), (2, 341), (21, 429), (12, 460)]))) (.branch 24 (.branch 40 (.contra 22) (.branch 12 (.branch 8 (.contra 10) (.dual 6 [(5, 0), (1, 1), (1, 3), (2, 11), (2, 12), (4, 82), (6, 94), (2, 126), (4, 202)])) (.dual 3 [(3, 2), (1, 5), (2, 7), (1, 11), (2, 63), (2, 126), (1, 202), (1, 659)]))) (.branch 12 (.branch 4 (.branch 3 (.contra 1) (.branch 6 (.contra 3) (.branch 10 (.contra 82) (.dual 1 [(1, 2), (1, 407), (1, 457)])))) (.dual 2 [(1, 0), (1, 7), (1, 65), (2, 94), (2, 407), (2, 457)])) (.branch 10 (.pack [7, 65, 9, 11, 2]) (.dual 2 [(2, 0), (2, 2), (1, 39), (1, 105), (1, 457)])))))))) (.branch 30 (.branch 10 (.contra 14) (.branch 120 (.branch 24 (.contra 32) (.branch 40 (.contra 36) (.branch 8 (.pack [95, 111, 87, 115, 238, 215, 127]) (.dual 4 [(1, 1), (4, 4), (2, 12), (1, 18), (2, 41), (2, 59), (2, 60), (3, 69), (2, 215), (2, 450)])))) (.branch 8 (.branch 40 (.contra 117) (.branch 24 (.pack [5, 90, 10, 119, 63, 167, 127]) (.branch 20 (.branch 12 (.contra 18) (.dual 4 [(4, 0), (4, 2), (2, 41), (2, 62), (3, 127), (1, 131), (2, 422), (1, 673)])) (.dual 2 [(2, 1), (2, 4), (1, 41), (1, 62), (2, 127), (1, 219)])))) (.branch 9 (.branch 90 (.contra 127) (.dual 8 [(8, 1), (8, 4), (2, 22), (2, 39), (1, 41), (4, 44), (6, 126), (5, 131), (4, 451), (3, 479)])) (.dual 8 [(4, 1), (8, 4), (4, 18), (7, 22), (1, 39), (2, 41), (4, 60), (4, 69), (1, 202), (4, 219), (2, 233)]))))) (.branch 40 (.branch 24 (.contra 22) (.branch 120 (.branch 10 (.contra 136) (.branch 20 (.branch 8 (.contra 115) (.pack [157, 262, 59, 84, 480, 44])) (.dual 2 [(1, 0), (1, 1), (1, 3), (1, 39), (1, 41), (1, 44), (1, 62), (2, 87), (2, 458)]))) (.branch 12 (.dual 4 [(2, 0), (2, 1), (2, 3), (4, 9), (1, 12), (1, 39), (2, 41), (2, 44), (2, 60), (4, 94), (3, 122)]) (.dual 6 [(6, 0), (6, 2), (4, 9), (2, 11), (3, 39), (3, 41), (3, 44), (2, 60), (1, 62), (2, 105)])))) (.branch 12 (.branch 24 (.branch 8 (.contra 10) (.dual 12 [(11, 0), (1, 1), (1, 3), (2, 11), (2, 12), (6, 29), (6, 41), (6, 60), (10, 82), (6, 94), (8, 126), (6, 167), (4, 202), (6, 358)])) (.branch 10 (.branch 6 (.contra 7) (.branch 4 (.contra 82) (.dual 4 [(2, 11), (2, 12), (2, 41), (2, 59), (2, 62), (4, 65), (1, 87), (3, 94), (2, 108), (1, 115)]))) (.dual 4 [(2, 0), (2, 1), (2, 3), (2, 12), (2, 41), (2, 59), (2, 60), (1, 87), (3, 94), (1, 115), (2, 445)]))) (.branch 8 (.branch 120 (.branch 5 (.contra 87) (.branch 20 (.contra 115) (.branch 360 (.branch 90 (.contra 59) (.dual 2 [(1, 0), (1, 5), (1, 41), (1, 62), (1, 63), (2, 120), (1, 219)])) (.dual 2 [(1, 0), (1, 5), (1, 11), (1, 41), (1, 60), (1, 63), (1, 108)])))) (.branch 24 (.branch 6 (.contra 5) (.dual 4 [(4, 2), (3, 11), (2, 41), (2, 62), (4, 63), (1, 108), (1, 126), (1, 167), (1, 202)])) (.dual 4 [(3, 0), (4, 2), (1, 7), (1, 11), (2, 41), (1, 60), (1, 65), (2, 105), (1, 121), (2, 219)]))) (.branch 10 (.branch 6 (.contra 7) (.dual 2 [(1, 2), (2, 11), (1, 29), (1, 41), (1, 62), (2, 65), (1, 74), (1, 219)])) (.dual 6 [(6, 0), (5, 2), (1, 29), (4, 41), (4, 59), (2, 60), (1, 74), (2, 126), (2, 167)]))))))))
private theorem cert_M720_d360RRRRRL_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [15] (some 11) cert_M720_d360RRRRRL_c = true := by decide
private def cert_M720_d360RRRRRR_c : IndexedCert := (.branch 120 (.branch 30 (.branch 24 (.contra 32) (.branch 40 (.contra 36) (.branch 80 (.branch 48 (.contra 38) (.branch 240 (.contra 57) (.branch 12 (.branch 20 (.contra 18) (.branch 8 (.contra 111) (.dual 2 [(2, 1), (2, 4), (1, 12), (2, 13), (2, 59), (1, 223), (1, 449)]))) (.dual 2 [(1, 0), (1, 2), (1, 11), (1, 30), (1, 59), (1, 75), (1, 95), (1, 120), (2, 223), (1, 238)])))) (.branch 12 (.pack [18, 111, 1, 13, 4, 215, 12, 59]) (.branch 8 (.branch 6 (.contra 95) (.dual 2 [(1, 2), (1, 41), (2, 59), (1, 75), (1, 109), (1, 121), (1, 131), (1, 215), (2, 238)])) (.dual 4 [(4, 0), (3, 2), (4, 11), (1, 30), (2, 41), (2, 62), (1, 75), (2, 215), (2, 220)])))))) (.branch 40 (.branch 60 (.contra 45) (.branch 20 (.branch 24 (.contra 29) (.branch 12 (.contra 157) (.dual 2 [(2, 0), (2, 2), (2, 9), (2, 51), (1, 59), (1, 60), (1, 62), (2, 480)]))) (.branch 240 (.branch 48 (.contra 44) (.branch 80 (.contra 57) (.dual 2 [(2, 0), (2, 9), (1, 12), (1, 39), (2, 60), (2, 74), (1, 122)]))) (.branch 5 (.branch 6 (.contra 84) (.dual 2 [(1, 9), (1, 12), (1, 51), (2, 59), (1, 70), (2, 74), (1, 124), (1, 223), (1, 270)])) (.branch 360 (.pack [39, 59, 51, 9, 122, 0]) (.dual 2 [(2, 0), (2, 10), (2, 11), (1, 41), (1, 51), (1, 223)])))))) (.branch 80 (.branch 48 (.contra 51) (.branch 240 (.contra 57) (.branch 360 (.branch 90 (.contra 59) (.dual 4 [(2, 0), (1, 2), (2, 3), (3, 29), (2, 70), (1, 74), (2, 109), (2, 120), (4, 223), (2, 446)])) (.dual 4 [(4, 0), (3, 2), (2, 10), (2, 11), (1, 29), (2, 42), (1, 74), (2, 109), (2, 223), (2, 449)])))) (.branch 360 (.branch 90 (.contra 59) (.branch 60 (.branch 36 (.contra 220) (.dual 2 [(2, 0), (1, 2), (1, 29), (2, 49), (1, 74), (2, 109), (2, 446)])) (.dual 2 [(2, 0), (2, 2), (2, 10), (1, 41), (1, 62), (2, 120), (1, 219)]))) (.branch 12 (.branch 60 (.branch 10 (.contra 13) (.dual 2 [(2, 1), (2, 29), (2, 42), (1, 49), (1, 124), (2, 248), (1, 447)])) (.dual 4 [(4, 1), (4, 10), (2, 11), (2, 12), (2, 41), (2, 60), (3, 250), (1, 323), (1, 539)])) (.branch 24 (.branch 20 (.contra 29) (.dual 2 [(1, 0), (1, 5), (2, 11), (1, 41), (1, 49), (1, 63), (2, 74), (1, 221)])) (.dual 4 [(4, 0), (4, 2), (2, 11), (3, 41), (1, 42), (1, 49), (1, 60), (2, 109)]))))))) (.branch 20 (.branch 30 (.branch 12 (.contra 18) (.branch 60 (.contra 30) (.branch 80 (.branch 48 (.contra 38) (.branch 240 (.contra 194) (.dual 2 [(2, 0), (2, 2), (1, 9), (1, 119), (2, 131), (1, 145), (2, 633)]))) (.branch 8 (.branch 24 (.contra 119) (.dual 8 [(8, 0), (8, 2), (6, 9), (2, 44), (2, 60), (2, 62), (1, 105), (2, 108), (3, 131), (4, 479), (5, 673)])) (.dual 6 [(6, 4), (1, 11), (2, 44), (1, 60), (2, 62), (6, 69), (5, 131), (4, 145), (1, 202), (3, 233), (1, 517)]))))) (.branch 12 (.branch 60 (.branch 10 (.contra 13) (.branch 48 (.branch 240 (.contra 49) (.branch 80 (.contra 159) (.dual 2 [(2, 3), (1, 10), (1, 34), (2, 41), (2, 73), (1, 113), (2, 125)]))) (.dual 4 [(4, 0), (4, 2), (2, 10), (1, 12), (2, 34), (1, 42), (2, 53), (2, 62), (2, 113), (3, 125), (2, 610)]))) (.branch 48 (.branch 80 (.contra 159) (.branch 8 (.branch 24 (.contra 10) (.dual 2 [(2, 1), (1, 9), (2, 12), (1, 44), (1, 108), (2, 233), (2, 250)])) (.branch 9 (.pack [12, 124, 1, 11, 44, 250]) (.dual 2 [(2, 3), (1, 41), (2, 44), (2, 73), (1, 202), (1, 233)])))) (.branch 5 (.branch 4 (.contra 2) (.branch 3 (.contra 73) (.dual 4 [(3, 10), (2, 11), (1, 12), (1, 39), (2, 60), (1, 89), (1, 122), (2, 133), (4, 250), (1, 363), (2, 610)]))) (.dual 10 [(5, 0), (5, 1), (5, 3), (2, 9), (8, 10), (4, 11), (2, 12), (6, 39), (6, 60), (2, 122), (4, 133), (2, 476), (2, 610)])))) (.branch 48 (.branch 80 (.branch 60 (.contra 200) (.branch 240 (.branch 40 (.contra 44) (.dual 6 [(1, 2), (3, 11), (3, 60), (3, 62), (4, 86), (3, 219), (5, 264), (1, 272), (2, 387), (6, 442), (3, 481)])) (.dual 2 [(2, 0), (2, 2), (1, 9), (2, 233), (1, 442), (2, 481), (1, 522)]))) (.branch 240 (.branch 40 (.contra 44) (.branch 60 (.contra 49) (.dual 2 [(1, 0), (2, 2), (1, 5), (2, 11), (1, 41), (1, 62), (1, 63), (1, 219)]))) (.dual 2772 [(2464, 0), (2772, 2), (308, 5), (1764, 9), (1008, 11), (792, 34), (231, 39), (1980, 41), (616, 42), (308, 63), (396, 105), (792, 233), (1386, 474)]))) (.branch 60 (.branch 40 (.branch 24 (.contra 34) (.dual 2 [(1, 0), (2, 2), (2, 11), (2, 39), (2, 53), (1, 97), (1, 240)])) (.dual 2 [(1, 0), (2, 2), (2, 42), (1, 53), (1, 62), (1, 103), (1, 246), (1, 474), (1, 476)])) (.dual 4 [(3, 0), (4, 2), (1, 5), (2, 9), (2, 11), (2, 39), (2, 62), (1, 63), (2, 222), (2, 476)]))))) (.branch 240 (.branch 60 (.branch 48 (.contra 49) (.branch 80 (.contra 53) (.branch 12 (.branch 10 (.contra 13) (.dual 2 [(2, 3), (1, 10), (1, 12), (1, 34), (1, 42), (2, 62), (1, 113), (1, 125), (2, 274)])) (.dual 3 [(2, 0), (1, 5), (1, 9), (1, 11), (1, 34), (1, 39), (2, 42), (2, 62), (1, 63), (3, 75), (1, 121)])))) (.branch 48 (.branch 40 (.contra 44) (.branch 144 (.pack [41, 60, 62, 121, 38, 3, 63]) (.branch 8 (.branch 10 (.contra 108) (.dual 3 [(2, 1), (1, 4), (2, 5), (1, 12), (2, 38), (1, 63), (2, 105), (1, 219), (1, 222)])) (.dual 2 [(2, 1), (1, 4), (2, 11), (1, 38), (1, 86), (2, 219)])))) (.branch 90 (.branch 144 (.contra 60) (.branch 8 (.dual 2 [(1, 0), (1, 1), (1, 4), (2, 9), (1, 10), (1, 90), (2, 105), (2, 222)]) (.dual 3 [(3, 1), (3, 4), (3, 11), (1, 39), (1, 202), (2, 205), (1, 222)]))) (.branch 40 (.dual 3 [(1, 0), (1, 1), (2, 4), (2, 9), (2, 12), (1, 39), (2, 62), (1, 63), (1, 121), (2, 205), (1, 283)]) (.dual 2 [(1, 0), (1, 5), (2, 12), (2, 62), (1, 63), (2, 283)]))))) (.branch 8 (.branch 24 (.branch 6 (.contra 5) (.branch 12 (.contra 10) (.dual 6 [(4, 9), (2, 34), (1, 38), (4, 41), (2, 42), (6, 63), (5, 90), (4, 105), (1, 341), (2, 644)]))) (.branch 12 (.branch 60 (.branch 10 (.contra 13) (.branch 40 (.contra 113) (.branch 90 (.branch 36 (.contra 42) (.pack [125, 3, 233, 274])) (.dual 2 [(2, 1), (2, 4), (1, 12), (1, 41), (1, 124)])))) (.branch 36 (.branch 9 (.contra 12) (.dual 1 [(1, 1), (1, 4), (1, 9), (1, 41), (1, 407)])) (.dual 2 [(2, 1), (2, 4), (2, 9), (1, 105), (1, 124), (1, 233)]))) (.branch 90 (.branch 36 (.branch 60 (.contra 42) (.dual 7 [(5, 0), (2, 4), (5, 9), (2, 38), (5, 41), (2, 72), (5, 105), (1, 633), (1, 642), (2, 655)])) (.dual 2 [(2, 0), (2, 9), (1, 38), (1, 75), (2, 105), (1, 289)])) (.dual 360 [(315, 0), (225, 9), (108, 38), (135, 39), (180, 41), (200, 75), (45, 86), (30, 289), (45, 641), (45, 639), (135, 644)])))) (.branch 12 (.branch 9 (.branch 36 (.contra 12) (.dual 2 [(2, 1), (2, 4), (1, 11), (1, 13), (2, 122), (2, 124), (1, 125)])) (.branch 4 (.branch 3 (.contra 1) (.branch 6 (.contra 3) (.dual 2 [(1, 38), (1, 42), (1, 75), (1, 233), (2, 317), (1, 642)]))) (.dual 440 [(275, 0), (80, 4), (275, 13), (165, 34), (132, 38), (110, 39), (220, 41), (80, 86), (110, 202), (165, 247), (220, 633)]))) (.branch 30 (.branch 5 (.branch 6 (.contra 4) (.dual 6 [(1, 11), (4, 38), (2, 39), (2, 41), (4, 72), (6, 75), (1, 145), (2, 202), (3, 483), (2, 638)])) (.dual 2772 [(2772, 0), (1764, 11), (1188, 34), (1386, 38), (792, 39), (1386, 41), (616, 42), (792, 145), (396, 633), (792, 646), (231, 644)])) (.dual 10 [(8, 0), (9, 11), (7, 34), (2, 39), (4, 41), (2, 86), (1, 233), (1, 247), (3, 289), (1, 641), (4, 642)])))))))
private theorem cert_M720_d360RRRRRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [] (some 12) cert_M720_d360RRRRRR_c = true := by decide
private def cert_M720_d360RRRRR_c : IndexedCert := .branch 15 cert_M720_d360RRRRRL_c cert_M720_d360RRRRRR_c
private theorem cert_M720_d360RRRRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [] (some 12) cert_M720_d360RRRRR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [] 12 15 cert_M720_d360RRRRRL_c cert_M720_d360RRRRRR_c
    (by decide) cert_M720_d360RRRRRL_ok cert_M720_d360RRRRRR_ok
private def cert_M720_d360RRRR_c : IndexedCert := .branch 16 cert_M720_d360RRRRL_c cert_M720_d360RRRRR_c
private theorem cert_M720_d360RRRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [] (some 12) cert_M720_d360RRRR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [] 12 16 cert_M720_d360RRRRL_c cert_M720_d360RRRRR_c
    (by decide) cert_M720_d360RRRRL_ok cert_M720_d360RRRRR_ok
private def cert_M720_d360RRR_c : IndexedCert := .branch 18 cert_M720_d360RRRL_c cert_M720_d360RRRR_c
private theorem cert_M720_d360RRR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [] (some 12) cert_M720_d360RRR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 48, 60, 80, 90, 120, 144, 240, 360] [] 12 18 cert_M720_d360RRRL_c cert_M720_d360RRRR_c
    (by decide) cert_M720_d360RRRL_ok cert_M720_d360RRRR_ok
private def cert_M720_d360RR_c : IndexedCert := .branch 45 cert_M720_d360RRL_c cert_M720_d360RRR_c
private theorem cert_M720_d360RR_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240, 360] [] (some 12) cert_M720_d360RR_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 80, 90, 120, 144, 240, 360] [] 12 45 cert_M720_d360RRL_c cert_M720_d360RRR_c
    (by decide) cert_M720_d360RRL_ok cert_M720_d360RRR_ok
private def cert_M720_d360R_c : IndexedCert := .branch 72 cert_M720_d360RL_c cert_M720_d360RR_c
private theorem cert_M720_d360R_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240, 360] [] (some 12) cert_M720_d360R_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 240, 360] [] 12 72 cert_M720_d360RL_c cert_M720_d360RR_c
    (by decide) cert_M720_d360RL_ok cert_M720_d360RR_ok
private def cert_M720_d360_c : IndexedCert := .branch 180 cert_M720_d360L_c cert_M720_d360R_c
private theorem cert_M720_d360_ok : checkIndexedCert rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 180, 240, 360] [] (some 12) cert_M720_d360_c = true :=
  checkIndexedCert_branch_intro rels720 [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 180, 240, 360] [] 12 180 cert_M720_d360L_c cert_M720_d360R_c
    (by decide) cert_M720_d360L_ok cert_M720_d360R_ok
theorem bound_M720_d360 (S : List Nat) (huff : UnitFractionFreeList S) (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 360) : S.length ≤ 12 := by
  have hpref : prefixDivs divs720 360 = [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 180, 240, 360] := by decide
  rw [hpref] at hsub
  have h1 := length_le_countP_of_subset S [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 180, 240, 360] hnd hsub
  have h2 := checkIndexedCert_sound 720 rels720 S rels720_valid huff cert_M720_d360_c [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 180, 240, 360] [] (some 12) (by decide) (by simp) cert_M720_d360_ok
  exact Nat.le_trans h1 h2

theorem bound_M720_d8 (S : List Nat) (huff : UnitFractionFreeList S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 8) : S.length ≤ 6 := by
  have hstep : ∀ y ∈ prefixDivs divs720 8, y ∈ prefixDivs divs720 6 ∨ y = 8 := by decide
  exact bound_add_one S (prefixDivs divs720 6) 8 5 huff hnd (fun y hy => hstep y (hsub y hy)) bound_M720_d6

theorem bound_M720_d9 (S : List Nat) (huff : UnitFractionFreeList S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 9) : S.length ≤ 7 := by
  have hstep : ∀ y ∈ prefixDivs divs720 9, y ∈ prefixDivs divs720 8 ∨ y = 9 := by decide
  exact bound_add_one S (prefixDivs divs720 8) 9 6 huff hnd (fun y hy => hstep y (hsub y hy)) bound_M720_d8

theorem bound_M720_d16 (S : List Nat) (huff : UnitFractionFreeList S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 16) : S.length ≤ 9 := by
  have hstep : ∀ y ∈ prefixDivs divs720 16, y ∈ prefixDivs divs720 15 ∨ y = 16 := by decide
  exact bound_add_one S (prefixDivs divs720 15) 16 8 huff hnd (fun y hy => hstep y (hsub y hy)) bound_M720_d15

theorem bound_M720_d720 (S : List Nat) (huff : UnitFractionFreeList S)
    (hnd : S.Nodup) (hsub : ∀ x ∈ S, x ∈ prefixDivs divs720 720) : S.length ≤ 13 := by
  have hstep : ∀ y ∈ prefixDivs divs720 720, y ∈ prefixDivs divs720 360 ∨ y = 720 := by decide
  exact bound_add_one S (prefixDivs divs720 360) 720 12 huff hnd (fun y hy => hstep y (hsub y hy)) bound_M720_d360

/-! ## Section 9: Bridge from Predicate `UnitFractionFree` to List `UnitFractionFreeList` -/

theorem unitFractionFreeList_of_fn {A : Nat → Bool} (huff : UnitFractionFree A)
    (b : Nat) (hb : 1 ≤ b) (S : List Nat)
    (hpos : ∀ x ∈ S, 1 ≤ x)
    (hmem : ∀ x ∈ S, A (b * x) = true) :
    UnitFractionFreeList S := by
  have huff_b : UnitFractionFree (fun d => A (b * d)) := unitFractionFree_scale huff b hb
  refine ⟨fun x hx => hpos x hx, ?_⟩
  intro a ha_mem bs hnd hlen hbs_mem hanot ha_pos hbs_pos
  exact huff_b a (hpos a ha_mem) (hmem a ha_mem) bs hnd hlen
    (fun x hx => ⟨hpos x (hbs_mem x hx), hmem x (hbs_mem x hx)⟩) hanot hbs_pos

/-! ## Section 10: End-to-End Asymptotic Upper Density for M = 720 (`77 / 93 < 5 / 6`) -/

def prof720 : List (Nat × Nat) :=
  [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (8, 1), (9, 1), (10, 1), (16, 1), (18, 1), (36, 1), (72, 1), (720, 1)]

def base720_1 (n : Nat) : Bool :=
  decide (vp 2 (by omega) n % 5 = 0 ∧ n % 3 ≠ 0 ∧ n % 5 ≠ 0)

def base720_2 (n : Nat) : Bool :=
  decide (vp 2 (by omega) n % 5 = 0 ∧ vp 3 (by omega) n % 3 = 0 ∧ n % 5 ≠ 0)

def base720_3 (n : Nat) : Bool :=
  decide (vp 2 (by omega) n % 5 = 0 ∧ vp 3 (by omega) n % 3 = 0 ∧ vp 5 (by omega) n % 2 = 0)

theorem base720_1_recurrence (X : Nat) :
    countUpTo base720_1 X = coprimeCount 60 X + countUpTo base720_1 (X / 32) := by
  unfold coprimeCount
  apply countUpTo_recurrence_of_mul_split (coprimePred 60) base720_1 32 (by omega)
  · intro n hn
    unfold base720_1
    simp only [decide_eq_true_eq, coprime60_iff]
    constructor
    · intro ⟨hv2, hm3, hm5⟩
      by_cases h32 : n % 32 = 0
      · right
        have hdvd32 : 32 ∣ n := Nat.dvd_of_mod_eq_zero h32
        have heq : 2 ^ 5 * (n / 32) = n := Nat.mul_div_cancel' hdvd32
        have hdiv_pos : 0 < n / 32 := by omega
        have hv : vp 2 (by omega) n = 5 + vp 2 (by omega) (n / 32) := by
          conv => lhs; rw [← heq]
          exact vp_mul_pow_self 2 (by omega) 5 (n / 32) hdiv_pos
        refine ⟨h32, by omega, ?_, ?_⟩
        · intro h3
          have : 3 ∣ 32 * (n / 32) := Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero h3) 32
          rw [Nat.mul_div_cancel' hdvd32] at this
          exact hm3 (Nat.mod_eq_zero_of_dvd this)
        · intro h5
          have : 5 ∣ 32 * (n / 32) := Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero h5) 32
          rw [Nat.mul_div_cancel' hdvd32] at this
          exact hm5 (Nat.mod_eq_zero_of_dvd this)
      · left
        refine ⟨⟨?_, hm3, hm5⟩, h32⟩
        intro h2
        have hv_pos : 1 ≤ vp 2 (by omega) n := by
          rw [vp_of_mod_eq_zero 2 (by omega) hn h2]; omega
        have hv_ge5 : 5 ≤ vp 2 (by omega) n := by omega
        exact h32 (Nat.mod_eq_zero_of_dvd (pow_le_vp_dvd 2 (by omega) hn hv_ge5))
    · intro h
      rcases h with ⟨⟨hm2, hm3, hm5⟩, _⟩ | ⟨h32, hv2', hm3', hm5'⟩
      · exact ⟨by rw [vp_of_mod_ne_zero 2 (by omega) hm2], hm3, hm5⟩
      · have hdvd32 : 32 ∣ n := Nat.dvd_of_mod_eq_zero h32
        have heq : 2 ^ 5 * (n / 32) = n := Nat.mul_div_cancel' hdvd32
        have hdiv_pos : 0 < n / 32 := by omega
        have hv : vp 2 (by omega) n = 5 + vp 2 (by omega) (n / 32) := by
          conv => lhs; rw [← heq]
          exact vp_mul_pow_self 2 (by omega) 5 (n / 32) hdiv_pos
        refine ⟨by omega, ?_, ?_⟩
        · intro h3
          have : (32 * (n / 32)) % 3 = 0 := by rw [Nat.mul_div_cancel' hdvd32]; exact h3
          omega
        · intro h5
          have : (32 * (n / 32)) % 5 = 0 := by rw [Nat.mul_div_cancel' hdvd32]; exact h5
          omega
  · intro n _ hcop
    rw [coprime60_iff] at hcop
    omega

theorem base720_2_recurrence (X : Nat) :
    countUpTo base720_2 X = countUpTo base720_1 X + countUpTo base720_2 (X / 27) := by
  apply countUpTo_recurrence_of_mul_split base720_1 base720_2 27 (by omega)
  · intro n hn
    unfold base720_2 base720_1
    simp only [decide_eq_true_eq]
    constructor
    · intro ⟨hv2, hv3, hm5⟩
      by_cases h27 : n % 27 = 0
      · right
        have hdvd27 : 27 ∣ n := Nat.dvd_of_mod_eq_zero h27
        have heq : 3 ^ 3 * (n / 27) = n := Nat.mul_div_cancel' hdvd27
        have hdiv_pos : 0 < n / 27 := by omega
        have hv2' : vp 2 (by omega) n = vp 2 (by omega) (n / 27) := by
          conv => lhs; rw [← heq]
          exact vp_mul_coprime_factor 2 27 (by omega) (by omega) (fun m => by omega) (n / 27)
        have hv3' : vp 3 (by omega) n = 3 + vp 3 (by omega) (n / 27) := by
          conv => lhs; rw [← heq]
          exact vp_mul_pow_self 3 (by omega) 3 (n / 27) hdiv_pos
        refine ⟨h27, by omega, by omega, ?_⟩
        intro h5
        have : 5 ∣ 27 * (n / 27) := Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero h5) 27
        rw [Nat.mul_div_cancel' hdvd27] at this
        exact hm5 (Nat.mod_eq_zero_of_dvd this)
      · left
        have hm3 : n % 3 ≠ 0 := by
          intro h3
          have hv_pos : 1 ≤ vp 3 (by omega) n := by
            rw [vp_of_mod_eq_zero 3 (by omega) hn h3]; omega
          have hv_ge3 : 3 ≤ vp 3 (by omega) n := by omega
          exact h27 (Nat.mod_eq_zero_of_dvd (pow_le_vp_dvd 3 (by omega) hn hv_ge3))
        exact ⟨⟨hv2, hm3, hm5⟩, h27⟩
    · intro h
      rcases h with ⟨⟨hv2, hm3, hm5⟩, _⟩ | ⟨h27, hv2', hv3', hm5'⟩
      · exact ⟨hv2, by rw [vp_of_mod_ne_zero 3 (by omega) hm3], hm5⟩
      · have hdvd27 : 27 ∣ n := Nat.dvd_of_mod_eq_zero h27
        have heq : 3 ^ 3 * (n / 27) = n := Nat.mul_div_cancel' hdvd27
        have hdiv_pos : 0 < n / 27 := by omega
        have hv2 : vp 2 (by omega) n = vp 2 (by omega) (n / 27) := by
          conv => lhs; rw [← heq]
          exact vp_mul_coprime_factor 2 27 (by omega) (by omega) (fun m => by omega) (n / 27)
        have hv3 : vp 3 (by omega) n = 3 + vp 3 (by omega) (n / 27) := by
          conv => lhs; rw [← heq]
          exact vp_mul_pow_self 3 (by omega) 3 (n / 27) hdiv_pos
        refine ⟨by omega, by omega, ?_⟩
        intro h5
        have : (27 * (n / 27)) % 5 = 0 := by rw [Nat.mul_div_cancel' hdvd27]; exact h5
        omega
  · intro n _ h1
    unfold base720_1 at h1
    simp only [decide_eq_true_eq] at h1
    omega

theorem base720_3_recurrence (X : Nat) :
    countUpTo base720_3 X = countUpTo base720_2 X + countUpTo base720_3 (X / 25) := by
  apply countUpTo_recurrence_of_mul_split base720_2 base720_3 25 (by omega)
  · intro n hn
    unfold base720_3 base720_2
    simp only [decide_eq_true_eq]
    constructor
    · intro ⟨hv2, hv3, hv5⟩
      by_cases h25 : n % 25 = 0
      · right
        have hdvd25 : 25 ∣ n := Nat.dvd_of_mod_eq_zero h25
        have heq : 5 ^ 2 * (n / 25) = n := Nat.mul_div_cancel' hdvd25
        have hdiv_pos : 0 < n / 25 := by omega
        have hv2' : vp 2 (by omega) n = vp 2 (by omega) (n / 25) := by
          conv => lhs; rw [← heq]
          exact vp_mul_coprime_factor 2 25 (by omega) (by omega) (fun m => by omega) (n / 25)
        have hv3' : vp 3 (by omega) n = vp 3 (by omega) (n / 25) := by
          conv => lhs; rw [← heq]
          exact vp_mul_coprime_factor 3 25 (by omega) (by omega) (fun m => by omega) (n / 25)
        have hv5' : vp 5 (by omega) n = 2 + vp 5 (by omega) (n / 25) := by
          conv => lhs; rw [← heq]
          exact vp_mul_pow_self 5 (by omega) 2 (n / 25) hdiv_pos
        exact ⟨h25, by omega, by omega, by omega⟩
      · left
        have hm5 : n % 5 ≠ 0 := by
          intro h5
          have hv_pos : 1 ≤ vp 5 (by omega) n := by
            rw [vp_of_mod_eq_zero 5 (by omega) hn h5]; omega
          have hv_ge2 : 2 ≤ vp 5 (by omega) n := by omega
          exact h25 (Nat.mod_eq_zero_of_dvd (pow_le_vp_dvd 5 (by omega) hn hv_ge2))
        exact ⟨⟨hv2, hv3, hm5⟩, h25⟩
    · intro h
      rcases h with ⟨⟨hv2, hv3, hm5⟩, _⟩ | ⟨h25, hv2', hv3', hv5'⟩
      · exact ⟨hv2, hv3, by rw [vp_of_mod_ne_zero 5 (by omega) hm5]⟩
      · have hdvd25 : 25 ∣ n := Nat.dvd_of_mod_eq_zero h25
        have heq : 5 ^ 2 * (n / 25) = n := Nat.mul_div_cancel' hdvd25
        have hdiv_pos : 0 < n / 25 := by omega
        have hv2 : vp 2 (by omega) n = vp 2 (by omega) (n / 25) := by
          conv => lhs; rw [← heq]
          exact vp_mul_coprime_factor 2 25 (by omega) (by omega) (fun m => by omega) (n / 25)
        have hv3 : vp 3 (by omega) n = vp 3 (by omega) (n / 25) := by
          conv => lhs; rw [← heq]
          exact vp_mul_coprime_factor 3 25 (by omega) (by omega) (fun m => by omega) (n / 25)
        have hv5 : vp 5 (by omega) n = 2 + vp 5 (by omega) (n / 25) := by
          conv => lhs; rw [← heq]
          exact vp_mul_pow_self 5 (by omega) 2 (n / 25) hdiv_pos
        exact ⟨by omega, by omega, by omega⟩
  · intro n _ h2
    unfold base720_2 at h2
    simp only [decide_eq_true_eq] at h2
    omega

theorem countUpTo_base720_3_bound (X : Nat) :
    403 * countUpTo base720_3 X ≤ 120 * X + 6448 * (logSteps 2 (by omega) X) ^ 3 := by
  have htot60 : totient 60 = 16 := by decide
  have hB0 : ∀ Y, 0 < Y → 15 * coprimeCount 60 Y ≤ 4 * Y + 240 := by
    intro Y _
    have h := coprime_count_linear_bound 60 Y (by omega)
    rw [htot60] at h
    omega
  have hB1 : ∀ Y, 0 < Y → 465 * countUpTo base720_1 Y ≤ 128 * Y + 7440 * logSteps 2 (by omega) Y := by
    intro Y _
    have h := geometric_recurrence_bound (coprimeCount 60) (countUpTo base720_1)
      (fun _ => 240) 4 15 32 (by omega) rfl (fun Z _ => base720_1_recurrence Z) hB0
      (fun _ _ _ => Nat.le_refl 240) Y
    have hl := logSteps_le_logSteps_two 32 (by omega) Y
    have hmul : 7440 * logSteps 32 (by omega) Y ≤ 7440 * logSteps 2 (by omega) Y :=
      Nat.mul_le_mul_left 7440 hl
    grind
  have hB2 : ∀ Y, 0 < Y → 2015 * countUpTo base720_2 Y ≤ 576 * Y + 32240 * (logSteps 2 (by omega) Y) ^ 2 := by
    intro Y _
    have h := geometric_recurrence_bound (countUpTo base720_1) (countUpTo base720_2)
      (fun Z => 7440 * logSteps 2 (by omega) Z) 128 465 27 (by omega) rfl
      (fun Z _ => base720_2_recurrence Z) hB1
      (fun X1 X2 hle => Nat.mul_le_mul_left 7440 (logSteps_mono 2 (by omega) X1 X2 hle)) Y
    have hl := logSteps_le_logSteps_two 27 (by omega) Y
    have hmul : (26 * (7440 * logSteps 2 (by omega) Y)) * logSteps 27 (by omega) Y ≤
        193440 * (logSteps 2 (by omega) Y) ^ 2 := by
      rw [Nat.pow_two]
      calc (26 * (7440 * logSteps 2 (by omega) Y)) * logSteps 27 (by omega) Y
          ≤ (26 * (7440 * logSteps 2 (by omega) Y)) * logSteps 2 (by omega) Y :=
            Nat.mul_le_mul_left _ hl
        _ = 193440 * (logSteps 2 (by omega) Y * logSteps 2 (by omega) Y) := by grind
    -- 465 * 26 = 12090 = 6 * 2015; 128 * 27 = 3456 = 6 * 576; 193440 = 6 * 32240
    have h12090 : 12090 * countUpTo base720_2 Y ≤ 3456 * Y + 193440 * (logSteps 2 (by omega) Y) ^ 2 := by
      calc 12090 * countUpTo base720_2 Y
          = 465 * (27 - 1) * countUpTo base720_2 Y := rfl
        _ ≤ 128 * 27 * Y + (27 - 1) * (7440 * logSteps 2 (by omega) Y) * logSteps 27 (by omega) Y := h
        _ ≤ 3456 * Y + 193440 * (logSteps 2 (by omega) Y) ^ 2 := Nat.add_le_add_left hmul _
    omega
  have hB3 := geometric_recurrence_bound (countUpTo base720_2) (countUpTo base720_3)
    (fun Z => 32240 * (logSteps 2 (by omega) Z) ^ 2) 576 2015 25 (by omega) rfl
    (fun Z _ => base720_3_recurrence Z) hB2
    (fun X1 X2 hle => Nat.mul_le_mul_left 32240
      (Nat.pow_le_pow_left (logSteps_mono 2 (by omega) X1 X2 hle) 2)) X
  have hl := logSteps_le_logSteps_two 25 (by omega) X
  have hmul : (24 * (32240 * (logSteps 2 (by omega) X) ^ 2)) * logSteps 25 (by omega) X ≤
      773760 * (logSteps 2 (by omega) X) ^ 3 := by
    have hpow3 : (logSteps 2 (by omega) X) ^ 3 = (logSteps 2 (by omega) X) ^ 2 * logSteps 2 (by omega) X := by
      rw [Nat.pow_succ]
    rw [hpow3]
    calc (24 * (32240 * (logSteps 2 (by omega) X) ^ 2)) * logSteps 25 (by omega) X
        ≤ (24 * (32240 * (logSteps 2 (by omega) X) ^ 2)) * logSteps 2 (by omega) X :=
          Nat.mul_le_mul_left _ hl
      _ = 773760 * ((logSteps 2 (by omega) X) ^ 2 * logSteps 2 (by omega) X) := by grind
  -- 2015 * 24 = 48360 = 120 * 403; 576 * 25 = 14400 = 120 * 120; 773760 = 120 * 6448
  have h48360 : 48360 * countUpTo base720_3 X ≤ 14400 * X + 773760 * (logSteps 2 (by omega) X) ^ 3 := by
    calc 48360 * countUpTo base720_3 X
        = 2015 * (25 - 1) * countUpTo base720_3 X := rfl
      _ ≤ 576 * 25 * X + (25 - 1) * (32240 * (logSteps 2 (by omega) X) ^ 2) * logSteps 25 (by omega) X := hB3
      _ ≤ 14400 * X + 773760 * (logSteps 2 (by omega) X) ^ 3 := Nat.add_le_add_left hmul _
  omega

theorem decomp_M720 (n : Nat) (hn : 1 ≤ n) :
    ∃ b d, 1 ≤ b ∧ base720_3 b = true ∧ d ∈ divs720 ∧ n = b * d := by
  let r2 := vp 2 (by omega) n % 5
  let r3 := vp 3 (by omega) n % 3
  let r5 := vp 5 (by omega) n % 2
  let d := 2 ^ r2 * 3 ^ r3 * 5 ^ r5
  have hr2_le : r2 ≤ vp 2 (by omega) n := Nat.mod_le _ _
  have hr3_le : r3 ≤ vp 3 (by omega) n := Nat.mod_le _ _
  have hr5_le : r5 ≤ vp 5 (by omega) n := Nat.mod_le _ _
  have hdvd2 : 2 ^ r2 ∣ n := pow_le_vp_dvd 2 (by omega) hn hr2_le
  have hdvd3 : 3 ^ r3 ∣ n := pow_le_vp_dvd 3 (by omega) hn hr3_le
  have hdvd5 : 5 ^ r5 ∣ n := pow_le_vp_dvd 5 (by omega) hn hr5_le
  have hcop23 : Nat.Coprime (2 ^ r2) (3 ^ r3) := Nat.Coprime.pow r2 r3 (by decide)
  have hdvd23 : 2 ^ r2 * 3 ^ r3 ∣ n := hcop23.mul_dvd_of_dvd_of_dvd hdvd2 hdvd3
  have hcop25 : Nat.Coprime (2 ^ r2) (5 ^ r5) := Nat.Coprime.pow r2 r5 (by decide)
  have hcop35 : Nat.Coprime (3 ^ r3) (5 ^ r5) := Nat.Coprime.pow r3 r5 (by decide)
  have hcop235 : Nat.Coprime (2 ^ r2 * 3 ^ r3) (5 ^ r5) := hcop25.mul_left hcop35
  have hd_dvd : d ∣ n := hcop235.mul_dvd_of_dvd_of_dvd hdvd23 hdvd5
  let b := n / d
  have hd_pos : 0 < d := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  have hbd : b * d = n := Nat.div_mul_cancel hd_dvd
  have hb_pos : 1 ≤ b := by
    cases Nat.eq_zero_or_pos b with
    | inl h0 => rw [h0, Nat.zero_mul] at hbd; omega
    | inr h => exact h
  have hr2_lt : r2 < 5 := Nat.mod_lt _ (by omega)
  have hr3_lt : r3 < 3 := Nat.mod_lt _ (by omega)
  have hr5_lt : r5 < 2 := Nat.mod_lt _ (by omega)
  have hd_mem : d ∈ divs720 := by
    change 2 ^ r2 * 3 ^ r3 * 5 ^ r5 ∈ divs720
    have hdec : ∀ (a : Fin 5) (c : Fin 3) (e : Fin 2), 2 ^ a.val * 3 ^ c.val * 5 ^ e.val ∈ divs720 := by decide
    exact hdec ⟨r2, hr2_lt⟩ ⟨r3, hr3_lt⟩ ⟨r5, hr5_lt⟩
  have hv2_n : vp 2 (by omega) n = r2 + vp 2 (by omega) b := by
    have h1 : n = 2 ^ r2 * (3 ^ r3 * 5 ^ r5 * b) := by
      calc n = b * (2 ^ r2 * 3 ^ r3 * 5 ^ r5) := hbd.symm
        _ = 2 ^ r2 * (3 ^ r3 * 5 ^ r5 * b) := by grind
    have hcop : ∀ m, (3 ^ r3 * 5 ^ r5 * m) % 2 = 0 ↔ m % 2 = 0 := by
      intro m
      have hmod : (3 ^ r3 * 5 ^ r5) % 2 = 1 := by
        have hdec : ∀ (c : Fin 3) (e : Fin 2), (3 ^ c.val * 5 ^ e.val) % 2 = 1 := by decide
        exact hdec ⟨r3, hr3_lt⟩ ⟨r5, hr5_lt⟩
      rw [Nat.mul_mod, hmod]
      omega
    have hpos35 : 0 < 3 ^ r3 * 5 ^ r5 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    rw [h1, vp_mul_pow_self 2 (by omega) r2 (3 ^ r3 * 5 ^ r5 * b) (Nat.mul_pos hpos35 hb_pos),
        vp_mul_coprime_factor 2 (3 ^ r3 * 5 ^ r5) (by omega) hpos35 hcop b]
  have hv3_n : vp 3 (by omega) n = r3 + vp 3 (by omega) b := by
    have h1 : n = 3 ^ r3 * (2 ^ r2 * 5 ^ r5 * b) := by
      calc n = b * (2 ^ r2 * 3 ^ r3 * 5 ^ r5) := hbd.symm
        _ = 3 ^ r3 * (2 ^ r2 * 5 ^ r5 * b) := by grind
    have hcop : ∀ m, (2 ^ r2 * 5 ^ r5 * m) % 3 = 0 ↔ m % 3 = 0 := by
      intro m
      have hmod : (2 ^ r2 * 5 ^ r5) % 3 ≠ 0 := by
        have hdec : ∀ (a : Fin 5) (e : Fin 2), (2 ^ a.val * 5 ^ e.val) % 3 ≠ 0 := by decide
        exact hdec ⟨r2, hr2_lt⟩ ⟨r5, hr5_lt⟩
      rw [Nat.mul_mod]
      have hm : m % 3 < 3 := Nat.mod_lt m (by omega)
      have hk : (2 ^ r2 * 5 ^ r5) % 3 < 3 := Nat.mod_lt _ (by omega)
      have hdec3 : ∀ (k r : Fin 3), k.val ≠ 0 → ((k.val * r.val) % 3 = 0 ↔ r.val = 0) := by decide
      exact hdec3 ⟨(2 ^ r2 * 5 ^ r5) % 3, hk⟩ ⟨m % 3, hm⟩ hmod
    have hpos25 : 0 < 2 ^ r2 * 5 ^ r5 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    rw [h1, vp_mul_pow_self 3 (by omega) r3 (2 ^ r2 * 5 ^ r5 * b) (Nat.mul_pos hpos25 hb_pos),
        vp_mul_coprime_factor 3 (2 ^ r2 * 5 ^ r5) (by omega) hpos25 hcop b]
  have hv5_n : vp 5 (by omega) n = r5 + vp 5 (by omega) b := by
    have h1 : n = 5 ^ r5 * (2 ^ r2 * 3 ^ r3 * b) := by
      calc n = b * (2 ^ r2 * 3 ^ r3 * 5 ^ r5) := hbd.symm
        _ = 5 ^ r5 * (2 ^ r2 * 3 ^ r3 * b) := by grind
    have hcop : ∀ m, (2 ^ r2 * 3 ^ r3 * m) % 5 = 0 ↔ m % 5 = 0 := by
      intro m
      have hmod : (2 ^ r2 * 3 ^ r3) % 5 ≠ 0 := by
        have hdec : ∀ (a : Fin 5) (c : Fin 3), (2 ^ a.val * 3 ^ c.val) % 5 ≠ 0 := by decide
        exact hdec ⟨r2, hr2_lt⟩ ⟨r3, hr3_lt⟩
      rw [Nat.mul_mod]
      have hm : m % 5 < 5 := Nat.mod_lt m (by omega)
      have hk : (2 ^ r2 * 3 ^ r3) % 5 < 5 := Nat.mod_lt _ (by omega)
      have hdec5 : ∀ (k r : Fin 5), k.val ≠ 0 → ((k.val * r.val) % 5 = 0 ↔ r.val = 0) := by decide
      exact hdec5 ⟨(2 ^ r2 * 3 ^ r3) % 5, hk⟩ ⟨m % 5, hm⟩ hmod
    have hpos23 : 0 < 2 ^ r2 * 3 ^ r3 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    rw [h1, vp_mul_pow_self 5 (by omega) r5 (2 ^ r2 * 3 ^ r3 * b) (Nat.mul_pos hpos23 hb_pos),
        vp_mul_coprime_factor 5 (2 ^ r2 * 3 ^ r3) (by omega) hpos23 hcop b]
  refine ⟨b, d, hb_pos, ?_, hd_mem, hbd.symm⟩
  unfold base720_3
  simp only [decide_eq_true_eq]
  have hr2_def : r2 = vp 2 (by omega) n % 5 := rfl
  have hr3_def : r3 = vp 3 (by omega) n % 3 := rfl
  have hr5_def : r5 = vp 5 (by omega) n % 2 := rfl
  omega

theorem fiber_subset_prefix720 (A : Nat → Bool) (N b d_hi d_next : Nat)
    (_hb : 1 ≤ b) (hnot : ¬ (b * d_next ≤ N))
    (hstep : ∀ d ∈ divs720, d < d_next → d ≤ d_hi) :
    ∀ x ∈ divs720.filter (fun d => decide (b * d ≤ N) && A (b * d)),
      x ∈ prefixDivs divs720 d_hi := by
  intro x hx
  rw [List.mem_filter] at hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
  have hlt : x < d_next := by
    by_cases hge : d_next ≤ x
    · have : b * d_next ≤ b * x := Nat.mul_le_mul_left b hge
      omega
    · omega
  unfold prefixDivs
  rw [List.mem_filter]
  exact ⟨hx.1, decide_eq_true_eq.mpr (hstep x hx.1 hlt)⟩

theorem fiber_profile_M720 (A : Nat → Bool) (huff : UnitFractionFree A)
    (N b : Nat) (hb : 1 ≤ b) :
    fiberCount A divs720 N b ≤ telescopicEval prof720 N b := by
  let S := divs720.filter (fun d => decide (b * d ≤ N) && A (b * d))
  have hndS : S.Nodup := nodup_filter _ divs720 (by decide)
  have hposS : ∀ x ∈ S, 1 ≤ x := by
    intro x hx
    have hxD : x ∈ divs720 := (List.mem_filter.mp hx).1
    have hdec : ∀ d ∈ divs720, 1 ≤ d := by decide
    exact hdec x hxD
  have hmemS : ∀ x ∈ S, A (b * x) = true := by
    intro x hx
    have h := (List.mem_filter.mp hx).2
    simp only [Bool.and_eq_true] at h
    exact h.2
  have huffS : UnitFractionFreeList S := unitFractionFreeList_of_fn huff b hb S hposS hmemS
  have hS_sub_720 : ∀ x ∈ S, x ∈ prefixDivs divs720 720 := by
    intro x hx
    have hxD : x ∈ divs720 := (List.mem_filter.mp hx).1
    have hdec : ∀ d ∈ divs720, d ∈ prefixDivs divs720 720 := by decide
    exact hdec x hxD
  have hlen_prefix : ∀ d_hi : Nat, (∀ x ∈ S, x ∈ prefixDivs divs720 d_hi) →
      S.length ≤ (prefixDivs divs720 d_hi).length :=
    fun d_hi hsub => count_missing_ge_of_nodup_subset S (prefixDivs divs720 d_hi) hndS hsub
  change S.length ≤ telescopicEval prof720 N b
  by_cases h720 : b * 720 ≤ N
  · have ht : 13 ≤ telescopicEval prof720 N b := by
      simp only [telescopicEval, prof720]
      have : b * 1 ≤ N := by omega
      have : b * 2 ≤ N := by omega
      have : b * 3 ≤ N := by omega
      have : b * 4 ≤ N := by omega
      have : b * 5 ≤ N := by omega
      have : b * 8 ≤ N := by omega
      have : b * 9 ≤ N := by omega
      have : b * 10 ≤ N := by omega
      have : b * 16 ≤ N := by omega
      have : b * 18 ≤ N := by omega
      have : b * 36 ≤ N := by omega
      have : b * 72 ≤ N := by omega
      simp_all
    exact Nat.le_trans (bound_M720_d720 S huffS hndS hS_sub_720) ht
  · by_cases h72 : b * 72 ≤ N
    · have ht : 12 ≤ telescopicEval prof720 N b := by
        simp only [telescopicEval, prof720]
        have : b * 1 ≤ N := by omega
        have : b * 2 ≤ N := by omega
        have : b * 3 ≤ N := by omega
        have : b * 4 ≤ N := by omega
        have : b * 5 ≤ N := by omega
        have : b * 8 ≤ N := by omega
        have : b * 9 ≤ N := by omega
        have : b * 10 ≤ N := by omega
        have : b * 16 ≤ N := by omega
        have : b * 18 ≤ N := by omega
        have : b * 36 ≤ N := by omega
        simp_all; omega
      have hsub := fiber_subset_prefix720 A N b 360 720 hb h720 (by decide)
      exact Nat.le_trans (bound_M720_d360 S huffS hndS hsub) ht
    · by_cases h36 : b * 36 ≤ N
      · have ht : 11 ≤ telescopicEval prof720 N b := by
          simp only [telescopicEval, prof720]
          have : b * 1 ≤ N := by omega
          have : b * 2 ≤ N := by omega
          have : b * 3 ≤ N := by omega
          have : b * 4 ≤ N := by omega
          have : b * 5 ≤ N := by omega
          have : b * 8 ≤ N := by omega
          have : b * 9 ≤ N := by omega
          have : b * 10 ≤ N := by omega
          have : b * 16 ≤ N := by omega
          have : b * 18 ≤ N := by omega
          simp_all; omega
        have hsub := fiber_subset_prefix720 A N b 60 72 hb h72 (by decide)
        exact Nat.le_trans (bound_M720_d60 S huffS hndS hsub) ht
      · by_cases h18 : b * 18 ≤ N
        · have ht : 10 ≤ telescopicEval prof720 N b := by
            simp only [telescopicEval, prof720]
            have : b * 1 ≤ N := by omega
            have : b * 2 ≤ N := by omega
            have : b * 3 ≤ N := by omega
            have : b * 4 ≤ N := by omega
            have : b * 5 ≤ N := by omega
            have : b * 8 ≤ N := by omega
            have : b * 9 ≤ N := by omega
            have : b * 10 ≤ N := by omega
            have : b * 16 ≤ N := by omega
            simp_all; omega
          have hsub := fiber_subset_prefix720 A N b 30 36 hb h36 (by decide)
          exact Nat.le_trans (bound_M720_d30 S huffS hndS hsub) ht
        · by_cases h16 : b * 16 ≤ N
          · have ht : 9 ≤ telescopicEval prof720 N b := by
              simp only [telescopicEval, prof720]
              have : b * 1 ≤ N := by omega
              have : b * 2 ≤ N := by omega
              have : b * 3 ≤ N := by omega
              have : b * 4 ≤ N := by omega
              have : b * 5 ≤ N := by omega
              have : b * 8 ≤ N := by omega
              have : b * 9 ≤ N := by omega
              have : b * 10 ≤ N := by omega
              simp_all; omega
            have hsub := fiber_subset_prefix720 A N b 16 18 hb h18 (by decide)
            exact Nat.le_trans (bound_M720_d16 S huffS hndS hsub) ht
          · by_cases h10 : b * 10 ≤ N
            · have ht : 8 ≤ telescopicEval prof720 N b := by
                simp only [telescopicEval, prof720]
                have : b * 1 ≤ N := by omega
                have : b * 2 ≤ N := by omega
                have : b * 3 ≤ N := by omega
                have : b * 4 ≤ N := by omega
                have : b * 5 ≤ N := by omega
                have : b * 8 ≤ N := by omega
                have : b * 9 ≤ N := by omega
                simp_all; omega
              have hsub := fiber_subset_prefix720 A N b 15 16 hb h16 (by decide)
              exact Nat.le_trans (bound_M720_d15 S huffS hndS hsub) ht
            · by_cases h9 : b * 9 ≤ N
              · have ht : 7 ≤ telescopicEval prof720 N b := by
                  simp only [telescopicEval, prof720]
                  have : b * 1 ≤ N := by omega
                  have : b * 2 ≤ N := by omega
                  have : b * 3 ≤ N := by omega
                  have : b * 4 ≤ N := by omega
                  have : b * 5 ≤ N := by omega
                  have : b * 8 ≤ N := by omega
                  simp_all; omega
                have hsub := fiber_subset_prefix720 A N b 9 10 hb h10 (by decide)
                exact Nat.le_trans (bound_M720_d9 S huffS hndS hsub) ht
              · by_cases h8 : b * 8 ≤ N
                · have ht : 6 ≤ telescopicEval prof720 N b := by
                    simp only [telescopicEval, prof720]
                    have : b * 1 ≤ N := by omega
                    have : b * 2 ≤ N := by omega
                    have : b * 3 ≤ N := by omega
                    have : b * 4 ≤ N := by omega
                    have : b * 5 ≤ N := by omega
                    simp_all; omega
                  have hsub := fiber_subset_prefix720 A N b 8 9 hb h9 (by decide)
                  exact Nat.le_trans (bound_M720_d8 S huffS hndS hsub) ht
                · by_cases h5 : b * 5 ≤ N
                  · have ht : 5 ≤ telescopicEval prof720 N b := by
                      simp only [telescopicEval, prof720]
                      have : b * 1 ≤ N := by omega
                      have : b * 2 ≤ N := by omega
                      have : b * 3 ≤ N := by omega
                      have : b * 4 ≤ N := by omega
                      simp_all; omega
                    have hsub := fiber_subset_prefix720 A N b 6 8 hb h8 (by decide)
                    exact Nat.le_trans (bound_M720_d6 S huffS hndS hsub) ht
                  · by_cases h4 : b * 4 ≤ N
                    · have ht : 4 ≤ telescopicEval prof720 N b := by
                        simp only [telescopicEval, prof720]
                        have : b * 1 ≤ N := by omega
                        have : b * 2 ≤ N := by omega
                        have : b * 3 ≤ N := by omega
                        simp_all; omega
                      have hsub := fiber_subset_prefix720 A N b 4 5 hb h5 (by decide)
                      have h4len : (prefixDivs divs720 4).length = 4 := by decide
                      have hle := hlen_prefix 4 hsub
                      omega
                    · by_cases h3 : b * 3 ≤ N
                      · have ht : 3 ≤ telescopicEval prof720 N b := by
                          simp only [telescopicEval, prof720]
                          have : b * 1 ≤ N := by omega
                          have : b * 2 ≤ N := by omega
                          simp_all; omega
                        have hsub := fiber_subset_prefix720 A N b 3 4 hb h4 (by decide)
                        have h3len : (prefixDivs divs720 3).length = 3 := by decide
                        have hle := hlen_prefix 3 hsub
                        omega
                      · by_cases h2 : b * 2 ≤ N
                        · have ht : 2 ≤ telescopicEval prof720 N b := by
                            simp only [telescopicEval, prof720]
                            have : b * 1 ≤ N := by omega
                            simp_all; omega
                          have hsub := fiber_subset_prefix720 A N b 2 3 hb h3 (by decide)
                          have h2len : (prefixDivs divs720 2).length = 2 := by decide
                          have hle := hlen_prefix 2 hsub
                          omega
                        · by_cases h1 : b * 1 ≤ N
                          · have ht : 1 ≤ telescopicEval prof720 N b := by
                              simp only [telescopicEval, prof720]
                              simp_all
                            have hsub := fiber_subset_prefix720 A N b 1 2 hb h2 (by decide)
                            have h1len : (prefixDivs divs720 1).length = 1 := by decide
                            have hle := hlen_prefix 1 hsub
                            omega
                          · have hsub := fiber_subset_prefix720 A N b 0 1 hb h1 (by decide)
                            have h0len : (prefixDivs divs720 0).length = 0 := by decide
                            have hle := hlen_prefix 0 hsub
                            omega

/-- End-to-End Erdős #301 Asymptotic Upper Density Theorem for M = 720:
    `∀ A : Nat → Bool, UnitFractionFree A → HasAsymptoticUpperDensityLe A 77 93`. -/
theorem erdos301_asymptotic_upper_density_M720
    (A : Nat → Bool) (huff : UnitFractionFree A) :
    HasAsymptoticUpperDensityLe A 77 93 := by
  have hraw := divisor_block_asymptotic_upper_density A base720_3 divs720 prof720
    120 403 720 (fun N => 6448 * (logSteps 2 (by omega) N) ^ 3)
    (by omega) (by omega)
    (by decide)
    (by decide)
    decomp_M720
    (fun N b hb _ _ => fiber_profile_M720 A huff N b hb)
    countUpTo_base720_3_bound
    (fun X Y hle => Nat.mul_le_mul_left 6448
      (Nat.pow_le_pow_left (logSteps_mono 2 (by omega) X Y hle) 3))
    (fun C => by
      rcases polylog_sublinear 3 (C * 6448) with ⟨N0, hN0⟩
      exact ⟨N0, fun N hN => by have := hN0 N hN; grind⟩)
  exact hasAsymptoticUpperDensityLe_mono_rat hraw (by omega) (by decide)

theorem density_77_93_lt_five_sixths : 77 * 6 < 5 * 93 := by decide

/-- Immediate corollary: breaking the classical 5/6 barrier as a true
    asymptotic upper density theorem (`d̄(A) ≤ 77/93 < 5/6`). -/
theorem erdos301_asymptotic_upper_density_lt_five_sixths
    (A : Nat → Bool) (huff : UnitFractionFree A) :
    HasAsymptoticUpperDensityLe A 5 6 :=
  hasAsymptoticUpperDensityLe_mono_rat
    (erdos301_asymptotic_upper_density_M720 A huff) (by omega) (by decide)

end Erdos301AsymptoticFrontier

#print axioms Erdos301AsymptoticFrontier.erdos301_asymptotic_upper_density_M720
#print axioms Erdos301AsymptoticFrontier.erdos301_asymptotic_upper_density_lt_five_sixths
#print axioms Erdos301AsymptoticFrontier.density_77_93_lt_five_sixths
