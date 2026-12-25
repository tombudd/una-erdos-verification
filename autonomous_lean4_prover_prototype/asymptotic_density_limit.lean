/-
  Autonomous Lean 4 Prover Prototype — Part 1:
  Analytic N → ∞ Asymptotic Upper Density Bridge & Erdős #301 Instantiation
  (Standalone Zero-Mathlib Lean 4.32.2)

  AUTHORSHIP & GOVERNANCE PROVENANCE (Founder Rule 2026-12-16):
    Externally assisted reference prototype created strictly outside
    <local-workstation-path> for independent inspection and native reimplementation
    by UNA-1 / Apollo. Zero LLMs, zero Mathlib, zero sorry, zero ofReduceBool,
    zero custom axioms, zero maxRecDepth override.

  Verified contents:
    1. Exact pure-Nat counting (`countUpTo`), asymptotic upper density
       (`HasAsymptoticUpperDensityLe`), and `UnitFractionFree` /
       `TwoTermUnitFractionFree` predicates.
    2. General finite-to-asymptotic bridge theorems:
         - `asymptotic_upper_density_of_linear_bound` (O(1) error)
         - `asymptotic_upper_density_of_sublinear_error` (o(N) error)
         - `polylog_sublinear` (C * (logSteps 2 N)^k <= N for N >= N0)
    3. Exact periodic counting & coprime residue counting:
         - `coprimeCount_add_period`
         - `coprime_count_linear_bound`
    4. General divisor-block Abel summation & finite-N counting theorems:
         - `abel_summation_fiber_bound`
         - `divisor_block_linear_bound` (coprime fibers + periodic uncovered set)
         - `geometric_recurrence_bound` & `divisor_block_asymptotic_upper_density`
    5. End-to-end Erdős #301 asymptotic upper density theorems:
         - `erdos301_asymptotic_upper_density_M12`: d̄(A) ≤ 25/28
         - `erdos301_asymptotic_upper_density_M60`: d̄(A) ≤ 145/168
-/

namespace AsymptoticDensityLimit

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

/-! ## Section 7: End-to-End Erdős #301 Instantiation for M = 12 (`25 / 28`) -/

def divs12 : List Nat := [1, 2, 3, 4, 6, 12]

def prof12 : List (Nat × Nat) := [(1, 1), (2, 1), (3, 1), (4, 1)]

/-- Base set for M = 12 = 2^2 * 3^1:
    `B12_0`: `2 ∤ n ∧ 3 ∤ n` (coprime to 12)
    `B12_1`: `3 ∣ v_2(n) ∧ 3 ∤ n`
    `B12_2`: `3 ∣ v_2(n) ∧ 2 ∣ v_3(n)` -/
def base12_1 (n : Nat) : Bool :=
  decide (vp 2 (by omega) n % 3 = 0 ∧ n % 3 ≠ 0)

def base12_2 (n : Nat) : Bool :=
  decide (vp 2 (by omega) n % 3 = 0 ∧ vp 3 (by omega) n % 2 = 0)

theorem coprime12_iff (n : Nat) :
    coprimePred 12 n = true ↔ n % 2 ≠ 0 ∧ n % 3 ≠ 0 := by
  unfold coprimePred
  simp only [decide_eq_true_eq]
  have hmod : Nat.gcd n 12 = Nat.gcd (n % 12) 12 := by
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  rw [hmod]
  have hlt : n % 12 < 12 := Nat.mod_lt n (by omega)
  have h2 : n % 2 = (n % 12) % 2 := by omega
  have h3 : n % 3 = (n % 12) % 3 := by omega
  rw [h2, h3]
  generalize n % 12 = r at hlt
  match r, hlt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ =>
      decide

theorem base12_1_recurrence (X : Nat) :
    countUpTo base12_1 X = coprimeCount 12 X + countUpTo base12_1 (X / 8) := by
  unfold coprimeCount
  apply countUpTo_recurrence_of_mul_split (coprimePred 12) base12_1 8 (by omega)
  · intro n hn
    unfold base12_1
    simp only [decide_eq_true_eq, coprime12_iff]
    constructor
    · intro ⟨hv2, hm3⟩
      by_cases h8 : n % 8 = 0
      · right
        refine ⟨h8, ?_, ?_⟩
        · have hdvd8 : 8 ∣ n := Nat.dvd_of_mod_eq_zero h8
          have heq : 2 ^ 3 * (n / 8) = n := Nat.mul_div_cancel' hdvd8
          have hdiv_pos : 0 < n / 8 := by omega
          have hv : vp 2 (by omega) n = 3 + vp 2 (by omega) (n / 8) := by
            conv => lhs; rw [← heq]
            exact vp_mul_pow_self 2 (by omega) 3 (n / 8) hdiv_pos
          omega
        · intro h3
          have : 3 ∣ n / 8 := Nat.dvd_of_mod_eq_zero h3
          have : 3 ∣ 8 * (n / 8) := Nat.dvd_mul_left_of_dvd this 8
          rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h8)] at this
          exact hm3 (Nat.mod_eq_zero_of_dvd this)
      · left
        refine ⟨⟨?_, hm3⟩, h8⟩
        intro h2
        have hv_pos : 1 ≤ vp 2 (by omega) n := by
          rw [vp_of_mod_eq_zero 2 (by omega) hn h2]; omega
        have hv_ge3 : 3 ≤ vp 2 (by omega) n := by omega
        have hdvd8 : 2 ^ 3 ∣ n := pow_le_vp_dvd 2 (by omega) hn hv_ge3
        exact h8 (Nat.mod_eq_zero_of_dvd hdvd8)
    · intro h
      rcases h with ⟨⟨hm2, hm3⟩, _⟩ | ⟨h8, hv2', hm3'⟩
      · exact ⟨by rw [vp_of_mod_ne_zero 2 (by omega) hm2], hm3⟩
      · have hdvd8 : 8 ∣ n := Nat.dvd_of_mod_eq_zero h8
        have heq : 2 ^ 3 * (n / 8) = n := Nat.mul_div_cancel' hdvd8
        have hdiv_pos : 0 < n / 8 := by omega
        have hv : vp 2 (by omega) n = 3 + vp 2 (by omega) (n / 8) := by
          conv => lhs; rw [← heq]
          exact vp_mul_pow_self 2 (by omega) 3 (n / 8) hdiv_pos
        refine ⟨by omega, ?_⟩
        intro h3
        have h3eq : (8 * (n / 8)) % 3 = 0 := by
          rw [Nat.mul_div_cancel' hdvd8]; exact h3
        omega
  · intro n _ hcop
    rw [coprime12_iff] at hcop
    omega

theorem base12_2_recurrence (X : Nat) :
    countUpTo base12_2 X = countUpTo base12_1 X + countUpTo base12_2 (X / 9) := by
  apply countUpTo_recurrence_of_mul_split base12_1 base12_2 9 (by omega)
  · intro n hn
    unfold base12_2 base12_1
    simp only [decide_eq_true_eq]
    constructor
    · intro ⟨hv2, hv3⟩
      by_cases h9 : n % 9 = 0
      · right
        have hdvd9 : 9 ∣ n := Nat.dvd_of_mod_eq_zero h9
        have heq : 3 ^ 2 * (n / 9) = n := Nat.mul_div_cancel' hdvd9
        have hdiv_pos : 0 < n / 9 := by omega
        have hv2' : vp 2 (by omega) n = vp 2 (by omega) (n / 9) := by
          conv => lhs; rw [← heq]
          exact vp_mul_coprime_factor 2 9 (by omega) (by omega) (fun m => by omega) (n / 9)
        have hv3' : vp 3 (by omega) n = 2 + vp 3 (by omega) (n / 9) := by
          conv => lhs; rw [← heq]
          exact vp_mul_pow_self 3 (by omega) 2 (n / 9) hdiv_pos
        exact ⟨h9, by omega, by omega⟩
      · left
        have hm3 : n % 3 ≠ 0 := by
          intro h3
          have hv_pos : 1 ≤ vp 3 (by omega) n := by
            rw [vp_of_mod_eq_zero 3 (by omega) hn h3]; omega
          have hv_ge2 : 2 ≤ vp 3 (by omega) n := by omega
          have hdvd9 : 3 ^ 2 ∣ n := pow_le_vp_dvd 3 (by omega) hn hv_ge2
          exact h9 (Nat.mod_eq_zero_of_dvd hdvd9)
        exact ⟨⟨hv2, hm3⟩, h9⟩
    · intro h
      rcases h with ⟨⟨hv2, hm3⟩, _⟩ | ⟨h9, hv2', hv3'⟩
      · exact ⟨hv2, by rw [vp_of_mod_ne_zero 3 (by omega) hm3]⟩
      · have hdvd9 : 9 ∣ n := Nat.dvd_of_mod_eq_zero h9
        have heq : 3 ^ 2 * (n / 9) = n := Nat.mul_div_cancel' hdvd9
        have hdiv_pos : 0 < n / 9 := by omega
        have hv2 : vp 2 (by omega) n = vp 2 (by omega) (n / 9) := by
          conv => lhs; rw [← heq]
          exact vp_mul_coprime_factor 2 9 (by omega) (by omega) (fun m => by omega) (n / 9)
        have hv3 : vp 3 (by omega) n = 2 + vp 3 (by omega) (n / 9) := by
          conv => lhs; rw [← heq]
          exact vp_mul_pow_self 3 (by omega) 2 (n / 9) hdiv_pos
        exact ⟨by omega, by omega⟩
  · intro n _ h1
    unfold base12_1 at h1
    simp only [decide_eq_true_eq] at h1
    omega

theorem countUpTo_base12_2_bound (X : Nat) :
    7 * countUpTo base12_2 X ≤ 3 * X + 28 * (logSteps 2 (by omega) X) ^ 2 := by
  have htot12 : totient 12 = 4 := by decide
  have hB0 : ∀ Y, 0 < Y → 3 * coprimeCount 12 Y ≤ 1 * Y + 12 := by
    intro Y _
    have h := coprime_count_linear_bound 12 Y (by omega)
    rw [htot12] at h
    omega
  have hB1 : ∀ Y, 21 * countUpTo base12_1 Y ≤ 8 * Y + 84 * logSteps 8 (by omega) Y := by
    intro Y
    have h := geometric_recurrence_bound (coprimeCount 12) (countUpTo base12_1)
      (fun _ => 12) 1 3 8 (by omega) rfl (fun Z _ => base12_1_recurrence Z) hB0
      (fun _ _ _ => Nat.le_refl 12) Y
    grind
  have hB1_log2 : ∀ Y, 0 < Y → 21 * countUpTo base12_1 Y ≤ 8 * Y + 84 * logSteps 2 (by omega) Y := by
    intro Y _
    have h1 := hB1 Y
    have h2 := logSteps_le_logSteps_two 8 (by omega) Y
    have h3 : 84 * logSteps 8 (by omega) Y ≤ 84 * logSteps 2 (by omega) Y :=
      Nat.mul_le_mul_left 84 h2
    omega
  have hB2 := geometric_recurrence_bound (countUpTo base12_1) (countUpTo base12_2)
    (fun Y => 84 * logSteps 2 (by omega) Y) 8 21 9 (by omega) rfl
    (fun Z _ => base12_2_recurrence Z) hB1_log2
    (fun X1 X2 hle => Nat.mul_le_mul_left 84 (logSteps_mono 2 (by omega) X1 X2 hle)) X
  have hlog9 : logSteps 9 (by omega) X ≤ logSteps 2 (by omega) X :=
    logSteps_le_logSteps_two 9 (by omega) X
  have hprod_le : (8 * (84 * logSteps 2 (by omega) X)) * logSteps 9 (by omega) X ≤
      672 * (logSteps 2 (by omega) X) ^ 2 := by
    rw [Nat.pow_two]
    calc (8 * (84 * logSteps 2 (by omega) X)) * logSteps 9 (by omega) X
        ≤ (8 * (84 * logSteps 2 (by omega) X)) * logSteps 2 (by omega) X :=
          Nat.mul_le_mul_left _ hlog9
      _ = 672 * (logSteps 2 (by omega) X * logSteps 2 (by omega) X) := by grind
  -- `21 * 8 = 168 = 24 * 7`, `8 * 9 = 72 = 24 * 3`, `672 = 24 * 28`
  have h168 : 168 * countUpTo base12_2 X ≤ 72 * X + 672 * (logSteps 2 (by omega) X) ^ 2 := by
    calc 168 * countUpTo base12_2 X
        = 21 * (9 - 1) * countUpTo base12_2 X := by rfl
      _ ≤ 8 * 9 * X + (9 - 1) * (84 * logSteps 2 (by omega) X) * logSteps 9 (by omega) X := hB2
      _ ≤ 72 * X + 672 * (logSteps 2 (by omega) X) ^ 2 := Nat.add_le_add_left hprod_le _
  omega

/-- Every positive integer `n ≥ 1` decomposes as `n = b * d` with `base12_2 b = true` and `d ∈ divs12`. -/
theorem decomp_M12 (n : Nat) (hn : 1 ≤ n) :
    ∃ b d, 1 ≤ b ∧ base12_2 b = true ∧ d ∈ divs12 ∧ n = b * d := by
  let r2 := vp 2 (by omega) n % 3
  let r3 := vp 3 (by omega) n % 2
  let d := 2 ^ r2 * 3 ^ r3
  have hr2_le : r2 ≤ vp 2 (by omega) n := Nat.mod_le _ _
  have hr3_le : r3 ≤ vp 3 (by omega) n := Nat.mod_le _ _
  have hdvd2 : 2 ^ r2 ∣ n := pow_le_vp_dvd 2 (by omega) hn hr2_le
  have hdvd3 : 3 ^ r3 ∣ n := pow_le_vp_dvd 3 (by omega) hn hr3_le
  have hcop23 : Nat.Coprime (2 ^ r2) (3 ^ r3) :=
    Nat.Coprime.pow r2 r3 (by decide)
  have hd_dvd : d ∣ n := hcop23.mul_dvd_of_dvd_of_dvd hdvd2 hdvd3
  let b := n / d
  have hd_pos : 0 < d := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hbd : b * d = n := Nat.div_mul_cancel hd_dvd
  have hb_pos : 1 ≤ b := by
    cases Nat.eq_zero_or_pos b with
    | inl h0 => rw [h0, Nat.zero_mul] at hbd; omega
    | inr h => exact h
  have hd_mem : d ∈ divs12 := by
    have hr2_lt : r2 < 3 := Nat.mod_lt _ (by omega)
    have hr3_lt : r3 < 2 := Nat.mod_lt _ (by omega)
    change 2 ^ r2 * 3 ^ r3 ∈ divs12
    match r2, hr2_lt, r3, hr3_lt with
    | 0, _, 0, _ | 0, _, 1, _ | 1, _, 0, _ | 1, _, 1, _ | 2, _, 0, _ | 2, _, 1, _ => decide
  have hv2_n : vp 2 (by omega) n = r2 + vp 2 (by omega) b := by
    have h1 : n = 2 ^ r2 * (3 ^ r3 * b) := by
      calc n = b * (2 ^ r2 * 3 ^ r3) := hbd.symm
        _ = 2 ^ r2 * (3 ^ r3 * b) := by grind
    have hcop3 : ∀ m, (3 ^ r3 * m) % 2 = 0 ↔ m % 2 = 0 := by
      intro m
      have hr3_cases : r3 = 0 ∨ r3 = 1 := by omega
      rcases hr3_cases with h | h <;> rw [h] <;> simp <;> try omega
    rw [h1, vp_mul_pow_self 2 (by omega) r2 (3 ^ r3 * b) (Nat.mul_pos (Nat.pow_pos (by omega)) hb_pos),
        vp_mul_coprime_factor 2 (3 ^ r3) (by omega) (Nat.pow_pos (by omega)) hcop3 b]
  have hv3_n : vp 3 (by omega) n = r3 + vp 3 (by omega) b := by
    have h1 : n = 3 ^ r3 * (2 ^ r2 * b) := by
      calc n = b * (2 ^ r2 * 3 ^ r3) := hbd.symm
        _ = 3 ^ r3 * (2 ^ r2 * b) := by grind
    have hcop2 : ∀ m, (2 ^ r2 * m) % 3 = 0 ↔ m % 3 = 0 := by
      intro m
      have hr2_cases : r2 = 0 ∨ r2 = 1 ∨ r2 = 2 := by omega
      rcases hr2_cases with h | h | h <;> rw [h] <;> simp <;> try omega
    rw [h1, vp_mul_pow_self 3 (by omega) r3 (2 ^ r2 * b) (Nat.mul_pos (Nat.pow_pos (by omega)) hb_pos),
        vp_mul_coprime_factor 3 (2 ^ r2) (by omega) (Nat.pow_pos (by omega)) hcop2 b]
  refine ⟨b, d, hb_pos, ?_, hd_mem, hbd.symm⟩
  unfold base12_2
  simp only [decide_eq_true_eq]
  have hr2_def : r2 = vp 2 (by omega) n % 3 := rfl
  have hr3_def : r3 = vp 3 (by omega) n % 2 := rfl
  omega

/-- Exact prefix-profile fiber bound for `M = 12` using only two-term relations
    `{2, 3, 6}`, `{3, 4, 12}`, `{4, 6, 12}` (so it holds for both `TwoTermUnitFractionFree`
    and general `UnitFractionFree`). -/
theorem fiber_profile_M12 (A : Nat → Bool) (h2 : TwoTermUnitFractionFree A)
    (N b : Nat) (hb : 1 ≤ b) :
    fiberCount A divs12 N b ≤ telescopicEval prof12 N b := by
  have h236 : ¬ (A (b * 2) = true ∧ A (b * 3) = true ∧ A (b * 6) = true) := by
    intro ⟨hA2, hA3, hA6⟩
    exact h2 (b * 2) (b * 3) (b * 6) (by omega) (by omega) (by omega) hA2 hA3 hA6 (by grind)
  have h3412 : ¬ (A (b * 3) = true ∧ A (b * 4) = true ∧ A (b * 12) = true) := by
    intro ⟨hA3, hA4, hA12⟩
    exact h2 (b * 3) (b * 4) (b * 12) (by omega) (by omega) (by omega) hA3 hA4 hA12 (by grind)
  have h4612 : ¬ (A (b * 4) = true ∧ A (b * 6) = true ∧ A (b * 12) = true) := by
    intro ⟨hA4, hA6, hA12⟩
    exact h2 (b * 4) (b * 6) (b * 12) (by omega) (by omega) (by omega) hA4 hA6 hA12 (by grind)
  have hall4 : (divs12.filter (fun d => A (b * d))).length ≤ 4 := by
    unfold divs12
    cases hA1 : A (b * 1) <;> cases hA2 : A (b * 2) <;>
    cases hA3 : A (b * 3) <;> cases hA4 : A (b * 4) <;>
    cases hA6 : A (b * 6) <;> cases hA12 : A (b * 12) <;>
    simp_all
  have hle_all : fiberCount A divs12 N b ≤ (divs12.filter (fun d => A (b * d))).length := by
    unfold fiberCount
    apply filter_length_le_of_imp
    intro d _ h; simp only [Bool.and_eq_true] at h; exact h.2
  by_cases h4 : b * 4 ≤ N
  · have ht : 4 ≤ telescopicEval prof12 N b := by
      simp only [telescopicEval, prof12]
      have : b * 1 ≤ N := by omega
      have : b * 2 ≤ N := by omega
      have : b * 3 ≤ N := by omega
      simp_all
    exact Nat.le_trans hle_all (Nat.le_trans hall4 ht)
  · by_cases h3 : b * 3 ≤ N
    · have ht : 3 ≤ telescopicEval prof12 N b := by
        simp only [telescopicEval, prof12]
        have : b * 1 ≤ N := by omega
        have : b * 2 ≤ N := by omega
        simp_all; omega
      have hfc : fiberCount A divs12 N b ≤ 3 := by
        unfold fiberCount divs12
        have h1 : b * 1 ≤ N := by omega
        have h2' : b * 2 ≤ N := by omega
        have h6 : ¬ (b * 6 ≤ N) := by omega
        have h12 : ¬ (b * 12 ≤ N) := by omega
        simp only [List.filter_cons, List.filter_nil, h1, h2', h3, h4, h6, h12,
                   decide_true, decide_false, Bool.true_and, Bool.false_and,
                   Bool.false_eq_true, ↓reduceIte]
        cases A (b * 1) <;> cases A (b * 2) <;> cases A (b * 3) <;> simp
      exact Nat.le_trans hfc ht
    · by_cases h2' : b * 2 ≤ N
      · have ht : 2 ≤ telescopicEval prof12 N b := by
          simp only [telescopicEval, prof12]
          have : b * 1 ≤ N := by omega
          simp_all; omega
        have hfc : fiberCount A divs12 N b ≤ 2 := by
          unfold fiberCount divs12
          have h1 : b * 1 ≤ N := by omega
          have h6 : ¬ (b * 6 ≤ N) := by omega
          have h12 : ¬ (b * 12 ≤ N) := by omega
          simp only [List.filter_cons, List.filter_nil, h1, h2', h3, h4, h6, h12,
                     decide_true, decide_false, Bool.true_and, Bool.false_and,
                     Bool.false_eq_true, ↓reduceIte]
          cases A (b * 1) <;> cases A (b * 2) <;> simp
        exact Nat.le_trans hfc ht
      · by_cases h1 : b * 1 ≤ N
        · have ht : 1 ≤ telescopicEval prof12 N b := by
            simp only [telescopicEval, prof12]
            simp_all
          have hfc : fiberCount A divs12 N b ≤ 1 := by
            unfold fiberCount divs12
            have h6 : ¬ (b * 6 ≤ N) := by omega
            have h12 : ¬ (b * 12 ≤ N) := by omega
            simp only [List.filter_cons, List.filter_nil, h1, h2', h3, h4, h6, h12,
                       decide_true, decide_false, Bool.true_and, Bool.false_and,
                       Bool.false_eq_true, ↓reduceIte]
            cases A (b * 1) <;> simp
          exact Nat.le_trans hfc ht
        · have hfc : fiberCount A divs12 N b = 0 := by
            unfold fiberCount divs12
            have h6 : ¬ (b * 6 ≤ N) := by omega
            have h12 : ¬ (b * 12 ≤ N) := by omega
            simp only [List.filter_cons, List.filter_nil, h1, h2', h3, h4, h6, h12, decide_false,
                       Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_nil]
          rw [hfc]
          exact Nat.zero_le _

/-- End-to-End Erdős #301 Asymptotic Upper Density Theorem for M = 12 (two-term form):
    `d̄(A) ≤ 25 / 28`. -/
theorem erdos301_asymptotic_upper_density_M12_twoTerm
    (A : Nat → Bool) (h2 : TwoTermUnitFractionFree A) :
    HasAsymptoticUpperDensityLe A 25 28 := by
  have hraw := divisor_block_asymptotic_upper_density A base12_2 divs12 prof12
    3 7 12 (fun N => 28 * (logSteps 2 (by omega) N) ^ 2)
    (by omega) (by omega)
    (by intro d hd; unfold divs12 at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    (by intro p hp; unfold prof12 at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by decide⟩)
    decomp_M12
    (fun N b hb _ _ => fiber_profile_M12 A h2 N b hb)
    countUpTo_base12_2_bound
    (fun X Y hle => Nat.mul_le_mul_left 28
      (Nat.pow_le_pow_left (logSteps_mono 2 (by omega) X Y hle) 2))
    (fun C => by
      rcases polylog_sublinear 2 (C * 28) with ⟨N0, hN0⟩
      exact ⟨N0, fun N hN => by have := hN0 N hN; grind⟩)
  exact hasAsymptoticUpperDensityLe_mono_rat hraw (by omega) (by decide)

/-- End-to-End Erdős #301 Asymptotic Upper Density Theorem for M = 12:
    `∀ A, UnitFractionFree A → HasAsymptoticUpperDensityLe A 25 28`. -/
theorem erdos301_asymptotic_upper_density_M12
    (A : Nat → Bool) (huff : UnitFractionFree A) :
    HasAsymptoticUpperDensityLe A 25 28 :=
  erdos301_asymptotic_upper_density_M12_twoTerm A (unitFractionFree_imp_twoTerm huff)

/-- Concrete end-to-end instantiation of `divisor_block_linear_bound_sq` (and hence
    `divisor_block_linear_bound` + `asymptotic_upper_density_of_linear_bound`) on `M = 12`,
    yielding an `O(1)`-error linear bound and `d̄(A) ≤ 11 / 12` from coprime fibers alone. -/
theorem erdos301_linear_bound_M12_coprime
    (A : Nat → Bool) (h2 : TwoTermUnitFractionFree A) :
    HasAsymptoticUpperDensityLe A 11 12 := by
  have hdivs12 : ∀ d, d ∈ divs12 ↔ 0 < d ∧ d ∣ 12 := by
    intro d
    constructor
    · intro hd
      unfold divs12 at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by decide⟩
    · intro ⟨hpos, hdvd⟩
      have hle : d ≤ 12 := Nat.le_of_dvd (by omega) hdvd
      have hdec : ∀ x : Fin 13, 0 < x.val → x.val ∣ 12 → x.val ∈ divs12 := by decide
      exact hdec ⟨d, by omega⟩ hpos hdvd
  have hlin := divisor_block_linear_bound_sq A 12 divs12 prof12 (by omega) hdivs12
    (by intro p hp; unfold prof12 at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by decide⟩)
    (fun N b hb _ _ => fiber_profile_M12 A h2 N b hb)
  have hraw := asymptotic_upper_density_of_linear_bound A _ _ _ (by omega) hlin
  have hper72 : ∀ k, (!coveredByMod 12 (k + 72)) = (!coveredByMod 12 k) := by
    intro k
    have hcov : coveredByMod 12 (k + 72) = coveredByMod 12 k := by
      unfold coveredByMod
      have hgcd : Nat.gcd (k + 72) 12 = Nat.gcd k 12 := gcd_add_mul_left k 6 12
      rw [hgcd]
      let d := Nat.gcd k 12
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right k (by omega)
      have hd_dvd : d ∣ 12 := Nat.gcd_dvd_right k 12
      have h72 : 72 = d * ((12 / d) * 6) := by
        have h12 : d * (12 / d) = 12 := Nat.mul_div_cancel' hd_dvd
        grind
      have hdiv : (k + 72) / d = k / d + (12 / d) * 6 := by
        rw [h72, Nat.add_mul_div_left k ((12 / d) * 6) hd_pos]
      have hiff : Nat.gcd (k / d + (12 / d) * 6) 12 = 1 ↔ Nat.gcd (k / d) 12 = 1 := by
        have hc1 := coprime12_iff (k / d + (12 / d) * 6)
        have hc2 := coprime12_iff (k / d)
        unfold coprimePred at hc1 hc2
        simp only [decide_eq_true_eq] at hc1 hc2
        rw [hc1, hc2]
        omega
      simp [hdiv, hiff, d]
    rw [hcov]
  have huncov72 : countUpTo (fun n => !coveredByMod 12 n) 72 = 16 := by decide
  have huncov144 : countUpTo (fun n => !coveredByMod 12 n) (12 * 12) = 32 := by
    change countUpTo (fun n => !coveredByMod 12 n) (72 + 72) = 32
    rw [countUpTo_add_period (fun n => !coveredByMod 12 n) 72 hper72 72, huncov72]
  have htot12 : totient 12 = 4 := by decide
  have hprof12 : profileWeightedNum 12 prof12 = 25 := by decide
  apply hasAsymptoticUpperDensityLe_mono_rat hraw (by omega)
  rw [huncov144, htot12, hprof12]
  decide

/-! ## Section 8: End-to-End Erdős #301 Instantiation for M = 60 (`145 / 168`) -/

def divs60 : List Nat := [1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60]

def prof60 : List (Nat × Nat) := [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (10, 1), (30, 1)]

def base60_1 (n : Nat) : Bool :=
  decide (vp 2 (by omega) n % 3 = 0 ∧ n % 3 ≠ 0 ∧ n % 5 ≠ 0)

def base60_2 (n : Nat) : Bool :=
  decide (vp 2 (by omega) n % 3 = 0 ∧ vp 3 (by omega) n % 2 = 0 ∧ n % 5 ≠ 0)

def base60_3 (n : Nat) : Bool :=
  decide (vp 2 (by omega) n % 3 = 0 ∧ vp 3 (by omega) n % 2 = 0 ∧ vp 5 (by omega) n % 2 = 0)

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

theorem base60_1_recurrence (X : Nat) :
    countUpTo base60_1 X = coprimeCount 60 X + countUpTo base60_1 (X / 8) := by
  unfold coprimeCount
  apply countUpTo_recurrence_of_mul_split (coprimePred 60) base60_1 8 (by omega)
  · intro n hn
    unfold base60_1
    simp only [decide_eq_true_eq, coprime60_iff]
    constructor
    · intro ⟨hv2, hm3, hm5⟩
      by_cases h8 : n % 8 = 0
      · right
        have hdvd8 : 8 ∣ n := Nat.dvd_of_mod_eq_zero h8
        have heq : 2 ^ 3 * (n / 8) = n := Nat.mul_div_cancel' hdvd8
        have hdiv_pos : 0 < n / 8 := by omega
        have hv : vp 2 (by omega) n = 3 + vp 2 (by omega) (n / 8) := by
          conv => lhs; rw [← heq]
          exact vp_mul_pow_self 2 (by omega) 3 (n / 8) hdiv_pos
        refine ⟨h8, by omega, ?_, ?_⟩
        · intro h3
          have : 3 ∣ 8 * (n / 8) := Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero h3) 8
          rw [Nat.mul_div_cancel' hdvd8] at this
          exact hm3 (Nat.mod_eq_zero_of_dvd this)
        · intro h5
          have : 5 ∣ 8 * (n / 8) := Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero h5) 8
          rw [Nat.mul_div_cancel' hdvd8] at this
          exact hm5 (Nat.mod_eq_zero_of_dvd this)
      · left
        refine ⟨⟨?_, hm3, hm5⟩, h8⟩
        intro h2
        have hv_pos : 1 ≤ vp 2 (by omega) n := by
          rw [vp_of_mod_eq_zero 2 (by omega) hn h2]; omega
        have hv_ge3 : 3 ≤ vp 2 (by omega) n := by omega
        exact h8 (Nat.mod_eq_zero_of_dvd (pow_le_vp_dvd 2 (by omega) hn hv_ge3))
    · intro h
      rcases h with ⟨⟨hm2, hm3, hm5⟩, _⟩ | ⟨h8, hv2', hm3', hm5'⟩
      · exact ⟨by rw [vp_of_mod_ne_zero 2 (by omega) hm2], hm3, hm5⟩
      · have hdvd8 : 8 ∣ n := Nat.dvd_of_mod_eq_zero h8
        have heq : 2 ^ 3 * (n / 8) = n := Nat.mul_div_cancel' hdvd8
        have hdiv_pos : 0 < n / 8 := by omega
        have hv : vp 2 (by omega) n = 3 + vp 2 (by omega) (n / 8) := by
          conv => lhs; rw [← heq]
          exact vp_mul_pow_self 2 (by omega) 3 (n / 8) hdiv_pos
        refine ⟨by omega, ?_, ?_⟩
        · intro h3
          have : (8 * (n / 8)) % 3 = 0 := by rw [Nat.mul_div_cancel' hdvd8]; exact h3
          omega
        · intro h5
          have : (8 * (n / 8)) % 5 = 0 := by rw [Nat.mul_div_cancel' hdvd8]; exact h5
          omega
  · intro n _ hcop
    rw [coprime60_iff] at hcop
    omega

theorem base60_2_recurrence (X : Nat) :
    countUpTo base60_2 X = countUpTo base60_1 X + countUpTo base60_2 (X / 9) := by
  apply countUpTo_recurrence_of_mul_split base60_1 base60_2 9 (by omega)
  · intro n hn
    unfold base60_2 base60_1
    simp only [decide_eq_true_eq]
    constructor
    · intro ⟨hv2, hv3, hm5⟩
      by_cases h9 : n % 9 = 0
      · right
        have hdvd9 : 9 ∣ n := Nat.dvd_of_mod_eq_zero h9
        have heq : 3 ^ 2 * (n / 9) = n := Nat.mul_div_cancel' hdvd9
        have hdiv_pos : 0 < n / 9 := by omega
        have hv2' : vp 2 (by omega) n = vp 2 (by omega) (n / 9) := by
          conv => lhs; rw [← heq]
          exact vp_mul_coprime_factor 2 9 (by omega) (by omega) (fun m => by omega) (n / 9)
        have hv3' : vp 3 (by omega) n = 2 + vp 3 (by omega) (n / 9) := by
          conv => lhs; rw [← heq]
          exact vp_mul_pow_self 3 (by omega) 2 (n / 9) hdiv_pos
        refine ⟨h9, by omega, by omega, ?_⟩
        intro h5
        have : 5 ∣ 9 * (n / 9) := Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero h5) 9
        rw [Nat.mul_div_cancel' hdvd9] at this
        exact hm5 (Nat.mod_eq_zero_of_dvd this)
      · left
        have hm3 : n % 3 ≠ 0 := by
          intro h3
          have hv_pos : 1 ≤ vp 3 (by omega) n := by
            rw [vp_of_mod_eq_zero 3 (by omega) hn h3]; omega
          have hv_ge2 : 2 ≤ vp 3 (by omega) n := by omega
          exact h9 (Nat.mod_eq_zero_of_dvd (pow_le_vp_dvd 3 (by omega) hn hv_ge2))
        exact ⟨⟨hv2, hm3, hm5⟩, h9⟩
    · intro h
      rcases h with ⟨⟨hv2, hm3, hm5⟩, _⟩ | ⟨h9, hv2', hv3', hm5'⟩
      · exact ⟨hv2, by rw [vp_of_mod_ne_zero 3 (by omega) hm3], hm5⟩
      · have hdvd9 : 9 ∣ n := Nat.dvd_of_mod_eq_zero h9
        have heq : 3 ^ 2 * (n / 9) = n := Nat.mul_div_cancel' hdvd9
        have hdiv_pos : 0 < n / 9 := by omega
        have hv2 : vp 2 (by omega) n = vp 2 (by omega) (n / 9) := by
          conv => lhs; rw [← heq]
          exact vp_mul_coprime_factor 2 9 (by omega) (by omega) (fun m => by omega) (n / 9)
        have hv3 : vp 3 (by omega) n = 2 + vp 3 (by omega) (n / 9) := by
          conv => lhs; rw [← heq]
          exact vp_mul_pow_self 3 (by omega) 2 (n / 9) hdiv_pos
        refine ⟨by omega, by omega, ?_⟩
        intro h5
        have : (9 * (n / 9)) % 5 = 0 := by rw [Nat.mul_div_cancel' hdvd9]; exact h5
        omega
  · intro n _ h1
    unfold base60_1 at h1
    simp only [decide_eq_true_eq] at h1
    omega

theorem base60_3_recurrence (X : Nat) :
    countUpTo base60_3 X = countUpTo base60_2 X + countUpTo base60_3 (X / 25) := by
  apply countUpTo_recurrence_of_mul_split base60_2 base60_3 25 (by omega)
  · intro n hn
    unfold base60_3 base60_2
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
    unfold base60_2 at h2
    simp only [decide_eq_true_eq] at h2
    omega

theorem countUpTo_base60_3_bound (X : Nat) :
    14 * countUpTo base60_3 X ≤ 5 * X + 224 * (logSteps 2 (by omega) X) ^ 3 := by
  have htot60 : totient 60 = 16 := by decide
  have hB0 : ∀ Y, 0 < Y → 15 * coprimeCount 60 Y ≤ 4 * Y + 240 := by
    intro Y _
    have h := coprime_count_linear_bound 60 Y (by omega)
    rw [htot60] at h
    omega
  have hB1 : ∀ Y, 0 < Y → 105 * countUpTo base60_1 Y ≤ 32 * Y + 1680 * logSteps 2 (by omega) Y := by
    intro Y _
    have h := geometric_recurrence_bound (coprimeCount 60) (countUpTo base60_1)
      (fun _ => 240) 4 15 8 (by omega) rfl (fun Z _ => base60_1_recurrence Z) hB0
      (fun _ _ _ => Nat.le_refl 240) Y
    have hl := logSteps_le_logSteps_two 8 (by omega) Y
    have hmul : 1680 * logSteps 8 (by omega) Y ≤ 1680 * logSteps 2 (by omega) Y :=
      Nat.mul_le_mul_left 1680 hl
    grind
  have hB2 : ∀ Y, 0 < Y → 35 * countUpTo base60_2 Y ≤ 12 * Y + 560 * (logSteps 2 (by omega) Y) ^ 2 := by
    intro Y _
    have h := geometric_recurrence_bound (countUpTo base60_1) (countUpTo base60_2)
      (fun Z => 1680 * logSteps 2 (by omega) Z) 32 105 9 (by omega) rfl
      (fun Z _ => base60_2_recurrence Z) hB1
      (fun X1 X2 hle => Nat.mul_le_mul_left 1680 (logSteps_mono 2 (by omega) X1 X2 hle)) Y
    have hl := logSteps_le_logSteps_two 9 (by omega) Y
    have hmul : (8 * (1680 * logSteps 2 (by omega) Y)) * logSteps 9 (by omega) Y ≤
        13440 * (logSteps 2 (by omega) Y) ^ 2 := by
      rw [Nat.pow_two]
      calc (8 * (1680 * logSteps 2 (by omega) Y)) * logSteps 9 (by omega) Y
          ≤ (8 * (1680 * logSteps 2 (by omega) Y)) * logSteps 2 (by omega) Y :=
            Nat.mul_le_mul_left _ hl
        _ = 13440 * (logSteps 2 (by omega) Y * logSteps 2 (by omega) Y) := by grind
    -- 105 * 8 = 840 = 24 * 35; 32 * 9 = 288 = 24 * 12; 13440 = 24 * 560
    have h840 : 840 * countUpTo base60_2 Y ≤ 288 * Y + 13440 * (logSteps 2 (by omega) Y) ^ 2 := by
      calc 840 * countUpTo base60_2 Y
          = 105 * (9 - 1) * countUpTo base60_2 Y := rfl
        _ ≤ 32 * 9 * Y + (9 - 1) * (1680 * logSteps 2 (by omega) Y) * logSteps 9 (by omega) Y := h
        _ ≤ 288 * Y + 13440 * (logSteps 2 (by omega) Y) ^ 2 := Nat.add_le_add_left hmul _
    omega
  have hB3 := geometric_recurrence_bound (countUpTo base60_2) (countUpTo base60_3)
    (fun Z => 560 * (logSteps 2 (by omega) Z) ^ 2) 12 35 25 (by omega) rfl
    (fun Z _ => base60_3_recurrence Z) hB2
    (fun X1 X2 hle => Nat.mul_le_mul_left 560
      (Nat.pow_le_pow_left (logSteps_mono 2 (by omega) X1 X2 hle) 2)) X
  have hl := logSteps_le_logSteps_two 25 (by omega) X
  have hmul : (24 * (560 * (logSteps 2 (by omega) X) ^ 2)) * logSteps 25 (by omega) X ≤
      13440 * (logSteps 2 (by omega) X) ^ 3 := by
    have hpow3 : (logSteps 2 (by omega) X) ^ 3 = (logSteps 2 (by omega) X) ^ 2 * logSteps 2 (by omega) X := by
      rw [Nat.pow_succ]
    rw [hpow3]
    calc (24 * (560 * (logSteps 2 (by omega) X) ^ 2)) * logSteps 25 (by omega) X
        ≤ (24 * (560 * (logSteps 2 (by omega) X) ^ 2)) * logSteps 2 (by omega) X :=
          Nat.mul_le_mul_left _ hl
      _ = 13440 * ((logSteps 2 (by omega) X) ^ 2 * logSteps 2 (by omega) X) := by grind
  -- 35 * 24 = 840 = 60 * 14; 12 * 25 = 300 = 60 * 5; 13440 = 60 * 224
  have h840 : 840 * countUpTo base60_3 X ≤ 300 * X + 13440 * (logSteps 2 (by omega) X) ^ 3 := by
    calc 840 * countUpTo base60_3 X
        = 35 * (25 - 1) * countUpTo base60_3 X := rfl
      _ ≤ 12 * 25 * X + (25 - 1) * (560 * (logSteps 2 (by omega) X) ^ 2) * logSteps 25 (by omega) X := hB3
      _ ≤ 300 * X + 13440 * (logSteps 2 (by omega) X) ^ 3 := Nat.add_le_add_left hmul _
  omega

theorem decomp_M60 (n : Nat) (hn : 1 ≤ n) :
    ∃ b d, 1 ≤ b ∧ base60_3 b = true ∧ d ∈ divs60 ∧ n = b * d := by
  let r2 := vp 2 (by omega) n % 3
  let r3 := vp 3 (by omega) n % 2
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
  have hr2_lt : r2 < 3 := Nat.mod_lt _ (by omega)
  have hr3_lt : r3 < 2 := Nat.mod_lt _ (by omega)
  have hr5_lt : r5 < 2 := Nat.mod_lt _ (by omega)
  have hd_mem : d ∈ divs60 := by
    change 2 ^ r2 * 3 ^ r3 * 5 ^ r5 ∈ divs60
    match r2, hr2_lt, r3, hr3_lt, r5, hr5_lt with
    | 0, _, 0, _, 0, _ | 0, _, 0, _, 1, _ | 0, _, 1, _, 0, _ | 0, _, 1, _, 1, _
    | 1, _, 0, _, 0, _ | 1, _, 0, _, 1, _ | 1, _, 1, _, 0, _ | 1, _, 1, _, 1, _
    | 2, _, 0, _, 0, _ | 2, _, 0, _, 1, _ | 2, _, 1, _, 0, _ | 2, _, 1, _, 1, _ => decide
  have hv2_n : vp 2 (by omega) n = r2 + vp 2 (by omega) b := by
    have h1 : n = 2 ^ r2 * (3 ^ r3 * 5 ^ r5 * b) := by
      calc n = b * (2 ^ r2 * 3 ^ r3 * 5 ^ r5) := hbd.symm
        _ = 2 ^ r2 * (3 ^ r3 * 5 ^ r5 * b) := by grind
    have hcop : ∀ m, (3 ^ r3 * 5 ^ r5 * m) % 2 = 0 ↔ m % 2 = 0 := by
      intro m
      match r3, hr3_lt, r5, hr5_lt with
      | 0, _, 0, _ | 0, _, 1, _ | 1, _, 0, _ | 1, _, 1, _ => simp; try omega
    have hpos35 : 0 < 3 ^ r3 * 5 ^ r5 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    rw [h1, vp_mul_pow_self 2 (by omega) r2 (3 ^ r3 * 5 ^ r5 * b) (Nat.mul_pos hpos35 hb_pos),
        vp_mul_coprime_factor 2 (3 ^ r3 * 5 ^ r5) (by omega) hpos35 hcop b]
  have hv3_n : vp 3 (by omega) n = r3 + vp 3 (by omega) b := by
    have h1 : n = 3 ^ r3 * (2 ^ r2 * 5 ^ r5 * b) := by
      calc n = b * (2 ^ r2 * 3 ^ r3 * 5 ^ r5) := hbd.symm
        _ = 3 ^ r3 * (2 ^ r2 * 5 ^ r5 * b) := by grind
    have hcop : ∀ m, (2 ^ r2 * 5 ^ r5 * m) % 3 = 0 ↔ m % 3 = 0 := by
      intro m
      match r2, hr2_lt, r5, hr5_lt with
      | 0, _, 0, _ | 0, _, 1, _ | 1, _, 0, _ | 1, _, 1, _ | 2, _, 0, _ | 2, _, 1, _ => simp; try omega
    have hpos25 : 0 < 2 ^ r2 * 5 ^ r5 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    rw [h1, vp_mul_pow_self 3 (by omega) r3 (2 ^ r2 * 5 ^ r5 * b) (Nat.mul_pos hpos25 hb_pos),
        vp_mul_coprime_factor 3 (2 ^ r2 * 5 ^ r5) (by omega) hpos25 hcop b]
  have hv5_n : vp 5 (by omega) n = r5 + vp 5 (by omega) b := by
    have h1 : n = 5 ^ r5 * (2 ^ r2 * 3 ^ r3 * b) := by
      calc n = b * (2 ^ r2 * 3 ^ r3 * 5 ^ r5) := hbd.symm
        _ = 5 ^ r5 * (2 ^ r2 * 3 ^ r3 * b) := by grind
    have hcop : ∀ m, (2 ^ r2 * 3 ^ r3 * m) % 5 = 0 ↔ m % 5 = 0 := by
      intro m
      match r2, hr2_lt, r3, hr3_lt with
      | 0, _, 0, _ | 0, _, 1, _ | 1, _, 0, _ | 1, _, 1, _ | 2, _, 0, _ | 2, _, 1, _ => simp; try omega
    have hpos23 : 0 < 2 ^ r2 * 3 ^ r3 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    rw [h1, vp_mul_pow_self 5 (by omega) r5 (2 ^ r2 * 3 ^ r3 * b) (Nat.mul_pos hpos23 hb_pos),
        vp_mul_coprime_factor 5 (2 ^ r2 * 3 ^ r3) (by omega) hpos23 hcop b]
  refine ⟨b, d, hb_pos, ?_, hd_mem, hbd.symm⟩
  unfold base60_3
  simp only [decide_eq_true_eq]
  have hr2_def : r2 = vp 2 (by omega) n % 3 := rfl
  have hr3_def : r3 = vp 3 (by omega) n % 2 := rfl
  have hr5_def : r5 = vp 5 (by omega) n % 2 := rfl
  omega

/-- Helper: verify a unit-fraction relation `1/a = ∑_{x ∈ bs} 1/x` via cleared denominator `M`. -/
def sumQuot (M : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => M / x + sumQuot M xs

theorem sumUnits_eq_sumQuot (M : Nat) (hM : 0 < M) :
    ∀ (bs : List Nat) (hpos : ∀ b ∈ bs, 0 < b) (_ : ∀ b ∈ bs, b ∣ M),
      PosRat.eqv (sumUnits bs hpos) ⟨sumQuot M bs, M, hM⟩
  | [], _, _ => by
      simp [sumUnits, sumQuot, PosRat.eqv, PosRat.zero]
  | b :: rest, hpos, hdvd => by
      have ih := sumUnits_eq_sumQuot M hM rest
        (fun x hx => hpos x (by simp [hx])) (fun x hx => hdvd x (by simp [hx]))
      have hb_dvd : b ∣ M := hdvd b (by simp)
      have hb_mul : b * (M / b) = M := Nat.mul_div_cancel' hb_dvd
      unfold PosRat.eqv at ih ⊢
      dsimp only at ih
      let s := sumUnits rest (fun x hx => hpos x (by simp [hx]))
      have h1 : s.num * M = sumQuot M rest * s.den := ih
      change (1 * s.den + s.num * b) * M = (M / b + sumQuot M rest) * (b * s.den)
      rw [Nat.one_mul, Nat.add_mul, Nat.add_mul]
      have hL : s.num * b * M = sumQuot M rest * (b * s.den) := by
        calc s.num * b * M = b * (s.num * M) := by grind
          _ = b * (sumQuot M rest * s.den) := by rw [h1]
          _ = sumQuot M rest * (b * s.den) := by grind
      have hR : s.den * M = M / b * (b * s.den) := by
        calc s.den * M = s.den * (b * (M / b)) := by rw [hb_mul]
          _ = M / b * (b * s.den) := by grind
      rw [hL, hR]

theorem relation_forbidden {A : Nat → Bool} (huff : UnitFractionFree A)
    (M a : Nat) (bs : List Nat) (hM : 0 < M) (ha_pos : 1 ≤ a) (ha_dvd : a ∣ M)
    (hnd : bs.Nodup) (hlen : 2 ≤ bs.length) (hanot : a ∉ bs)
    (hbs_pos : ∀ x ∈ bs, 1 ≤ x) (hbs_dvd : ∀ x ∈ bs, x ∣ M)
    (hsum : M / a = sumQuot M bs) :
    ¬ (A a = true ∧ ∀ x ∈ bs, A x = true) := by
  intro ⟨hAa, hAbs⟩
  apply huff a ha_pos hAa bs hnd hlen (fun x hx => ⟨hbs_pos x hx, hAbs x hx⟩) hanot hbs_pos
  have hq := sumUnits_eq_sumQuot M hM bs hbs_pos hbs_dvd
  have ha_mul : a * (M / a) = M := Nat.mul_div_cancel' ha_dvd
  unfold PosRat.eqv at hq ⊢
  dsimp only at hq
  let s := sumUnits bs hbs_pos
  have h1 : s.num * M = sumQuot M bs * s.den := hq
  change 1 * s.den = s.num * a
  rw [Nat.one_mul]
  have h2 : M * s.den = M * (s.num * a) := by
    calc M * s.den = (a * (M / a)) * s.den := by rw [ha_mul]
      _ = a * (sumQuot M bs * s.den) := by rw [hsum, Nat.mul_assoc]
      _ = a * (s.num * M) := by rw [← h1]
      _ = M * (s.num * a) := by grind
  exact Nat.eq_of_mul_eq_mul_left hM h2

/-- Compact verified branch-and-bound certificate for bounding `(U.filter P).length`. -/
inductive RelCert where
  | contra (a : Nat) (bs : List Nat)
  | pack (rels : List (Nat × List Nat))
  | branch (v : Nat) (cIn : RelCert) (cOut : RelCert)

def listNodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(x ∈ xs) && listNodupB xs

theorem listNodupB_sound : ∀ (xs : List Nat), listNodupB xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      unfold listNodupB at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact List.nodup_cons.mpr ⟨h.1, listNodupB_sound xs h.2⟩

def checkRelB (M a : Nat) (bs : List Nat) : Bool :=
  decide (0 < M) && decide (1 ≤ a) && decide (M % a = 0) &&
  listNodupB bs && decide (2 ≤ bs.length) && !(decide (a ∈ bs)) &&
  bs.all (fun x => decide (1 ≤ x) && decide (M % x = 0)) &&
  decide (M / a = sumQuot M bs)

theorem checkRelB_sound {A : Nat → Bool} (huff : UnitFractionFree A)
    (M a : Nat) (bs : List Nat) (h : checkRelB M a bs = true) :
    ¬ (A a = true ∧ ∀ x ∈ bs, A x = true) := by
  unfold checkRelB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
             decide_eq_false_iff_not, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hM, ha1⟩, haM⟩, hnd⟩, hlen⟩, hanot⟩, hall⟩, hsum⟩
  exact relation_forbidden huff M a bs hM ha1 (Nat.dvd_of_mod_eq_zero haM)
    (listNodupB_sound bs hnd) hlen hanot
    (fun x hx => (hall x hx).1) (fun x hx => Nat.dvd_of_mod_eq_zero (hall x hx).2) hsum

/-- Check that a list of relations has pairwise disjoint active sets in `U`
    (with every non-`U` element already forced in `forced`). -/
def checkPackDisjoint (M : Nat) (U forced : List Nat) (used : List Nat) :
    List (Nat × List Nat) → Bool
  | [] => true
  | (a, bs) :: rest =>
      let elems := a :: bs
      let active := elems.filter (fun x => decide (x ∈ U))
      checkRelB M a bs &&
      elems.all (fun x => decide (x ∈ U) || decide (x ∈ forced)) &&
      active.all (fun x => !(decide (x ∈ used))) &&
      checkPackDisjoint M U forced (active ++ used) rest

def checkRelCert (M : Nat) (U forced : List Nat) (bound : Nat) : RelCert → Bool
  | .contra a bs =>
      checkRelB M a bs && (a :: bs).all (fun x => decide (x ∈ forced))
  | .pack rels =>
      decide (forced.length + U.length ≤ bound + rels.length) &&
      checkPackDisjoint M U forced [] rels
  | .branch v cIn cOut =>
      decide (v ∈ U) &&
      checkRelCert M (U.erase v) (v :: forced) bound cIn &&
      checkRelCert M (U.erase v) forced bound cOut

theorem exists_false_of_not_forall (A : Nat → Bool) :
    ∀ (bs : List Nat), ¬ (∀ x ∈ bs, A x = true) → ∃ x ∈ bs, A x = false
  | [], hnot => absurd (fun _ h => by simp at h) hnot
  | y :: ys, hnot => by
      cases hAy : A y
      · exact ⟨y, by simp, hAy⟩
      · have hnotys : ¬ (∀ x ∈ ys, A x = true) := by
          intro hys; apply hnot; intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hAy
          · exact hys x hx'
        rcases exists_false_of_not_forall A ys hnotys with ⟨z, hz, hAz⟩
        exact ⟨z, by simp [hz], hAz⟩

theorem exists_false_in_rel {A : Nat → Bool} (huff : UnitFractionFree A)
    (M a : Nat) (bs : List Nat) (hrel : checkRelB M a bs = true) :
    ∃ x ∈ a :: bs, A x = false := by
  have hforb := checkRelB_sound huff M a bs hrel
  by_cases hAa : A a = true
  · have hnotall : ¬ (∀ x ∈ bs, A x = true) := fun hall => hforb ⟨hAa, hall⟩
    rcases exists_false_of_not_forall A bs hnotall with ⟨x, hx, hAx⟩
    exact ⟨x, by simp [hx], hAx⟩
  · cases hA : A a
    · exact ⟨a, by simp, hA⟩
    · exact absurd hA hAa

theorem filter_len_add_false_count {α : Type} [DecidableEq α] (P : α → Bool) :
    ∀ (xs : List α), (xs.filter P).length + (xs.filter (fun x => !P x)).length = xs.length
  | [] => rfl
  | x :: xs => by
      have ih := filter_len_add_false_count P xs
      cases h : P x <;> simp [h] <;> omega

theorem checkPackDisjoint_sound {A : Nat → Bool} (huff : UnitFractionFree A)
    (M : Nat) (U forced : List Nat) (hU_nd : U.Nodup)
    (hforced : ∀ x ∈ forced, A x = true) :
    ∀ (rels : List (Nat × List Nat)) (used : List Nat),
      checkPackDisjoint M U forced used rels = true →
      rels.length ≤ (U.filter (fun x => !A x && !(decide (x ∈ used)))).length
  | [], _, _ => Nat.zero_le _
  | (a, bs) :: rest, used, h => by
      unfold checkPackDisjoint at h
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                 decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
      rcases h with ⟨⟨⟨hrel, hall⟩, hdisj⟩, hrest⟩
      rcases exists_false_in_rel huff M a bs hrel with ⟨x0, hx0_mem, hx0_false⟩
      have hx0_in_U : x0 ∈ U := by
        rcases hall x0 hx0_mem with hU | hF
        · exact hU
        · have := hforced x0 hF; rw [hx0_false] at this; simp at this
      have hx0_act : x0 ∈ (a :: bs).filter (fun x => decide (x ∈ U)) := by
        rw [List.mem_filter]; exact ⟨hx0_mem, by simp [hx0_in_U]⟩
      have hx0_not_used : x0 ∉ used := hdisj x0 hx0_act
      have ih := checkPackDisjoint_sound huff M U forced hU_nd hforced rest
        ((a :: bs).filter (fun x => decide (x ∈ U)) ++ used) hrest
      have hstrict :
          (U.filter (fun x => !A x && !(decide (x ∈ (a :: bs).filter (fun y => decide (y ∈ U)) ++ used)))).length + 1 ≤
          (U.filter (fun x => !A x && !(decide (x ∈ used)))).length := by
        apply filter_length_strict_of_imp _ _ U x0 hx0_in_U
        · simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
          right; exact List.mem_append_left used hx0_act
        · simp [hx0_false, hx0_not_used]
        · intro x _ hx
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hx ⊢
          exact ⟨hx.1, fun hu => hx.2 (List.mem_append_right _ hu)⟩
      simp only [List.length_cons]
      omega

theorem erase_filter_length (P : Nat → Bool) :
    ∀ (U : List Nat) (v : Nat), U.Nodup → v ∈ U →
      (U.filter P).length = ((U.erase v).filter P).length + if P v then 1 else 0
  | [], _, _, hmem => by simp at hmem
  | x :: xs, v, hnd, hmem => by
      rw [List.nodup_cons] at hnd
      by_cases hxv : x = v
      · subst hxv
        simp only [List.erase_cons_head, List.filter_cons]
        cases P x <;> simp <;> omega
      · have hneB : (x == v) = false := by
          cases h : (x == v)
          · rfl
          · exact absurd (beq_iff_eq.mp h) hxv
        have hv_xs : v ∈ xs := by
          rcases List.mem_cons.mp hmem with rfl | ht
          · exact absurd rfl hxv
          · exact ht
        have ih := erase_filter_length P xs v hnd.2 hv_xs
        simp only [List.erase_cons, hneB, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
        cases P x <;> simp <;> omega

theorem checkRelCert_sound {A : Nat → Bool} (huff : UnitFractionFree A) (M : Nat) :
    ∀ (cert : RelCert) (U forced : List Nat) (bound : Nat),
      U.Nodup →
      (∀ x ∈ forced, A x = true) →
      checkRelCert M U forced bound cert = true →
      forced.length + (U.filter A).length ≤ bound
  | .contra a bs, U, forced, bound, _, hforced, h => by
      unfold checkRelCert at h
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      have hforb := checkRelB_sound huff M a bs h.1
      have hAa : A a = true := hforced a (h.2 a (by simp))
      have hAbs : ∀ x ∈ bs, A x = true := fun x hx => hforced x (h.2 x (by simp [hx]))
      exact absurd ⟨hAa, hAbs⟩ hforb
  | .pack rels, U, forced, bound, hU_nd, hforced, h => by
      unfold checkRelCert at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hpack := checkPackDisjoint_sound huff M U forced hU_nd hforced rels [] h.2
      have hfilt_eq : U.filter (fun x => !A x && !(decide (x ∈ ([] : List Nat)))) = U.filter (fun x => !A x) := by
        congr 1; funext x; simp
      rw [hfilt_eq] at hpack
      have hsum := filter_len_add_false_count A U
      omega
  | .branch v cIn cOut, U, forced, bound, hU_nd, hforced, h => by
      unfold checkRelCert at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨hv_mem, hIn⟩, hOut⟩
      have hU_erase_nd : (U.erase v).Nodup := List.Nodup.erase v hU_nd
      have herase := erase_filter_length A U v hU_nd hv_mem
      cases hAv : A v
      · have ih := checkRelCert_sound huff M cOut (U.erase v) forced bound hU_erase_nd hforced hOut
        simp only [hAv, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at herase
        omega
      · have hforced' : ∀ x ∈ v :: forced, A x = true := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | ht
          · exact hAv
          · exact hforced x ht
        have ih := checkRelCert_sound huff M cIn (U.erase v) (v :: forced) bound hU_erase_nd hforced' hIn
        simp only [hAv, ↓reduceIte] at herase
        simp only [List.length_cons] at ih
        omega

def cert60_d6 : RelCert :=
  .pack [(2, [3, 6])]

def cert60_d20 : RelCert :=
  .branch 12
    (.branch 4
      (.pack [(3, [4, 12]), (4, [6, 12]), (4, [10, 12, 15]), (4, [5, 20])])
      (.branch 3
        (.branch 2
          (.pack [(2, [3, 6]), (2, [3, 10, 15]), (3, [5, 12, 20])])
          (.pack [(3, [5, 12, 20]), (6, [10, 15])]))
        (.branch 15
          (.pack [(6, [10, 15]), (5, [12, 15, 20])])
          (.pack [(2, [5, 6, 12, 20])]))))
    (.branch 6
      (.pack [(2, [3, 6]), (6, [10, 15]), (4, [5, 20])])
      (.pack [(4, [5, 20]), (2, [3, 10, 15])]))

def cert60_d60 : RelCert :=
  .branch 20
    (.branch 60
      (.branch 15
        (.contra 15 [20, 60])
        (.branch 30
          (.contra 20 [30, 60])
          (.branch 12
            (.pack [(10, [12, 60]), (4, [5, 20]), (2, [3, 6])])
            (.pack [(4, [5, 20]), (6, [10, 20, 60])]))))
      (.branch 12
        (.branch 30
          (.contra 12 [20, 30])
          (.branch 4
            (.pack [(3, [4, 12]), (4, [5, 20]), (4, [6, 12]), (4, [10, 12, 15])])
            (.pack [(3, [5, 12, 20]), (6, [10, 15])])))
        (.pack [(4, [5, 20]), (2, [3, 6]), (10, [15, 30])])))
    (.branch 15
      (.branch 10
        (.pack [(6, [10, 15]), (10, [15, 30]), (2, [3, 10, 15]), (10, [12, 60])])
        (.branch 60
          (.pack [(12, [15, 60]), (3, [4, 15, 60]), (5, [6, 30])])
          (.pack [(5, [6, 30]), (3, [4, 12])])))
      (.branch 12
        (.branch 4
          (.pack [(4, [6, 12]), (3, [4, 12]), (10, [12, 60])])
          (.pack [(10, [12, 60]), (2, [3, 6])]))
        (.pack [(2, [3, 6]), (4, [5, 30, 60])])))

theorem cert60_d6_ok : checkRelCert 60 [1, 2, 3, 4, 5, 6] [] 5 cert60_d6 = true := by decide
theorem cert60_d20_ok : checkRelCert 60 [1, 2, 3, 4, 5, 6, 10, 12, 15, 20] [] 6 cert60_d20 = true := by decide
theorem cert60_d60_ok : checkRelCert 60 divs60 [] 7 cert60_d60 = true := by decide

theorem nodup_filter_list (p : Nat → Bool) :
    ∀ (xs : List Nat), xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      rw [List.nodup_cons] at hnd
      have ih := nodup_filter_list p xs hnd.2
      cases hp : p x
      · simp [hp, ih]
      · simp only [List.filter_cons, hp, ↓reduceIte, List.nodup_cons]
        exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, ih⟩

theorem fiber_le_prefix_length (A : Nat → Bool) (N b : Nat) (U : List Nat)
    (hsub : ∀ d ∈ divs60, b * d ≤ N → d ∈ U) :
    fiberCount A divs60 N b ≤ (U.filter (fun d => A (b * d))).length := by
  unfold fiberCount
  have h1 : ∀ (xs : List Nat),
      xs.Nodup →
      (∀ d ∈ xs, b * d ≤ N → d ∈ U) →
      (xs.filter (fun d => decide (b * d ≤ N) && A (b * d))).length ≤
      (U.filter (fun d => A (b * d))).length := by
    intro xs hnd hxs
    have hsub_filt : ∀ d ∈ xs.filter (fun d => decide (b * d ≤ N) && A (b * d)),
        d ∈ U.filter (fun d => A (b * d)) := by
      intro d hd
      rw [List.mem_filter] at hd ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      exact ⟨hxs d hd.1 hd.2.1, hd.2.2⟩
    have hnd_filt : (xs.filter (fun d => decide (b * d ≤ N) && A (b * d))).Nodup :=
      nodup_filter_list _ xs hnd
    -- Bound length of a Nodup sublist by length of containing list
    have hlen_sub : ∀ (l1 l2 : List Nat), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
      intro l1
      induction l1 with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons y ys ihl =>
          intro l2 hnd1 hsub1
          rw [List.nodup_cons] at hnd1
          have hy2 : y ∈ l2 := hsub1 y (by simp)
          have hsub_er : ∀ z ∈ ys, z ∈ l2.erase y := by
            intro z hz
            have hzy : z ≠ y := fun h => hnd1.1 (h ▸ hz)
            rw [List.mem_erase_of_ne hzy]
            exact hsub1 z (by simp [hz])
          have ih := ihl (l2.erase y) hnd1.2 hsub_er
          have her_len : (l2.erase y).length + 1 = l2.length := by
            rw [List.length_erase_of_mem hy2]
            have hpos : 0 < l2.length := List.length_pos_of_mem hy2
            omega
          simp only [List.length_cons]
          omega
    exact hlen_sub _ _ hnd_filt hsub_filt
  exact h1 divs60 (by decide) hsub

theorem fiber_profile_M60 (A : Nat → Bool) (huff : UnitFractionFree A)
    (N b : Nat) (hb : 1 ≤ b) :
    fiberCount A divs60 N b ≤ telescopicEval prof60 N b := by
  have huff_b : UnitFractionFree (fun d => A (b * d)) := unitFractionFree_scale huff b hb
  have hle_filter_len : ∀ U : List Nat, (U.filter (fun d => A (b * d))).length ≤ U.length :=
    fun U => List.length_filter_le _ _
  have h6 : ([1, 2, 3, 4, 5, 6].filter (fun d => A (b * d))).length ≤ 5 := by
    have := checkRelCert_sound huff_b 60 cert60_d6 [1, 2, 3, 4, 5, 6] [] 5 (by decide) (by simp) cert60_d6_ok
    simpa using this
  have h20 : ([1, 2, 3, 4, 5, 6, 10, 12, 15, 20].filter (fun d => A (b * d))).length ≤ 6 := by
    have := checkRelCert_sound huff_b 60 cert60_d20 [1, 2, 3, 4, 5, 6, 10, 12, 15, 20] [] 6 (by decide) (by simp) cert60_d20_ok
    simpa using this
  have h60 : (divs60.filter (fun d => A (b * d))).length ≤ 7 := by
    have := checkRelCert_sound huff_b 60 cert60_d60 divs60 [] 7 (by decide) (by simp) cert60_d60_ok
    simpa using this
  by_cases h30 : b * 30 ≤ N
  · have ht : 7 ≤ telescopicEval prof60 N b := by
      simp only [telescopicEval, prof60]
      have : b * 1 ≤ N := by omega
      have : b * 2 ≤ N := by omega
      have : b * 3 ≤ N := by omega
      have : b * 4 ≤ N := by omega
      have : b * 5 ≤ N := by omega
      have : b * 10 ≤ N := by omega
      simp_all
    exact Nat.le_trans (fiber_le_prefix_length A N b divs60 (fun _ hd _ => hd)) (Nat.le_trans h60 ht)
  · by_cases h10 : b * 10 ≤ N
    · have ht : 6 ≤ telescopicEval prof60 N b := by
        simp only [telescopicEval, prof60]
        have : b * 1 ≤ N := by omega
        have : b * 2 ≤ N := by omega
        have : b * 3 ≤ N := by omega
        have : b * 4 ≤ N := by omega
        have : b * 5 ≤ N := by omega
        simp_all; omega
      have hsub : ∀ d ∈ divs60, b * d ≤ N → d ∈ [1, 2, 3, 4, 5, 6, 10, 12, 15, 20] := by
        intro d hd hbd
        unfold divs60 at hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals (try decide)
        all_goals omega
      exact Nat.le_trans (fiber_le_prefix_length A N b [1, 2, 3, 4, 5, 6, 10, 12, 15, 20] hsub) (Nat.le_trans h20 ht)
    · by_cases h5 : b * 5 ≤ N
      · have ht : 5 ≤ telescopicEval prof60 N b := by
          simp only [telescopicEval, prof60]
          have : b * 1 ≤ N := by omega
          have : b * 2 ≤ N := by omega
          have : b * 3 ≤ N := by omega
          have : b * 4 ≤ N := by omega
          simp_all; omega
        have hsub : ∀ d ∈ divs60, b * d ≤ N → d ∈ [1, 2, 3, 4, 5, 6] := by
          intro d hd hbd
          unfold divs60 at hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals (try decide)
          all_goals omega
        exact Nat.le_trans (fiber_le_prefix_length A N b [1, 2, 3, 4, 5, 6] hsub) (Nat.le_trans h6 ht)
      · by_cases h4 : b * 4 ≤ N
        · have ht : 4 ≤ telescopicEval prof60 N b := by
            simp only [telescopicEval, prof60]
            have : b * 1 ≤ N := by omega
            have : b * 2 ≤ N := by omega
            have : b * 3 ≤ N := by omega
            simp_all; omega
          have hsub : ∀ d ∈ divs60, b * d ≤ N → d ∈ [1, 2, 3, 4] := by
            intro d hd hbd
            unfold divs60 at hd
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals (try decide)
            all_goals omega
          exact Nat.le_trans (fiber_le_prefix_length A N b [1, 2, 3, 4] hsub) (Nat.le_trans (hle_filter_len _) ht)
        · by_cases h3 : b * 3 ≤ N
          · have ht : 3 ≤ telescopicEval prof60 N b := by
              simp only [telescopicEval, prof60]
              have : b * 1 ≤ N := by omega
              have : b * 2 ≤ N := by omega
              simp_all; omega
            have hsub : ∀ d ∈ divs60, b * d ≤ N → d ∈ [1, 2, 3] := by
              intro d hd hbd
              unfold divs60 at hd
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals (try decide)
              all_goals omega
            exact Nat.le_trans (fiber_le_prefix_length A N b [1, 2, 3] hsub) (Nat.le_trans (hle_filter_len _) ht)
          · by_cases h2 : b * 2 ≤ N
            · have ht : 2 ≤ telescopicEval prof60 N b := by
                simp only [telescopicEval, prof60]
                have : b * 1 ≤ N := by omega
                simp_all; omega
              have hsub : ∀ d ∈ divs60, b * d ≤ N → d ∈ [1, 2] := by
                intro d hd hbd
                unfold divs60 at hd
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
                rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                all_goals (try decide)
                all_goals omega
              exact Nat.le_trans (fiber_le_prefix_length A N b [1, 2] hsub) (Nat.le_trans (hle_filter_len _) ht)
            · by_cases h1 : b * 1 ≤ N
              · have ht : 1 ≤ telescopicEval prof60 N b := by
                  simp only [telescopicEval, prof60]
                  simp_all
                have hsub : ∀ d ∈ divs60, b * d ≤ N → d ∈ [1] := by
                  intro d hd hbd
                  unfold divs60 at hd
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
                  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  all_goals (try decide)
                  all_goals omega
                exact Nat.le_trans (fiber_le_prefix_length A N b [1] hsub) (Nat.le_trans (hle_filter_len _) ht)
              · have hsub : ∀ d ∈ divs60, b * d ≤ N → d ∈ ([] : List Nat) := by
                  intro d hd hbd
                  unfold divs60 at hd
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
                  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  all_goals omega
                have h0 := fiber_le_prefix_length A N b [] hsub
                simp only [List.filter_nil, List.length_nil] at h0
                exact Nat.le_trans h0 (Nat.zero_le _)

/-- End-to-End Erdős #301 Asymptotic Upper Density Theorem for M = 60:
    `∀ A, UnitFractionFree A → HasAsymptoticUpperDensityLe A 145 168`. -/
theorem erdos301_asymptotic_upper_density_M60
    (A : Nat → Bool) (huff : UnitFractionFree A) :
    HasAsymptoticUpperDensityLe A 145 168 := by
  have hraw := divisor_block_asymptotic_upper_density A base60_3 divs60 prof60
    5 14 60 (fun N => 224 * (logSteps 2 (by omega) N) ^ 3)
    (by omega) (by omega)
    (by intro d hd; unfold divs60 at hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    (by intro p hp; unfold prof60 at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by decide⟩)
    decomp_M60
    (fun N b hb _ _ => fiber_profile_M60 A huff N b hb)
    countUpTo_base60_3_bound
    (fun X Y hle => Nat.mul_le_mul_left 224
      (Nat.pow_le_pow_left (logSteps_mono 2 (by omega) X Y hle) 3))
    (fun C => by
      rcases polylog_sublinear 3 (C * 224) with ⟨N0, hN0⟩
      exact ⟨N0, fun N hN => by have := hN0 N hN; grind⟩)
  exact hasAsymptoticUpperDensityLe_mono_rat hraw (by omega) (by decide)

end AsymptoticDensityLimit

#print axioms AsymptoticDensityLimit.asymptotic_upper_density_of_linear_bound
#print axioms AsymptoticDensityLimit.asymptotic_upper_density_of_sublinear_error
#print axioms AsymptoticDensityLimit.polylog_sublinear
#print axioms AsymptoticDensityLimit.coprime_count_linear_bound
#print axioms AsymptoticDensityLimit.abel_summation_fiber_bound
#print axioms AsymptoticDensityLimit.coveredByMod_periodic_sq
#print axioms AsymptoticDensityLimit.divisor_block_linear_bound
#print axioms AsymptoticDensityLimit.divisor_block_linear_bound_sq
#print axioms AsymptoticDensityLimit.divisor_block_asymptotic_upper_density
#print axioms AsymptoticDensityLimit.erdos301_linear_bound_M12_coprime
#print axioms AsymptoticDensityLimit.erdos301_asymptotic_upper_density_M12_twoTerm
#print axioms AsymptoticDensityLimit.erdos301_asymptotic_upper_density_M12
#print axioms AsymptoticDensityLimit.erdos301_asymptotic_upper_density_M60
