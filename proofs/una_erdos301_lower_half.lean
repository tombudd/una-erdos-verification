/-
  UNA-1 AMDR-001 Milestone 1 — Machine-Checked Lean 4 Proof of Erdős Problem 301 Lower-Half Bound
  Theorem: For every N : Nat, the upper-half set A_N = {x : N/2 < x ≤ N} has
    - |A_N| = N - N/2 ≥ N/2 (exact cardinality, duplicate-free),
    - every element in {1, ..., N}, and
    - NO relation 1/a = Σ_{b ∈ bs} 1/b for any a ∈ A_N and any list bs ⊆ A_N with bs.length ≥ 2.

  Zero sorry, zero custom axioms, pure core Lean 4 kernel verification.
-/

namespace UNAErdos301

/-- Exact positive rational number p / q with q > 0. -/
structure PosRat where
  num : Nat
  den : Nat
  den_pos : 0 < den

def PosRat.zero : PosRat := ⟨0, 1, by decide⟩

def PosRat.unit (n : Nat) (hn : 0 < n) : PosRat := ⟨1, n, hn⟩

def PosRat.add (x y : PosRat) : PosRat :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def PosRat.eqv (x y : PosRat) : Prop := x.num * y.den = y.num * x.den

def PosRat.le (x y : PosRat) : Prop := x.num * y.den ≤ y.num * x.den

def PosRat.lt (x y : PosRat) : Prop := x.num * y.den < y.num * x.den

theorem PosRat.not_eqv_of_lt {x y : PosRat} (h : PosRat.lt x y) : ¬ PosRat.eqv x y := by
  unfold PosRat.lt PosRat.eqv at *
  omega

theorem PosRat.lt_of_lt_of_le {x y z : PosRat} (h1 : PosRat.lt x y) (h2 : PosRat.le y z) :
    PosRat.lt x z := by
  unfold PosRat.lt PosRat.le at *
  have hy : 0 < y.den := y.den_pos
  have h1' : x.num * y.den * z.den < y.num * x.den * z.den :=
    Nat.mul_lt_mul_of_pos_right h1 z.den_pos
  have h2' : y.num * z.den * x.den ≤ z.num * y.den * x.den :=
    Nat.mul_le_mul_right x.den h2
  have hchain : x.num * z.den * y.den < z.num * x.den * y.den := by
    have ha : x.num * y.den * z.den = x.num * z.den * y.den := by grind
    have hb : y.num * x.den * z.den = y.num * z.den * x.den := by grind
    have hc : z.num * y.den * x.den = z.num * x.den * y.den := by grind
    omega
  exact Nat.lt_of_mul_lt_mul_right hchain

theorem PosRat.add_le_add {a b c d : PosRat} (h1 : PosRat.le a b) (h2 : PosRat.le c d) :
    PosRat.le (PosRat.add a c) (PosRat.add b d) := by
  unfold PosRat.le PosRat.add at *
  have h1' : a.num * b.den * (c.den * d.den) ≤ b.num * a.den * (c.den * d.den) :=
    Nat.mul_le_mul_right (c.den * d.den) h1
  have h2' : c.num * d.den * (a.den * b.den) ≤ d.num * c.den * (a.den * b.den) :=
    Nat.mul_le_mul_right (a.den * b.den) h2
  have hsum :
      a.num * b.den * (c.den * d.den) + c.num * d.den * (a.den * b.den) ≤
      b.num * a.den * (c.den * d.den) + d.num * c.den * (a.den * b.den) :=
    Nat.add_le_add h1' h2'
  have hl : (a.num * c.den + c.num * a.den) * (b.den * d.den) =
      a.num * b.den * (c.den * d.den) + c.num * d.den * (a.den * b.den) := by grind
  have hr : (b.num * d.den + d.num * b.den) * (a.den * c.den) =
      b.num * a.den * (c.den * d.den) + d.num * c.den * (a.den * b.den) := by grind
  dsimp only
  omega

/-- Exact rational sum Σ_{b ∈ bs} (1 / b) for a list of positive natural numbers. -/
def sumUnits : (bs : List Nat) → (∀ b ∈ bs, 0 < b) → PosRat
  | [], _ => PosRat.zero
  | b :: rest, hpos =>
      PosRat.add
        (PosRat.unit b (hpos b (by simp)))
        (sumUnits rest (fun x hx => hpos x (by simp [hx])))

/-- Key Lemma: If every b ∈ bs satisfies 0 < b ≤ N, then Σ_{b ∈ bs} (1/b) ≥ bs.length / N. -/
theorem sumUnits_ge_len_div_N (N : Nat) (hN : 0 < N) :
    ∀ (bs : List Nat) (hpos : ∀ b ∈ bs, 0 < b) (_ : ∀ b ∈ bs, b ≤ N),
      PosRat.le ⟨bs.length, N, hN⟩ (sumUnits bs hpos)
  | [], _, _ => by
      unfold PosRat.le sumUnits PosRat.zero
      simp
  | b :: rest, hpos, hle => by
      have ih := sumUnits_ge_len_div_N N hN rest
        (fun x hx => hpos x (by simp [hx]))
        (fun x hx => hle x (by simp [hx]))
      have hb_le : PosRat.le ⟨1, N, hN⟩ (PosRat.unit b (hpos b (by simp))) := by
        unfold PosRat.le PosRat.unit
        have hbN : b ≤ N := hle b (by simp)
        simpa using hbN
      have hcomb := PosRat.add_le_add hb_le ih
      have hleft : PosRat.le ⟨(b :: rest).length, N, hN⟩
          (PosRat.add ⟨1, N, hN⟩ ⟨rest.length, N, hN⟩) := by
        unfold PosRat.le PosRat.add
        simp only [List.length_cons]
        grind
      -- Transitivity via direct multiplication
      unfold sumUnits
      unfold PosRat.le at hleft hcomb ⊢
      dsimp only at hleft hcomb ⊢
      have hstep :
          (b :: rest).length * (PosRat.add ⟨1, N, hN⟩ ⟨rest.length, N, hN⟩).den *
            (PosRat.add (PosRat.unit b (hpos b (by simp)))
              (sumUnits rest (fun x hx => hpos x (by simp [hx])))).den ≤
          (PosRat.add (PosRat.unit b (hpos b (by simp)))
            (sumUnits rest (fun x hx => hpos x (by simp [hx])))).num * N *
            (PosRat.add ⟨1, N, hN⟩ ⟨rest.length, N, hN⟩).den := by
        have ha := Nat.mul_le_mul_right
          (PosRat.add (PosRat.unit b (hpos b (by simp)))
            (sumUnits rest (fun x hx => hpos x (by simp [hx])))).den hleft
        have hb := Nat.mul_le_mul_right N hcomb
        have hre1 : (PosRat.add ⟨1, N, hN⟩ ⟨rest.length, N, hN⟩).num * N *
            (PosRat.add (PosRat.unit b (hpos b (by simp)))
              (sumUnits rest (fun x hx => hpos x (by simp [hx])))).den =
          (PosRat.add ⟨1, N, hN⟩ ⟨rest.length, N, hN⟩).num *
            (PosRat.add (PosRat.unit b (hpos b (by simp)))
              (sumUnits rest (fun x hx => hpos x (by simp [hx])))).den * N := by grind
        have hre3 : (PosRat.add (PosRat.unit b (hpos b (by simp)))
              (sumUnits rest (fun x hx => hpos x (by simp [hx])))).num *
            (PosRat.add ⟨1, N, hN⟩ ⟨rest.length, N, hN⟩).den * N =
          (PosRat.add (PosRat.unit b (hpos b (by simp)))
              (sumUnits rest (fun x hx => hpos x (by simp [hx])))).num * N *
            (PosRat.add ⟨1, N, hN⟩ ⟨rest.length, N, hN⟩).den := by grind
        omega
      have hre2 :
          (b :: rest).length * (PosRat.add ⟨1, N, hN⟩ ⟨rest.length, N, hN⟩).den *
            (PosRat.add (PosRat.unit b (hpos b (by simp)))
              (sumUnits rest (fun x hx => hpos x (by simp [hx])))).den =
          (b :: rest).length *
            (PosRat.add (PosRat.unit b (hpos b (by simp)))
              (sumUnits rest (fun x hx => hpos x (by simp [hx])))).den *
            (PosRat.add ⟨1, N, hN⟩ ⟨rest.length, N, hN⟩).den := by grind
      rw [hre2] at hstep
      exact Nat.le_of_mul_le_mul_right hstep (PosRat.add ⟨1, N, hN⟩ ⟨rest.length, N, hN⟩).den_pos

/-- Explicit upper-half construction: A_N = [N/2 + 1, ..., N]. -/
def upperHalf (N : Nat) : List Nat :=
  List.range' (N / 2 + 1) (N - N / 2)

theorem upperHalf_length (N : Nat) : (upperHalf N).length = N - N / 2 := by
  unfold upperHalf
  simp

theorem upperHalf_ge_half (N : Nat) : N / 2 ≤ (upperHalf N).length := by
  rw [upperHalf_length]
  omega

theorem upperHalf_nodup (N : Nat) : (upperHalf N).Nodup := by
  unfold upperHalf
  exact List.nodup_range'

theorem upperHalf_bounds (N x : Nat) (hx : x ∈ upperHalf N) :
    0 < x ∧ N / 2 < x ∧ x ≤ N := by
  unfold upperHalf at hx
  rw [List.mem_range'] at hx
  rcases hx with ⟨i, hi, rfl⟩
  omega

/-- Main Theorem (Erdős Problem 301 Lower-Half Milestone):
    For every N : Nat, the upper-half set A_N = upperHalf N satisfies:
    1. A_N is duplicate-free (Nodup),
    2. |A_N| ≥ N/2 (exact cardinality N - N/2),
    3. Every element lies in {1, ..., N}, and
    4. For every a ∈ A_N and every list bs of ≥ 2 elements from A_N,
       1/a ≠ Σ_{b ∈ bs} 1/b (in fact 1/a < Σ_{b ∈ bs} 1/b strictly). -/
theorem erdos_301_lower_half (N : Nat) :
    (upperHalf N).Nodup ∧
    N / 2 ≤ (upperHalf N).length ∧
    (∀ x ∈ upperHalf N, 1 ≤ x ∧ x ≤ N) ∧
    (∀ (a : Nat) (ha : a ∈ upperHalf N) (bs : List Nat) (hbs : ∀ b ∈ bs, b ∈ upperHalf N),
      2 ≤ bs.length →
      ¬ PosRat.eqv
          (PosRat.unit a (upperHalf_bounds N a ha).1)
          (sumUnits bs (fun b hb => (upperHalf_bounds N b (hbs b hb)).1))) := by
  refine ⟨upperHalf_nodup N, upperHalf_ge_half N, ?_, ?_⟩
  · intro x hx
    have hb := upperHalf_bounds N x hx
    omega
  · intro a ha bs hbs hlen
    have ha_b := upperHalf_bounds N a ha
    have hN : 0 < N := by omega
    have hlt : PosRat.lt (PosRat.unit a ha_b.1) ⟨bs.length, N, hN⟩ := by
      unfold PosRat.lt PosRat.unit
      dsimp only
      have h2a : N < 2 * a := by omega
      have hba : 2 * a ≤ bs.length * a := Nat.mul_le_mul_right a hlen
      omega
    have hle : PosRat.le ⟨bs.length, N, hN⟩
        (sumUnits bs (fun b hb => (upperHalf_bounds N b (hbs b hb)).1)) :=
      sumUnits_ge_len_div_N N hN bs
        (fun b hb => (upperHalf_bounds N b (hbs b hb)).1)
        (fun b hb => (upperHalf_bounds N b (hbs b hb)).2.2)
    exact PosRat.not_eqv_of_lt (PosRat.lt_of_lt_of_le hlt hle)

end UNAErdos301

#print axioms UNAErdos301.erdos_301_lower_half
