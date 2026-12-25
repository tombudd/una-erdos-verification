/-!
UNA-1 Unified Parametric Scale-Invariant Density Kernel (Standalone Lean 4.32.2)
================================================================================
Serendipitous cross-problem unification: ONE parametric theorem proves complete,
end-to-end finite-N upper density bounds

    ∀ A, IsFree A → ∀ N, boundDen * countRange A N ≤ boundNum * N + boundErr

for ANY scale-invariant forbidden relation `IsFree : (Nat → Bool) → Prop`
satisfying `∀ A, IsFree A → ∀ r > 0, IsFree (fun d => A (d * r))`.

Instantiated end-to-end in this single file for FOUR open density problems:
  1. Open Erdős #302 (`Is302Free`:  no 1/a = 1/b + 1/c)               -> ≤ 0.91411187
  2. Open Erdős #327 (`Is327Free`:  no (a + b) | (a * b))             -> ≤ 0.83825699
  3. Open GP3-Free   (`IsGP3Free`:  no 3-term geometric progression)  -> ≤ 0.86478231
  4. Open HP3-Free   (`IsHP3Free`:  no 3-term harmonic progression)   -> ≤ 0.90011338

Lean 4.32.2 (`Init` only): zero Mathlib, zero `sorry`, zero `native_decide`,
strictly core axioms `[propext, Quot.sound]`.
Developed with Google Antigravity assistance; verified directly by Lean 4.32.2.
-/

namespace UNA1UnifiedDensityKernel

/-! ### Part 1: Core Counting, Drop & List Helpers -/

def b2n (b : Bool) : Nat := if b then 1 else 0
def dropVal (S : Nat → Bool) (x : Nat) : Nat := if S x then 0 else 1

theorem b2n_add_dropVal (S : Nat → Bool) (x : Nat) : b2n (S x) + dropVal S x = 1 := by
  cases h : S x <;> simp [b2n, dropVal, h]

def dropList (S : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => dropVal S x + dropList S xs

theorem dropList_append (S : Nat → Bool) :
    ∀ xs ys : List Nat, dropList S (xs ++ ys) = dropList S xs + dropList S ys
  | [], _ => by simp [dropList]
  | x :: rest, ys => by simp only [List.cons_append, dropList, dropList_append S rest ys]; omega

def countRange (A : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countRange A n + b2n (A (n + 1))

def dropRange (A : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => dropRange A n + dropVal A (n + 1)

theorem countRange_add_dropRange (A : Nat → Bool) :
    ∀ N : Nat, countRange A N + dropRange A N = N
  | 0 => rfl
  | n + 1 => by
    have h1 := b2n_add_dropVal A (n + 1)
    have ih := countRange_add_dropRange A n
    simp only [countRange, dropRange]
    omega

theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: rest, h => by
    have ⟨hni, hnr⟩ := List.nodup_cons.mp h
    have ih := nodup_filter p hnr
    simp only [List.filter_cons]
    cases p x
    · exact ih
    · refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro hm
      exact hni (List.mem_filter.mp hm).1

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: rest, h => by
    have ⟨hni, hnr⟩ := List.nodup_cons.mp h
    simp only [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, nodup_map_inj hinj hnr⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
    exact hni (hinj y x hfy ▸ hy)

/-! ### Part 2: 7-Smooth / 7-Rough Factorization (`Q = 210`, `phiQ = 48`) -/

def Q : Nat := 210
def phiQ : Nat := 48

def isRough (n : Nat) : Bool :=
  (n % 2 != 0) && (n % 3 != 0) && (n % 5 != 0) && (n % 7 != 0)

/-- Structural fuel-bounded prime stripper (reduces directly inside `decide`). -/
def stripFuel (p : Nat) : Nat → Nat → Nat × Nat
  | 0, n => (1, n)
  | fuel + 1, n =>
    if n % p == 0 then
      let (s, r) := stripFuel p fuel (n / p)
      (s * p, r)
    else (1, n)

theorem stripFuel_mul (p : Nat) (hp : 0 < p) :
    ∀ (fuel n : Nat), (stripFuel p fuel n).1 * (stripFuel p fuel n).2 = n
  | 0, n => Nat.one_mul n
  | fuel + 1, n => by
    unfold stripFuel
    split
    · next hdiv =>
      have hmod : n % p = 0 := beq_iff_eq.mp hdiv
      have ih := stripFuel_mul p hp fuel (n / p)
      have hmul : (n / p) * p = n := by
        have := Nat.div_add_mod n p
        rw [hmod, Nat.add_zero, Nat.mul_comm] at this
        exact this
      simp only []
      rw [Nat.mul_right_comm, ih, hmul]
    · exact Nat.one_mul n

def isSmooth (d : Nat) : Bool :=
  let (_, r2) := stripFuel 2 10 d
  let (_, r3) := stripFuel 3 8 r2
  let (_, r5) := stripFuel 5 6 r3
  let (_, r7) := stripFuel 7 5 r5
  decide (0 < d) && (r7 == 1)

def countRough : Nat → Nat
  | 0 => 0
  | n + 1 => countRough n + b2n (isRough (n + 1))

theorem isRough_add_Q (n : Nat) : isRough (n + Q) = isRough n := by
  unfold isRough Q
  have h2 : (n + 210) % 2 = n % 2 := by omega
  have h3 : (n + 210) % 3 = n % 3 := by omega
  have h5 : (n + 210) % 5 = n % 5 := by omega
  have h7 : (n + 210) % 7 = n % 7 := by omega
  rw [h2, h3, h5, h7]

def countRoughChunk : Nat → Nat → Nat
  | _, 0 => 0
  | base, k + 1 => countRoughChunk base k + b2n (isRough (base + k + 1))

theorem countRough_add_chunk (base : Nat) :
    ∀ k : Nat, countRough (base + k) = countRough base + countRoughChunk base k
  | 0 => by simp [countRoughChunk]
  | k + 1 => by
    have ih := countRough_add_chunk base k
    have h1 : base + (k + 1) = (base + k) + 1 := by omega
    rw [h1, countRough, ih, countRoughChunk]
    omega

theorem countRough_Q : countRough Q = phiQ := by
  have h1 : countRough 35 = 8 := by decide
  have h2 : countRoughChunk 35 35 = 8 := by decide
  have h3 : countRoughChunk 70 35 = 8 := by decide
  have h4 : countRoughChunk 105 35 = 8 := by decide
  have h5 : countRoughChunk 140 35 = 8 := by decide
  have h6 : countRoughChunk 175 35 = 8 := by decide
  have c1 := countRough_add_chunk 35 35
  have c2 := countRough_add_chunk 70 35
  have c3 := countRough_add_chunk 105 35
  have c4 := countRough_add_chunk 140 35
  have c5 := countRough_add_chunk 175 35
  unfold Q phiQ
  have e5 : countRough 210 = countRough 175 + countRoughChunk 175 35 := c5
  have e4 : countRough 175 = countRough 140 + countRoughChunk 140 35 := c4
  have e3 : countRough 140 = countRough 105 + countRoughChunk 105 35 := c3
  have e2 : countRough 105 = countRough 70 + countRoughChunk 70 35 := c2
  have e1 : countRough 70 = countRough 35 + countRoughChunk 35 35 := c1
  omega

theorem countRough_add_Q : ∀ n : Nat, countRough (n + Q) = countRough n + phiQ
  | 0 => by simp [countRough, countRough_Q]
  | n + 1 => by
    have ih := countRough_add_Q n
    have h1 : n + 1 + Q = (n + Q) + 1 := by omega
    rw [h1, countRough, countRough, ih, ← h1, isRough_add_Q (n + 1)]
    omega

theorem countRough_mul_Q : ∀ k : Nat, countRough (k * Q) = k * phiQ
  | 0 => rfl
  | k + 1 => by
    rw [Nat.add_mul, Nat.one_mul, countRough_add_Q, countRough_mul_Q k, Nat.add_mul, Nat.one_mul]

theorem countRough_mono : ∀ {a b : Nat}, a ≤ b → countRough a ≤ countRough b := by
  intro a b hab
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [countRough]; omega

theorem countRough_lower (M : Nat) : phiQ * M ≤ Q * countRough M + phiQ * Q := by
  have hdiv : (M / Q) * Q ≤ M := by
    have := Nat.div_add_mod M Q
    rw [Nat.mul_comm] at this
    omega
  have hle := countRough_mono hdiv
  rw [countRough_mul_Q] at hle
  have hmul : Q * (M / Q * phiQ) ≤ Q * countRough M := Nat.mul_le_mul_left Q hle
  have hq : M ≤ (M / Q) * Q + Q := by
    have hmod := Nat.mod_lt M (show 0 < Q by decide)
    have hdm := Nat.div_add_mod M Q
    rw [Nat.mul_comm] at hdm
    omega
  have h2 := Nat.mul_le_mul_left phiQ hq
  rw [Nat.mul_add] at h2
  have hcomm : phiQ * ((M / Q) * Q) = Q * (M / Q * phiQ) := by
    rw [Nat.mul_comm phiQ, Nat.mul_assoc, Nat.mul_comm Q phiQ, ← Nat.mul_assoc, Nat.mul_comm (M / Q * phiQ) Q]
  omega

theorem countRough_div_lower (d N : Nat) (hd : 0 < d) :
    phiQ * N ≤ d * Q * countRough (N / d) + phiQ * d * (Q + 1) := by
  have h1 := countRough_lower (N / d)
  have h2 := Nat.mul_le_mul_left d h1
  have hN : N ≤ d * (N / d) + d := by
    have hdm := Nat.div_add_mod N d
    have hlt := Nat.mod_lt N hd
    omega
  have h3 := Nat.mul_le_mul_left phiQ hN
  rw [Nat.mul_add] at h2 h3
  have ha : phiQ * (d * (N / d)) = d * (phiQ * (N / d)) := by rw [Nat.mul_left_comm]
  have hb : d * (Q * countRough (N / d)) = d * Q * countRough (N / d) := by rw [Nat.mul_assoc]
  have hc : d * (phiQ * Q) + phiQ * d = phiQ * d * (Q + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d (phiQ * Q), Nat.mul_assoc, Nat.mul_comm Q d, ← Nat.mul_assoc]
  omega

/-! ### Part 3: Smooth-Rough Coprimality & Unique Product Decomposition -/

theorem gcd_one_of_isRough_prime (p r : Nat) (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7)
    (hr : isRough r = true) : Nat.gcd p r = 1 := by
  unfold isRough at hr
  simp only [Bool.and_eq_true, bne_iff_ne] at hr
  have h2 : r % 2 ≠ 0 := hr.1.1.1
  have h3 : r % 3 ≠ 0 := hr.1.1.2
  have h5 : r % 5 ≠ 0 := hr.1.2
  have h7 : r % 7 ≠ 0 := hr.2
  rcases hp with rfl | rfl | rfl | rfl
  · rw [Nat.gcd_rec]; have : r % 2 = 1 := by omega
    rw [this]; decide
  · rw [Nat.gcd_rec]; have : r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases this with h | h <;> rw [h] <;> decide
  · rw [Nat.gcd_rec]
    have : r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  · rw [Nat.gcd_rec]
    have : r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 3 ∨ r % 7 = 4 ∨ r % 7 = 5 ∨ r % 7 = 6 := by omega
    rcases this with h | h | h | h | h | h <;> rw [h] <;> decide

theorem coprime_of_stripFuel (r : Nat) (hr : isRough r = true)
    (p : Nat) (hpp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) :
    ∀ (fuel n : Nat), Nat.gcd (stripFuel p fuel n).1 r = 1
  | 0, _ => Nat.gcd_one_left r
  | fuel + 1, n => by
    unfold stripFuel
    split
    · have h1 := coprime_of_stripFuel r hr p hpp fuel (n / p)
      have h2 := gcd_one_of_isRough_prime p r hpp hr
      exact Nat.Coprime.mul_left h1 h2
    · exact Nat.gcd_one_left r

theorem coprime_of_isSmooth_isRough {d r : Nat} (hd : isSmooth d = true) (hr : isRough r = true) :
    Nat.gcd d r = 1 := by
  unfold isSmooth at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  have hm2 := stripFuel_mul 2 (by decide) 10 d
  have hm3 := stripFuel_mul 3 (by decide) 8 (stripFuel 2 10 d).2
  have hm5 := stripFuel_mul 5 (by decide) 6 (stripFuel 3 8 (stripFuel 2 10 d).2).2
  have hm7 := stripFuel_mul 7 (by decide) 5 (stripFuel 5 6 (stripFuel 3 8 (stripFuel 2 10 d).2).2).2
  rw [hd.2, Nat.mul_one] at hm7
  let r2 := (stripFuel 2 10 d).2
  let r3 := (stripFuel 3 8 r2).2
  let r5 := (stripFuel 5 6 r3).2
  have hc2 := coprime_of_stripFuel r hr 2 (Or.inl rfl) 10 d
  have hc3 := coprime_of_stripFuel r hr 3 (Or.inr (Or.inl rfl)) 8 r2
  have hc5 := coprime_of_stripFuel r hr 5 (Or.inr (Or.inr (Or.inl rfl))) 6 r3
  have hc7 := coprime_of_stripFuel r hr 7 (Or.inr (Or.inr (Or.inr rfl))) 5 r5
  have hmul : (stripFuel 2 10 d).1 *
      ((stripFuel 3 8 r2).1 *
       ((stripFuel 5 6 r3).1 *
        (stripFuel 7 5 r5).1)) = d := by
    rw [hm7, hm5, hm3, hm2]
  rw [← hmul]
  exact Nat.Coprime.mul_left hc2 (Nat.Coprime.mul_left hc3 (Nat.Coprime.mul_left hc5 hc7))

theorem smooth_rough_mul_eq {d1 d2 r1 r2 : Nat}
    (hd1 : isSmooth d1 = true) (hd2 : isSmooth d2 = true)
    (hr1 : isRough r1 = true) (hr2 : isRough r2 = true)
    (heq : d1 * r1 = d2 * r2) : d1 = d2 ∧ r1 = r2 := by
  have hc1 := coprime_of_isSmooth_isRough hd1 hr2
  have hc2 := coprime_of_isSmooth_isRough hd2 hr1
  have h1 : d1 ∣ d2 := Nat.Coprime.dvd_of_dvd_mul_right hc1 ⟨r1, heq.symm⟩
  have h2 : d2 ∣ d1 := Nat.Coprime.dvd_of_dvd_mul_right hc2 ⟨r2, heq⟩
  have hdeq : d1 = d2 := Nat.dvd_antisymm h1 h2
  have hdpos : 0 < d1 := by
    unfold isSmooth at hd1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd1
    exact hd1.1
  subst hdeq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hdpos heq⟩

/-! ### Part 4: Master Parametric Disjoint-Witness Upper Density Theorem -/

def ScaleInvariant (IsFree : (Nat → Bool) → Prop) : Prop :=
  ∀ A, IsFree A → ∀ r : Nat, 0 < r → IsFree (fun d => A (d * r))

def WitnessSound (IsFree : (Nat → Bool) → Prop) (validW : List Nat → Bool) : Prop :=
  ∀ S, IsFree S → ∀ w, validW w = true → 1 ≤ dropList S w

theorem dropVal_range_ge_list (A : Nat → Bool) (N : Nat) :
    ∀ (xs : List Nat), xs.Nodup → (∀ x ∈ xs, 0 < x ∧ x ≤ N) →
      dropList A xs ≤ dropRange A N := by
  intro xs hnd hbd
  induction N generalizing xs with
  | zero =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons x _ =>
      have ⟨hpos, hle⟩ := hbd x List.mem_cons_self
      omega
  | succ m ih =>
    have hsplit : ∀ l : List Nat, (∀ x ∈ l, 0 < x ∧ x ≤ m + 1) →
        dropList A l = dropList A (l.filter (fun x => decide (x ≤ m))) +
                       dropList A (l.filter (fun x => decide (x = m + 1))) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons y yr ihl =>
        have ⟨hypos, hyle⟩ := hl y List.mem_cons_self
        have ihl' := ihl (fun z hz => hl z (List.mem_cons_of_mem y hz))
        by_cases h1 : y ≤ m
        · have hne : y ≠ m + 1 := by omega
          simp only [List.filter_cons, decide_eq_true h1, decide_eq_false hne,
            Bool.false_eq_true, ↓reduceIte, dropList, ihl']
          omega
        · have heq : y = m + 1 := by omega
          simp only [List.filter_cons, decide_eq_false h1, decide_eq_true heq,
            Bool.false_eq_true, ↓reduceIte, dropList, ihl']
          omega
    have hnd_lo : (xs.filter (fun x => decide (x ≤ m))).Nodup := nodup_filter _ hnd
    have hnd_hi : (xs.filter (fun x => decide (x = m + 1))).Nodup := nodup_filter _ hnd
    have hbd_lo : ∀ x ∈ xs.filter (fun x => decide (x ≤ m)), 0 < x ∧ x ≤ m := by
      intro x hx
      rw [List.mem_filter] at hx
      exact ⟨(hbd x hx.1).1, of_decide_eq_true hx.2⟩
    have hlo := ih (xs.filter (fun x => decide (x ≤ m))) hnd_lo hbd_lo
    have hhi : dropList A (xs.filter (fun x => decide (x = m + 1))) ≤ dropVal A (m + 1) := by
      cases hxs : xs.filter (fun x => decide (x = m + 1)) with
      | nil => exact Nat.zero_le _
      | cons y yr =>
        have hy_mem : y ∈ xs.filter (fun x => decide (x = m + 1)) := hxs ▸ List.mem_cons_self
        rw [List.mem_filter] at hy_mem
        have hyeq : y = m + 1 := of_decide_eq_true hy_mem.2
        cases yr with
        | nil => simp [dropList, hyeq]
        | cons z _ =>
          have hz_mem : z ∈ xs.filter (fun x => decide (x = m + 1)) :=
            hxs ▸ List.mem_cons_of_mem y List.mem_cons_self
          rw [List.mem_filter] at hz_mem
          have hzeq : z = m + 1 := of_decide_eq_true hz_mem.2
          rw [hxs] at hnd_hi
          have hne := (List.nodup_cons.mp hnd_hi).1
          exact False.elim (hne (by rw [hyeq, ← hzeq]; exact List.mem_cons_self))
    rw [hsplit xs hbd]
    simp only [dropRange]
    omega

def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

theorem mem_le_listMax {x : Nat} : ∀ {xs : List Nat}, x ∈ xs → x ≤ listMax xs
  | [], h => by cases h
  | _ :: _, h => by
    cases h with
    | head => exact Nat.le_max_left _ _
    | tail _ hm => exact Nat.le_trans (mem_le_listMax hm) (Nat.le_max_right _ _)

def nodupBool : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && nodupBool xs

theorem nodupBool_sound : ∀ xs : List Nat, nodupBool xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: rest, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodupBool_sound rest h.2⟩
    intro hm
    have he : rest.elem x = true := List.elem_eq_true_of_mem hm
    rw [he] at h
    cases h.1

def checkBundle (validW : List Nat → Bool) (ws : List (List Nat)) : Bool :=
  ws.all (fun w => validW w && w.all isSmooth) && nodupBool ws.flatten

def roughList : Nat → List Nat
  | 0 => []
  | n + 1 => if isRough (n + 1) then (n + 1) :: roughList n else roughList n

theorem roughList_length : ∀ M : Nat, (roughList M).length = countRough M
  | 0 => rfl
  | n + 1 => by
    simp only [roughList, countRough]
    cases isRough (n + 1) <;> simp [b2n, roughList_length n] <;> omega

theorem roughList_mem : ∀ {M r : Nat}, r ∈ roughList M → 0 < r ∧ r ≤ M ∧ isRough r = true
  | 0, _, h => by cases h
  | n + 1, _, h => by
    simp only [roughList] at h
    cases hr : isRough (n + 1)
    · rw [hr] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have ⟨h1, h2, h3⟩ := roughList_mem h
      exact ⟨h1, by omega, h3⟩
    · rw [hr] at h; simp only [↓reduceIte] at h
      cases h with
      | head => exact ⟨Nat.succ_pos n, Nat.le_refl _, hr⟩
      | tail _ hm =>
        have ⟨h1, h2, h3⟩ := roughList_mem hm
        exact ⟨h1, by omega, h3⟩

theorem roughList_nodup : ∀ M : Nat, (roughList M).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    simp only [roughList]
    cases hr : isRough (n + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact roughList_nodup n
    · simp only [↓reduceIte]
      refine List.nodup_cons.mpr ⟨?_, roughList_nodup n⟩
      intro hm
      have ⟨_, hle, _⟩ := roughList_mem hm
      omega

def expandWitnesses (N : Nat) (ws : List (List Nat)) : List Nat :=
  ws.flatMap (fun w => (roughList (N / listMax w)).flatMap (fun r => w.map (fun d => d * r)))

theorem dropList_map_mul (A : Nat → Bool) (r : Nat) :
    ∀ xs : List Nat, dropList A (xs.map (fun d => d * r)) = dropList (fun d => A (d * r)) xs
  | [] => rfl
  | _ :: rest => by simp only [List.map_cons, dropList, dropVal, dropList_map_mul A r rest]

theorem dropList_flatMap_ge {α : Type} (A : Nat → Bool) (f : α → List Nat) (k : Nat) :
    ∀ (xs : List α), (∀ a ∈ xs, k ≤ dropList A (f a)) →
      xs.length * k ≤ dropList A (xs.flatMap f)
  | [], _ => by simp
  | a :: rest, h => by
    simp only [List.flatMap_cons, dropList_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := h a List.mem_cons_self
    have h2 := dropList_flatMap_ge A f k rest (fun b hb => h b (List.mem_cons_of_mem a hb))
    omega

theorem expandWitnesses_drop_ge {IsFree : (Nat → Bool) → Prop} {validW : List Nat → Bool}
    (hScale : ScaleInvariant IsFree) (hW : WitnessSound IsFree validW)
    {A : Nat → Bool} (hA : IsFree A) (N : Nat) :
    ∀ (ws : List (List Nat)), ws.all validW = true →
      (ws.map (fun w => countRough (N / listMax w))).sum ≤ dropList A (expandWitnesses N ws)
  | [], _ => Nat.zero_le _
  | w :: rest, hv => by
    simp only [List.all_cons, Bool.and_eq_true] at hv
    simp only [expandWitnesses, List.flatMap_cons, dropList_append, List.map_cons, List.sum_cons]
    have h1 : countRough (N / listMax w) ≤
        dropList A ((roughList (N / listMax w)).flatMap (fun r => w.map (fun d => d * r))) := by
      rw [← roughList_length (N / listMax w)]
      have hg := dropList_flatMap_ge A (fun r => w.map (fun d => d * r)) 1 (roughList (N / listMax w))
      rw [Nat.mul_one] at hg
      apply hg
      intro r hr
      have ⟨hrpos, _, _⟩ := roughList_mem hr
      rw [dropList_map_mul]
      exact hW _ (hScale A hA r hrpos) w hv.1
    have h2 := expandWitnesses_drop_ge hScale hW hA N rest hv.2
    unfold expandWitnesses at h2
    omega

theorem expandWitnesses_bounds (N : Nat) (ws : List (List Nat))
    (hsmooth : ∀ w ∈ ws, ∀ d ∈ w, isSmooth d = true) :
    ∀ x ∈ expandWitnesses N ws, 0 < x ∧ x ≤ N := by
  intro x hx
  unfold expandWitnesses at hx
  rw [List.mem_flatMap] at hx
  rcases hx with ⟨w, hw, hx2⟩
  rw [List.mem_flatMap] at hx2
  rcases hx2 with ⟨r, hr, hx3⟩
  rw [List.mem_map] at hx3
  rcases hx3 with ⟨d, hd, rfl⟩
  have ⟨hrpos, hrle, _⟩ := roughList_mem hr
  have hds := hsmooth w hw d hd
  have hdpos : 0 < d := by
    unfold isSmooth at hds; simp only [Bool.and_eq_true, decide_eq_true_eq] at hds; exact hds.1
  have hdle : d ≤ listMax w := mem_le_listMax hd
  have hmaxpos : 0 < listMax w := Nat.lt_of_lt_of_le hdpos hdle
  have hmul : listMax w * r ≤ N := (Nat.le_div_iff_mul_le hmaxpos).mp hrle |> fun h => by
    rw [Nat.mul_comm] at h; exact h
  exact ⟨Nat.mul_pos hdpos hrpos, Nat.le_trans (Nat.mul_le_mul_right r hdle) hmul⟩

theorem nodup_flatMap_disjoint {α β : Type} (f : α → List β) :
    ∀ (xs : List α), xs.Nodup →
      (∀ a ∈ xs, (f a).Nodup) →
      (∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) →
      (xs.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: rest, hnd, hfn, hdisj => by
    simp only [List.flatMap_cons]
    have ⟨hani, hnd_r⟩ := List.nodup_cons.mp hnd
    have hfa := hfn a List.mem_cons_self
    have hfr := nodup_flatMap_disjoint f rest hnd_r
      (fun b hb => hfn b (List.mem_cons_of_mem a hb))
      (fun b hb c hc hne => hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) hne)
    rw [List.nodup_append]
    refine ⟨hfa, hfr, ?_⟩
    intro y hya y' hyr heq
    subst heq
    rw [List.mem_flatMap] at hyr
    rcases hyr with ⟨b, hb, hyb⟩
    have hne : a ≠ b := fun h => hani (h ▸ hb)
    exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hne y hya hyb

theorem expandWitnesses_nodup (N : Nat) (ws : List (List Nat))
    (hsmooth : ∀ w ∈ ws, ∀ d ∈ w, isSmooth d = true)
    (hflat : ws.flatten.Nodup) :
    (expandWitnesses N ws).Nodup := by
  induction ws with
  | nil => exact List.nodup_nil
  | cons w rest ih =>
    simp only [List.flatten_cons, List.nodup_append] at hflat
    have ⟨hw_nd, hrest_nd, hdisj⟩ := hflat
    have hsm_w : ∀ d ∈ w, isSmooth d = true := hsmooth w List.mem_cons_self
    have hsm_r : ∀ u ∈ rest, ∀ d ∈ u, isSmooth d = true := fun u hu => hsmooth u (List.mem_cons_of_mem w hu)
    have hih := ih hsm_r hrest_nd
    simp only [expandWitnesses, List.flatMap_cons, List.nodup_append]
    refine ⟨?_, hih, ?_⟩
    · apply nodup_flatMap_disjoint _ _ (roughList_nodup _)
      · intro r hr
        have ⟨hrpos, _, _⟩ := roughList_mem hr
        exact nodup_map_inj (fun _ _ h => Nat.eq_of_mul_eq_mul_right hrpos h) hw_nd
      · intro r1 hr1 r2 hr2 hne y hy1 hy2
        rw [List.mem_map] at hy1 hy2
        rcases hy1 with ⟨d1, hd1, rfl⟩
        rcases hy2 with ⟨d2, hd2, heq⟩
        have ⟨_, _, hrg1⟩ := roughList_mem hr1
        have ⟨_, _, hrg2⟩ := roughList_mem hr2
        have ⟨_, hreq⟩ := smooth_rough_mul_eq (hsm_w d1 hd1) (hsm_w d2 hd2) hrg1 hrg2 heq.symm
        exact hne hreq
    · intro x hx1 y hy2 heq
      subst heq
      rw [List.mem_flatMap] at hx1 hy2
      rcases hx1 with ⟨r1, hr1, hx1'⟩
      rw [List.mem_map] at hx1'
      rcases hx1' with ⟨d1, hd1, rfl⟩
      rcases hy2 with ⟨u, hu, hy2'⟩
      rw [List.mem_flatMap] at hy2'
      rcases hy2' with ⟨r2, hr2, hy2''⟩
      rw [List.mem_map] at hy2''
      rcases hy2'' with ⟨d2, hd2, heq2⟩
      have ⟨_, _, hrg1⟩ := roughList_mem hr1
      have ⟨_, _, hrg2⟩ := roughList_mem hr2
      have ⟨hdeq, _⟩ := smooth_rough_mul_eq (hsm_w d1 hd1) (hsm_r u hu d2 hd2) hrg1 hrg2 heq2.symm
      have hd2_flat : d2 ∈ rest.flatten := List.mem_flatten.mpr ⟨u, hu, hd2⟩
      exact hdisj d1 hd1 d2 hd2_flat hdeq

/-- MASTER PARAMETRIC SAVINGS THEOREM:
    Valid for ANY scale-invariant forbidden relation `IsFree`! -/
theorem master_disjoint_savings {IsFree : (Nat → Bool) → Prop} {validW : List Nat → Bool}
    (hScale : ScaleInvariant IsFree) (hW : WitnessSound IsFree validW)
    (ws : List (List Nat)) (hcheck : checkBundle validW ws = true)
    {A : Nat → Bool} (hA : IsFree A) (N : Nat) :
    countRange A N + (ws.map (fun w => countRough (N / listMax w))).sum ≤ N := by
  simp only [checkBundle, Bool.and_eq_true, List.all_eq_true] at hcheck
  have hvalid : ws.all validW = true := by
    rw [List.all_eq_true]
    intro w hw; exact (hcheck.1 w hw).1
  have hsmooth : ∀ w ∈ ws, ∀ d ∈ w, isSmooth d = true := by
    intro w hw d hd
    exact (hcheck.1 w hw).2 d hd
  have hflat : ws.flatten.Nodup := nodupBool_sound _ hcheck.2
  have h1 := expandWitnesses_drop_ge hScale hW hA N ws hvalid
  have h2 := dropVal_range_ge_list A N (expandWitnesses N ws)
    (expandWitnesses_nodup N ws hsmooth hflat)
    (expandWitnesses_bounds N ws hsmooth)
  have h3 := countRange_add_dropRange A N
  omega

def sumInvWeights (W : Nat) : List (List Nat) → Nat
  | [] => 0
  | w :: ws => (W / listMax w) + sumInvWeights W ws

theorem sum_countRough_witnesses_lower (W N : Nat) :
    ∀ (ws : List (List Nat)), (∀ w ∈ ws, 0 < listMax w ∧ listMax w ∣ W) →
      phiQ * sumInvWeights W ws * N ≤
        Q * W * (ws.map (fun w => countRough (N / listMax w))).sum +
        ws.length * (phiQ * W * (Q + 1))
  | [], _ => by simp [sumInvWeights]
  | w :: rest, hdiv => by
    have ⟨hdpos, hddvd⟩ := hdiv w List.mem_cons_self
    have hrest := sum_countRough_witnesses_lower W N rest (fun u hu => hdiv u (List.mem_cons_of_mem w hu))
    have h1 := countRough_div_lower (listMax w) N hdpos
    have h2 := Nat.mul_le_mul_left (W / listMax w) h1
    have hWd : (W / listMax w) * listMax w = W := by
      rcases hddvd with ⟨k, hk⟩; rw [hk, Nat.mul_div_cancel_left k hdpos, Nat.mul_comm]
    have hL : (W / listMax w) * (phiQ * N) = phiQ * (W / listMax w) * N := by
      rw [← Nat.mul_assoc, Nat.mul_comm (W / listMax w) phiQ]
    have hR1 : (W / listMax w) * (listMax w * Q * countRough (N / listMax w)) =
        Q * W * countRough (N / listMax w) := by
      calc (W / listMax w) * (listMax w * Q * countRough (N / listMax w))
          = ((W / listMax w) * listMax w) * Q * countRough (N / listMax w) := by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        _ = W * Q * countRough (N / listMax w) := by rw [hWd]
        _ = Q * W * countRough (N / listMax w) := by rw [Nat.mul_comm W Q]
    have hR2 : (W / listMax w) * (phiQ * listMax w * (Q + 1)) = phiQ * W * (Q + 1) := by
      have : (W / listMax w) * (phiQ * listMax w) = phiQ * W := by
        rw [← Nat.mul_assoc, Nat.mul_comm (W / listMax w) phiQ, Nat.mul_assoc, hWd]
      rw [← Nat.mul_assoc, this]
    rw [Nat.mul_add, hL, hR1, hR2] at h2
    simp only [sumInvWeights, List.map_cons, List.sum_cons, List.length_cons]
    have hlhs : phiQ * (W / listMax w + sumInvWeights W rest) * N =
        phiQ * (W / listMax w) * N + phiQ * sumInvWeights W rest * N := by rw [Nat.mul_add, Nat.add_mul]
    have hrhs1 : Q * W * (countRough (N / listMax w) + (rest.map (fun u => countRough (N / listMax u))).sum) =
        Q * W * countRough (N / listMax w) + Q * W * (rest.map (fun u => countRough (N / listMax u))).sum := Nat.mul_add _ _ _
    have hrhs2 : (rest.length + 1) * (phiQ * W * (Q + 1)) =
        rest.length * (phiQ * W * (Q + 1)) + phiQ * W * (Q + 1) := by rw [Nat.add_mul, Nat.one_mul]
    rw [hlhs, hrhs1, hrhs2]; omega

/-- MASTER PARAMETRIC ASYMPTOTIC UPPER DENSITY THEOREM:
    Instantiate once per problem by supplying `(IsFree, hScale, validW, hW, ws, W)`! -/
theorem master_upper_density_bound {IsFree : (Nat → Bool) → Prop} {validW : List Nat → Bool}
    (hScale : ScaleInvariant IsFree) (hW : WitnessSound IsFree validW)
    (ws : List (List Nat)) (W num den err : Nat)
    (hcheck : checkBundle validW ws = true)
    (hdiv : ws.all (fun w => decide (0 < listMax w) && decide (W % listMax w = 0)) = true)
    (hden : den = Q * W)
    (hnum : phiQ * sumInvWeights W ws + num = Q * W)
    (herr : err = ws.length * (phiQ * W * (Q + 1)))
    {A : Nat → Bool} (hA : IsFree A) (N : Nat) :
    den * countRange A N ≤ num * N + err := by
  have hmaster := master_disjoint_savings hScale hW ws hcheck hA N
  have hdiv' : ∀ w ∈ ws, 0 < listMax w ∧ listMax w ∣ W := by
    intro w hw
    have h := (List.all_eq_true.mp hdiv) w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, Nat.dvd_of_mod_eq_zero h.2⟩
  have hlow := sum_countRough_witnesses_lower W N ws hdiv'
  have hmul := Nat.mul_le_mul_left (Q * W) hmaster
  rw [Nat.mul_add] at hmul
  rw [hden, herr]
  have hN : Q * W * N = phiQ * sumInvWeights W ws * N + num * N := by
    rw [← hnum, Nat.add_mul]
  have h1 := Nat.add_le_add_left hlow (Q * W * countRange A N)
  have h2 := Nat.add_le_add_right hmul (ws.length * (phiQ * W * (Q + 1)))
  have h3 := Nat.le_trans h1 (by rw [← Nat.add_assoc]; exact h2)
  rw [hN, Nat.add_assoc, Nat.add_comm (phiQ * sumInvWeights W ws * N)] at h3
  exact Nat.le_of_add_le_add_right h3

/-! ### Part 5: Four Simultaneous Open-Problem Instantiations -/

-- 1. Open Erdős #302 (`1/a = 1/b + 1/c`)
def Is302Free (A : Nat → Bool) : Prop :=
  ∀ a b c : Nat, 0 < a → a < b → b < c → a * b + a * c = b * c →
    ¬ (A a = true ∧ A b = true ∧ A c = true)

theorem is302Free_scale : ScaleInvariant Is302Free := by
  intro A hA r hr a b c ha hab hbc heq hmem
  have h1 : (a * r) * (b * r) = (a * b) * (r * r) := by rw [Nat.mul_assoc, Nat.mul_left_comm r b r, ← Nat.mul_assoc]
  have h2 : (a * r) * (c * r) = (a * c) * (r * r) := by rw [Nat.mul_assoc, Nat.mul_left_comm r c r, ← Nat.mul_assoc]
  have h3 : (b * r) * (c * r) = (b * c) * (r * r) := by rw [Nat.mul_assoc, Nat.mul_left_comm r c r, ← Nat.mul_assoc]
  exact hA (a * r) (b * r) (c * r) (Nat.mul_pos ha hr)
    (Nat.mul_lt_mul_of_pos_right hab hr) (Nat.mul_lt_mul_of_pos_right hbc hr)
    (by rw [h1, h2, h3, ← Nat.add_mul, heq]) hmem

def valid302W : List Nat → Bool
  | [a, b, c] => decide (0 < a) && decide (a < b) && decide (b < c) && (a * b + a * c == b * c)
  | _ => false

theorem valid302W_sound : WitnessSound Is302Free valid302W := by
  intro S hS w hw
  match w with
  | [a, b, c] =>
    simp only [valid302W, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    cases hsa : S a <;> cases hsb : S b <;> cases hsc : S c <;> simp [dropList, dropVal, hsa, hsb, hsc]
    exact hS a b c hw.1.1.1 hw.1.1.2 hw.1.2 hw.2 ⟨hsa, hsb, hsc⟩
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [valid302W] at hw

-- 2. Open Erdős #327 (`(a + b) | (a * b)`)
def Is327Free (A : Nat → Bool) : Prop :=
  ∀ a b : Nat, 0 < a → a < b → (a * b) % (a + b) = 0 →
    ¬ (A a = true ∧ A b = true)

theorem is327Free_scale : ScaleInvariant Is327Free := by
  intro A hA r hr a b ha hab hdiv hmem
  have hdvd : (a + b) ∣ (a * b) := Nat.dvd_of_mod_eq_zero hdiv
  rcases hdvd with ⟨k, hk⟩
  have heq : (a * r) * (b * r) = (a * r + b * r) * (k * r) := by
    calc (a * r) * (b * r) = (a * b) * (r * r) := by rw [Nat.mul_assoc, Nat.mul_left_comm r b r, ← Nat.mul_assoc]
      _ = ((a + b) * k) * (r * r) := by rw [hk]
      _ = ((a + b) * r) * (k * r) := by rw [Nat.mul_assoc, Nat.mul_left_comm k r r, ← Nat.mul_assoc]
      _ = (a * r + b * r) * (k * r) := by rw [Nat.add_mul]
  have hmod : ((a * r) * (b * r)) % (a * r + b * r) = 0 := Nat.mod_eq_zero_of_dvd ⟨k * r, heq⟩
  exact hA (a * r) (b * r) (Nat.mul_pos ha hr) (Nat.mul_lt_mul_of_pos_right hab hr) hmod hmem

def valid327W : List Nat → Bool
  | [a, b] => decide (0 < a) && decide (a < b) && ((a * b) % (a + b) == 0)
  | _ => false

theorem valid327W_sound : WitnessSound Is327Free valid327W := by
  intro S hS w hw
  match w with
  | [a, b] =>
    simp only [valid327W, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    cases hsa : S a <;> cases hsb : S b <;> simp [dropList, dropVal, hsa, hsb]
    exact hS a b hw.1.1 hw.1.2 hw.2 ⟨hsa, hsb⟩
  | [] | [_] | _ :: _ :: _ :: _ => simp [valid327W] at hw

-- 3. Open GP3-Free (`a * c = b * b`, Rankin/Riddell problem)
def IsGP3Free (A : Nat → Bool) : Prop :=
  ∀ a b c : Nat, 0 < a → a < b → b < c → a * c = b * b →
    ¬ (A a = true ∧ A b = true ∧ A c = true)

theorem isGP3Free_scale : ScaleInvariant IsGP3Free := by
  intro A hA r hr a b c ha hab hbc heq hmem
  have h1 : (a * r) * (c * r) = (a * c) * (r * r) := by rw [Nat.mul_assoc, Nat.mul_left_comm r c r, ← Nat.mul_assoc]
  have h2 : (b * r) * (b * r) = (b * b) * (r * r) := by rw [Nat.mul_assoc, Nat.mul_left_comm r b r, ← Nat.mul_assoc]
  exact hA (a * r) (b * r) (c * r) (Nat.mul_pos ha hr)
    (Nat.mul_lt_mul_of_pos_right hab hr) (Nat.mul_lt_mul_of_pos_right hbc hr)
    (by rw [h1, h2, heq]) hmem

def validGP3W : List Nat → Bool
  | [a, b, c] => decide (0 < a) && decide (a < b) && decide (b < c) && (a * c == b * b)
  | _ => false

theorem validGP3W_sound : WitnessSound IsGP3Free validGP3W := by
  intro S hS w hw
  match w with
  | [a, b, c] =>
    simp only [validGP3W, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    cases hsa : S a <;> cases hsb : S b <;> cases hsc : S c <;> simp [dropList, dropVal, hsa, hsb, hsc]
    exact hS a b c hw.1.1.1 hw.1.1.2 hw.1.2 hw.2 ⟨hsa, hsb, hsc⟩
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [validGP3W] at hw

-- 4. Open HP3-Free (`2 * a * c = b * (a + c)`, i.e. `1/a + 1/c = 2/b`)
def IsHP3Free (A : Nat → Bool) : Prop :=
  ∀ a b c : Nat, 0 < a → a < b → b < c → 2 * a * c = b * (a + c) →
    ¬ (A a = true ∧ A b = true ∧ A c = true)

theorem isHP3Free_scale : ScaleInvariant IsHP3Free := by
  intro A hA r hr a b c ha hab hbc heq hmem
  have h1 : 2 * (a * r) * (c * r) = (2 * a * c) * (r * r) := by
    calc 2 * (a * r) * (c * r) = (2 * a) * r * (c * r) := by rw [Nat.mul_assoc 2 a r]
      _ = (2 * a) * (r * (c * r)) := by rw [Nat.mul_assoc]
      _ = (2 * a) * (c * (r * r)) := by rw [Nat.mul_left_comm r c r]
      _ = (2 * a * c) * (r * r) := by rw [← Nat.mul_assoc]
  have h2 : (b * r) * (a * r + c * r) = (b * (a + c)) * (r * r) := by
    rw [← Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm r (a + c) r, ← Nat.mul_assoc]
  exact hA (a * r) (b * r) (c * r) (Nat.mul_pos ha hr)
    (Nat.mul_lt_mul_of_pos_right hab hr) (Nat.mul_lt_mul_of_pos_right hbc hr)
    (by rw [h1, h2, heq]) hmem

def validHP3W : List Nat → Bool
  | [a, b, c] => decide (0 < a) && decide (a < b) && decide (b < c) && (2 * a * c == b * (a + c))
  | _ => false

theorem validHP3W_sound : WitnessSound IsHP3Free validHP3W := by
  intro S hS w hw
  match w with
  | [a, b, c] =>
    simp only [validHP3W, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    cases hsa : S a <;> cases hsb : S b <;> cases hsc : S c <;> simp [dropList, dropVal, hsa, hsb, hsc]
    exact hS a b c hw.1.1.1 hw.1.1.2 hw.1.2 hw.2 ⟨hsa, hsb, hsc⟩
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [validHP3W] at hw

/-! ### Part 6: Four Simultaneous End-to-End Universal Density Theorems -/

def ws302 : List (List Nat) :=
  [[2, 3, 6], [4, 5, 20], [8, 12, 24], [10, 15, 30], [14, 21, 42],
   [18, 27, 54], [35, 60, 84], [40, 72, 90], [32, 48, 96], [56, 105, 120]]

theorem erdos302_end2end_universal {A : Nat → Bool} (hA : Is302Free A) (N : Nat) :
    6350400 * countRange A N ≤ 5804976 * N + 3062707200 :=
  master_upper_density_bound is302Free_scale valid302W_sound
    ws302 30240 5804976 6350400 3062707200
    (by decide) (by decide) (by decide) (by decide) (by decide) hA N

def ws327 : List (List Nat) :=
  [[3, 6], [4, 12], [10, 15], [9, 18], [5, 20], [8, 24], [21, 28], [14, 35],
   [7, 42], [30, 45], [16, 48], [27, 54], [40, 60], [36, 72], [50, 75],
   [63, 84], [32, 96], [25, 100], [70, 105], [80, 120]]

theorem erdos327_end2end_universal {A : Nat → Bool} (hA : Is327Free A) (N : Nat) :
    31752000 * countRange A N ≤ 26616336 * N + 30627072000 :=
  master_upper_density_bound is327Free_scale valid327W_sound
    ws327 151200 26616336 31752000 30627072000
    (by decide) (by decide) (by decide) (by decide) (by decide) hA N

def wsGP3 : List (List Nat) :=
  [[1, 2, 4], [3, 6, 12], [5, 10, 20], [9, 15, 25], [7, 14, 28], [8, 16, 32],
   [27, 36, 48], [18, 30, 50], [49, 56, 64], [45, 60, 80], [21, 42, 84],
   [54, 72, 96], [81, 90, 100]]

theorem gp3_end2end_universal {A : Nat → Bool} (hA : IsGP3Free A) (N : Nat) :
    7056000 * countRange A N ≤ 6101904 * N + 4423910400 :=
  master_upper_density_bound isGP3Free_scale validGP3W_sound
    wsGP3 33600 6101904 7056000 4423910400
    (by decide) (by decide) (by decide) (by decide) (by decide) hA N

def wsHP3 : List (List Nat) :=
  [[2, 3, 6], [10, 12, 15], [5, 8, 20], [4, 7, 28], [18, 24, 36],
   [14, 21, 42], [30, 40, 60], [35, 45, 63], [9, 16, 72], [32, 48, 96], [70, 84, 105]]

theorem hp3_end2end_universal {A : Nat → Bool} (hA : IsHP3Free A) (N : Nat) :
    2116800 * countRange A N ≤ 1905360 * N + 1122992640 :=
  master_upper_density_bound isHP3Free_scale validHP3W_sound
    wsHP3 10080 1905360 2116800 1122992640
    (by decide) (by decide) (by decide) (by decide) (by decide) hA N

end UNA1UnifiedDensityKernel

#print axioms UNA1UnifiedDensityKernel.master_upper_density_bound
#print axioms UNA1UnifiedDensityKernel.erdos302_end2end_universal
#print axioms UNA1UnifiedDensityKernel.erdos327_end2end_universal
#print axioms UNA1UnifiedDensityKernel.gp3_end2end_universal
#print axioms UNA1UnifiedDensityKernel.hp3_end2end_universal
