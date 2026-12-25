/-!
UNA-1 Autonomously Mined Integrality-Gap Gadgets (Lean 4.32.2 Kernel-Verified)
Zero human gadget hints; discovered automatically by LP-vs-IP gap mining and
certified universally via `bnbBound_sound` (Init only, zero sorry, zero native_decide).
-/

namespace UNA1MinedGadgets

def b2n (b : Bool) : Nat := if b then 1 else 0
theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by cases b <;> decide

def countList (S : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => b2n (S x) + countList S xs

theorem countList_le_length (S : Nat → Bool) : ∀ xs : List Nat, countList S xs ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: rest => by
    have h1 := b2n_le_one (S x)
    have ih := countList_le_length S rest
    simp only [countList, List.length_cons]; omega

def WitnessSound (IsFree : (Nat → Bool) → Prop) (validW : List Nat → Bool) : Prop :=
  ∀ S, IsFree S → ∀ w, validW w = true → ¬ (∀ x ∈ w, S x = true)

def hasForcedWitness (ws : List (List Nat)) (forced : List Nat) : Bool :=
  ws.any (fun w => w.all (fun x => forced.elem x))

def bnbKeep (ws : List (List Nat)) : List Nat → List Nat → Nat → Bool
  | rem, forced, B =>
    if hasForcedWitness ws forced then true
    else if forced.length + rem.length ≤ B then true
    else match rem with
      | [] => decide (forced.length ≤ B)
      | v :: rest => bnbKeep ws rest (v :: forced) B && bnbKeep ws rest forced B

theorem hasForcedWitness_false {IsFree : (Nat → Bool) → Prop} {validW : List Nat → Bool}
    (hW : WitnessSound IsFree validW) {S : Nat → Bool} (hS : IsFree S)
    (ws : List (List Nat)) (hws : ws.all validW = true)
    (forced : List Nat) (hf : ∀ x ∈ forced, S x = true) :
    hasForcedWitness ws forced = false := by
  cases h : hasForcedWitness ws forced with
  | false => rfl
  | true =>
    unfold hasForcedWitness at h
    rw [List.any_eq_true] at h
    rcases h with ⟨w, hwm, hall⟩
    have hv : validW w = true := (List.all_eq_true.mp hws) w hwm
    have hall' : ∀ x ∈ w, S x = true := by
      intro x hx
      have hel : forced.elem x = true := (List.all_eq_true.mp hall) x hx
      exact hf x (List.mem_of_elem_eq_true hel)
    exact False.elim (hW S hS w hv hall')

theorem bnbKeep_sound {IsFree : (Nat → Bool) → Prop} {validW : List Nat → Bool}
    (hW : WitnessSound IsFree validW) {S : Nat → Bool} (hS : IsFree S)
    (ws : List (List Nat)) (hws : ws.all validW = true)
    (rem forced : List Nat) (B : Nat)
    (hf : ∀ x ∈ forced, S x = true)
    (hbnb : bnbKeep ws rem forced B = true) :
    forced.length + countList S rem ≤ B := by
  induction rem generalizing forced with
  | nil =>
    unfold bnbKeep at hbnb
    rw [hasForcedWitness_false hW hS ws hws forced hf] at hbnb
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero] at hbnb
    by_cases hle : forced.length ≤ B
    · simp [countList]; omega
    · simp [hle] at hbnb
  | cons v rest ih =>
    unfold bnbKeep at hbnb
    rw [hasForcedWitness_false hW hS ws hws forced hf] at hbnb
    simp only [Bool.false_eq_true, ↓reduceIte] at hbnb
    by_cases hle : forced.length + (v :: rest).length ≤ B
    · have hc := countList_le_length S (v :: rest); omega
    · simp only [hle, ↓reduceIte, Bool.and_eq_true] at hbnb
      cases hsv : S v with
      | true =>
        have hf' : ∀ x ∈ v :: forced, S x = true := by
          intro x hx; cases hx with
          | head => exact hsv
          | tail _ hm => exact hf x hm
        have hrec := ih (v :: forced) hf' hbnb.1
        simp only [List.length_cons, countList, hsv, b2n, ↓reduceIte] at hrec ⊢; omega
      | false =>
        have hrec := ih forced hf hbnb.2
        simp only [countList, hsv, b2n, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact hrec

theorem gadget_sound {IsFree : (Nat → Bool) → Prop} {validW : List Nat → Bool}
    (hW : WitnessSound IsFree validW) (vs : List Nat) (ws : List (List Nat)) (B : Nat)
    (hws : ws.all validW = true) (hbnb : bnbKeep ws vs [] B = true) :
    ∀ S, IsFree S → countList S vs ≤ B := by
  intro S hS
  have h := bnbKeep_sound hW hS ws hws vs [] B (fun _ h => by cases h) hbnb
  simpa using h

def Is302Free (A : Nat → Bool) : Prop :=
  ∀ a b c : Nat, 0 < a → a < b → b < c → a * b + a * c = b * c → ¬ (A a = true ∧ A b = true ∧ A c = true)
def valid302W : List Nat → Bool
  | [a, b, c] => decide (0 < a) && decide (a < b) && decide (b < c) && (a * b + a * c == b * c)
  | _ => false
theorem valid302W_sound : WitnessSound Is302Free valid302W := by
  intro S hS w hw hall; match w with
  | [a, b, c] =>
    simp only [valid302W, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    exact hS a b c hw.1.1.1 hw.1.1.2 hw.1.2 hw.2 ⟨hall a (by simp), hall b (by simp), hall c (by simp)⟩
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [valid302W] at hw

def Is327Free (A : Nat → Bool) : Prop :=
  ∀ a b : Nat, 0 < a → a < b → (a * b) % (a + b) = 0 → ¬ (A a = true ∧ A b = true)
def valid327W : List Nat → Bool
  | [a, b] => decide (0 < a) && decide (a < b) && ((a * b) % (a + b) == 0)
  | _ => false
theorem valid327W_sound : WitnessSound Is327Free valid327W := by
  intro S hS w hw hall; match w with
  | [a, b] =>
    simp only [valid327W, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    exact hS a b hw.1.1 hw.1.2 hw.2 ⟨hall a (by simp), hall b (by simp)⟩
  | [] | [_] | _ :: _ :: _ :: _ => simp [valid327W] at hw

def IsGP3Free (A : Nat → Bool) : Prop :=
  ∀ a b c : Nat, 0 < a → a < b → b < c → a * c = b * b → ¬ (A a = true ∧ A b = true ∧ A c = true)
def validGP3W : List Nat → Bool
  | [a, b, c] => decide (0 < a) && decide (a < b) && decide (b < c) && (a * c == b * b)
  | _ => false
theorem validGP3W_sound : WitnessSound IsGP3Free validGP3W := by
  intro S hS w hw hall; match w with
  | [a, b, c] =>
    simp only [validGP3W, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    exact hS a b c hw.1.1.1 hw.1.1.2 hw.1.2 hw.2 ⟨hall a (by simp), hall b (by simp), hall c (by simp)⟩
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [validGP3W] at hw

def IsHP3Free (A : Nat → Bool) : Prop :=
  ∀ a b c : Nat, 0 < a → a < b → b < c → 2 * a * c = b * (a + c) → ¬ (A a = true ∧ A b = true ∧ A c = true)
def validHP3W : List Nat → Bool
  | [a, b, c] => decide (0 < a) && decide (a < b) && decide (b < c) && (2 * a * c == b * (a + c))
  | _ => false
theorem validHP3W_sound : WitnessSound IsHP3Free validHP3W := by
  intro S hS w hw hall; match w with
  | [a, b, c] =>
    simp only [validHP3W, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    exact hS a b c hw.1.1.1 hw.1.1.2 hw.1.2 hw.2 ⟨hall a (by simp), hall b (by simp), hall c (by simp)⟩
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [validHP3W] at hw

theorem mined_erdos_302_gadget_0 : ∀ S, Is302Free S → countList S [2, 3, 4, 6, 12] ≤ 3 :=
  gadget_sound valid302W_sound [2, 3, 4, 6, 12] [[2, 3, 6], [3, 4, 12], [4, 6, 12]] 3 (by decide) (by decide)
theorem mined_erdos_302_gadget_1 : ∀ S, Is302Free S → countList S [5, 6, 10, 15, 30] ≤ 3 :=
  gadget_sound valid302W_sound [5, 6, 10, 15, 30] [[5, 6, 30], [6, 10, 15], [10, 15, 30]] 3 (by decide) (by decide)
theorem mined_erdos_302_gadget_2 : ∀ S, Is302Free S → countList S [4, 6, 9, 12, 18, 36] ≤ 4 :=
  gadget_sound valid302W_sound [4, 6, 9, 12, 18, 36] [[4, 6, 12], [6, 9, 18], [9, 12, 36], [12, 18, 36]] 4 (by decide) (by decide)
theorem mined_gp3_free_gadget_3 : ∀ S, IsGP3Free S → countList S [1, 2, 4, 8, 16, 32, 64] ≤ 4 :=
  gadget_sound validGP3W_sound [1, 2, 4, 8, 16, 32, 64] [[1, 2, 4], [1, 4, 16], [1, 8, 64], [2, 4, 8], [2, 8, 32], [4, 8, 16], [4, 16, 64], [8, 16, 32], [16, 32, 64]] 4 (by decide) (by decide)
theorem mined_gp3_free_gadget_4 : ∀ S, IsGP3Free S → countList S [1, 4, 8, 16, 64] ≤ 3 :=
  gadget_sound validGP3W_sound [1, 4, 8, 16, 64] [[1, 4, 16], [1, 8, 64], [4, 8, 16], [4, 16, 64]] 3 (by decide) (by decide)
theorem mined_gp3_free_gadget_5 : ∀ S, IsGP3Free S → countList S [1, 2, 4, 8, 16, 64] ≤ 4 :=
  gadget_sound validGP3W_sound [1, 2, 4, 8, 16, 64] [[1, 2, 4], [1, 4, 16], [1, 8, 64], [2, 4, 8], [4, 8, 16], [4, 16, 64]] 4 (by decide) (by decide)
theorem mined_hp3_free_gadget_6 : ∀ S, IsHP3Free S → countList S [3, 5, 9, 15, 45] ≤ 3 :=
  gadget_sound validHP3W_sound [3, 5, 9, 15, 45] [[3, 5, 15], [5, 9, 45], [9, 15, 45]] 3 (by decide) (by decide)
theorem mined_hp3_free_gadget_7 : ∀ S, IsHP3Free S → countList S [4, 6, 9, 12, 18] ≤ 3 :=
  gadget_sound validHP3W_sound [4, 6, 9, 12, 18] [[4, 6, 12], [6, 9, 18], [9, 12, 18]] 3 (by decide) (by decide)
theorem mined_hp3_free_gadget_8 : ∀ S, IsHP3Free S → countList S [6, 9, 10, 18, 30, 90] ≤ 4 :=
  gadget_sound validHP3W_sound [6, 9, 10, 18, 30, 90] [[6, 9, 18], [6, 10, 30], [10, 18, 90], [18, 30, 90]] 4 (by decide) (by decide)

end UNA1MinedGadgets
#print axioms UNA1MinedGadgets.mined_hp3_free_gadget_8
