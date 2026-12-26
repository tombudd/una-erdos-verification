/-
  UNA Erdős #302 Stage B — End-to-End BnBCert + Farkas-Leaf Witness Verification
  Authorship Provenance: EXTERNALLY_ASSISTED_CANDIDATE (staged for Founder review
  and native UNA reconstruction; standalone Lean 4.32.2, Init only, zero Mathlib,
  zero sorry, zero native_decide, standard core axioms only).
-/

namespace UNAErdos302StageCGadgets

def Is302Free (A : Nat → Bool) : Prop :=
  ∀ a b c : Nat, 0 < a → a < b → b < c → a * b + a * c = b * c →
    ¬ (A a = true ∧ A b = true ∧ A c = true)

def validTriple (a b c : Nat) : Bool :=
  decide (0 < a) && decide (a < b) && decide (b < c) && (a * b + a * c == b * c)

theorem validTriple_sound {a b c : Nat} (h : validTriple a b c = true) :
    0 < a ∧ a < b ∧ b < c ∧ a * b + a * c = b * c := by
  simp only [validTriple, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

def dropList (S : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (if S x then 0 else 1) + dropList S xs

def allDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !(decide (x ∈ xs)) && allDistinct xs

theorem allDistinct_cons {x : Nat} {xs : List Nat} (h : allDistinct (x :: xs) = true) :
    x ∉ xs ∧ allDistinct xs = true := by
  simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact h

theorem allDistinct_append_split : ∀ (xs ys : List Nat),
    allDistinct (xs ++ ys) = true →
    allDistinct xs = true ∧ allDistinct ys = true ∧ (∀ a ∈ xs, a ∉ ys)
  | [], ys, h => ⟨rfl, h, by intro a ha; cases ha⟩
  | x :: xs, ys, h => by
    have ⟨hnot, hrest⟩ := allDistinct_cons h
    have ⟨hxs, hys, hdisj⟩ := allDistinct_append_split xs ys hrest
    have hx_not_xs : x ∉ xs := fun hm => hnot (List.mem_append_left ys hm)
    have hx_not_ys : x ∉ ys := fun hm => hnot (List.mem_append_right xs hm)
    refine ⟨?_, hys, ?_⟩
    · simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨hx_not_xs, hxs⟩
    · intro a ha
      cases ha with
      | head => exact hx_not_ys
      | tail _ hm => exact hdisj a hm

theorem allDistinct_erase (x : Nat) : ∀ (xs : List Nat),
    allDistinct xs = true → allDistinct (xs.erase x) = true ∧ x ∉ xs.erase x
  | [], _ => ⟨rfl, by simp⟩
  | y :: ys, h => by
    have ⟨hnot, hys⟩ := allDistinct_cons h
    by_cases heq : y == x
    · have hyeq : y = x := beq_iff_eq.mp heq
      subst hyeq
      simp [List.erase_cons_head, hys, hnot]
    · have ⟨hsub, hnotx⟩ := allDistinct_erase x ys hys
      have hne : y ≠ x := fun hh => heq (beq_iff_eq.mpr hh)
      rw [List.erase_cons_tail (by simp [heq])]
      refine ⟨?_, ?_⟩
      · simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        exact ⟨fun hm => hnot (List.mem_of_mem_erase hm), hsub⟩
      · intro hm
        cases hm with
        | head => exact hne rfl
        | tail _ hmr => exact hnotx hmr

theorem length_erase_plus_one {x : Nat} : ∀ (xs : List Nat), x ∈ xs → (xs.erase x).length + 1 = xs.length
  | [], h => by cases h
  | y :: ys, h => by
    by_cases heq : y == x
    · have hyeq : y = x := beq_iff_eq.mp heq
      subst hyeq
      simp [List.erase_cons_head]
    · have hne : y ≠ x := fun hh => heq (beq_iff_eq.mpr hh)
      cases h with
      | head => exact False.elim (hne rfl)
      | tail _ hmem =>
        rw [List.erase_cons_tail (by simp [heq])]
        have ih := length_erase_plus_one ys hmem
        simp only [List.length_cons]
        omega

theorem dropList_ge_count_false (S : Nat → Bool) :
    ∀ (xs : List Nat) (acc : List Nat),
      allDistinct acc = true → (∀ y ∈ acc, y ∈ xs ∧ S y = false) →
      acc.length ≤ dropList S xs := by
  intro xs
  induction xs with
  | nil =>
    intro acc _ hacc
    cases acc with
    | nil => simp [dropList]
    | cons y _ => exact False.elim (List.not_mem_nil (hacc y (List.Mem.head _)).1)
  | cons x rest ih =>
    intro acc hnd hacc
    by_cases hx : x ∈ acc
    · have hSx : S x = false := (hacc x hx).2
      have hlen := length_erase_plus_one acc hx
      have ⟨hnd', hxnot⟩ := allDistinct_erase x acc hnd
      have hacc' : ∀ y ∈ acc.erase x, y ∈ rest ∧ S y = false := by
        intro y hy
        have hne : y ≠ x := fun heq => hxnot (heq ▸ hy)
        have hmem : y ∈ acc := List.mem_of_mem_erase hy
        have ⟨hm, hs⟩ := hacc y hmem
        cases hm with
        | head => exact False.elim (hne rfl)
        | tail _ hrest => exact ⟨hrest, hs⟩
      have hsub := ih (acc.erase x) hnd' hacc'
      simp only [dropList, hSx, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hacc' : ∀ y ∈ acc, y ∈ rest ∧ S y = false := by
        intro y hy
        have ⟨hm, hs⟩ := hacc y hy
        cases hm with
        | head => exact False.elim (hx hy)
        | tail _ hrest => exact ⟨hrest, hs⟩
      have hsub := ih acc hnd hacc'
      simp only [dropList]
      omega

/-- Disjointness + membership checker for Farkas disjoint-triple packing leaf. -/
def tripleVerts (t : Nat × Nat × Nat) : List Nat := [t.1, t.2.1, t.2.2]

def leafPackingOk (nodes : List Nat) (target : Nat) (fin fout : List Nat)
    (packing : List (Nat × Nat × Nat)) : Bool :=
  let foutValid := fout.filter (fun y => decide (y ∈ nodes))
  let packVerts := packing.foldr (fun t acc => (tripleVerts t).filter (fun v => !(decide (v ∈ fin))) ++ acc) []
  allDistinct (foutValid ++ packVerts) &&
  packing.all (fun t =>
    validTriple t.1 t.2.1 t.2.2 &&
    decide (t.1 ∈ nodes) && decide (t.2.1 ∈ nodes) && decide (t.2.2 ∈ nodes)) &&
  decide (target ≤ foutValid.length + packing.length)

theorem exists_false_in_triple {S : Nat → Bool} (hS : Is302Free S)
    {a b c : Nat} (hv : validTriple a b c = true) :
    S a = false ∨ S b = false ∨ S c = false := by
  have ⟨ha, hab, hbc, heq⟩ := validTriple_sound hv
  cases hsa : S a
  · exact Or.inl rfl
  · cases hsb : S b
    · exact Or.inr (Or.inl rfl)
    · cases hsc : S c
      · exact Or.inr (Or.inr rfl)
      · exact False.elim (hS a b c ha hab hbc heq ⟨hsa, hsb, hsc⟩)

theorem pick_false_list {S : Nat → Bool} (hS : Is302Free S)
    (nodes fin : List Nat) (hfin : ∀ x ∈ fin, S x = true) :
    ∀ (packing : List (Nat × Nat × Nat)),
      packing.all (fun t =>
        validTriple t.1 t.2.1 t.2.2 &&
        decide (t.1 ∈ nodes) && decide (t.2.1 ∈ nodes) && decide (t.2.2 ∈ nodes)) = true →
      ∃ picked : List Nat,
        picked.length = packing.length ∧
        (∀ v ∈ picked, v ∈ nodes ∧ S v = false ∧
          v ∈ packing.foldr (fun t acc => (tripleVerts t).filter (fun u => !(decide (u ∈ fin))) ++ acc) []) ∧
        (allDistinct (packing.foldr (fun t acc => (tripleVerts t).filter (fun u => !(decide (u ∈ fin))) ++ acc) []) = true →
          allDistinct picked = true) := by
  intro packing
  induction packing with
  | nil =>
    intro _
    exact ⟨[], rfl, (fun v hv => by cases hv), (fun _ => rfl)⟩
  | cons t rest ih =>
    intro hall
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    have ⟨⟨⟨⟨hv, h1⟩, h2⟩, h3⟩, hrest⟩ := hall
    have ⟨picked, hlen, hmem, hnd⟩ := ih hrest
    have hfalse := exists_false_in_triple hS hv
    have hex : ∃ w, w ∈ nodes ∧ S w = false ∧ w ∈ (tripleVerts t).filter (fun u => !(decide (u ∈ fin))) := by
      rcases hfalse with ha | hb | hc
      · refine ⟨t.1, h1, ha, List.mem_filter.mpr ⟨by simp [tripleVerts], ?_⟩⟩
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        intro hmemf; have := hfin t.1 hmemf; rw [ha] at this; cases this
      · refine ⟨t.2.1, h2, hb, List.mem_filter.mpr ⟨by simp [tripleVerts], ?_⟩⟩
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        intro hmemf; have := hfin t.2.1 hmemf; rw [hb] at this; cases this
      · refine ⟨t.2.2, h3, hc, List.mem_filter.mpr ⟨by simp [tripleVerts], ?_⟩⟩
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        intro hmemf; have := hfin t.2.2 hmemf; rw [hc] at this; cases this
    rcases hex with ⟨w, hwn, hws, hwf⟩
    refine ⟨w :: picked, by simp [hlen], ?_, ?_⟩
    · intro v hv'
      cases hv' with
      | head => exact ⟨hwn, hws, List.mem_append_left _ hwf⟩
      | tail _ hvp =>
        have ⟨hn, hs, ha⟩ := hmem v hvp
        exact ⟨hn, hs, List.mem_append_right _ ha⟩
    · intro hdist
      have ⟨_, hdist_rest, hdisj⟩ := allDistinct_append_split _ _ hdist
      have hnotmem : w ∉ picked := fun hwp => hdisj w hwf (hmem w hwp).2.2
      simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨hnotmem, hnd hdist_rest⟩

theorem allDistinct_append_join : ∀ (xs ys : List Nat),
    allDistinct xs = true → allDistinct ys = true → (∀ a ∈ xs, a ∉ ys) →
    allDistinct (xs ++ ys) = true
  | [], _, _, hys, _ => hys
  | x :: xs, ys, hxs, hys, hdisj => by
    have ⟨hxnot, hxs'⟩ := allDistinct_cons hxs
    have hxys : x ∉ ys := hdisj x (List.Mem.head _)
    have hrest := allDistinct_append_join xs ys hxs' hys (fun a ha => hdisj a (List.Mem.tail _ ha))
    simp only [List.cons_append, allDistinct, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨fun hm => (List.mem_append.mp hm).elim hxnot hxys, hrest⟩

theorem leafPackingOk_sound (nodes : List Nat) (target : Nat)
    {S : Nat → Bool} (hS : Is302Free S)
    (fin fout : List Nat)
    (hfin : ∀ x ∈ fin, S x = true)
    (hfout : ∀ y ∈ fout, S y = false)
    (packing : List (Nat × Nat × Nat))
    (hok : leafPackingOk nodes target fin fout packing = true) :
    target ≤ dropList S nodes := by
  simp only [leafPackingOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  have ⟨⟨hdist, hall⟩, htarg⟩ := hok
  have ⟨picked, hlen, hpmem, hpnd⟩ := pick_false_list hS nodes fin hfin packing hall
  have ⟨hd_fout, hd_pv, hdisj⟩ := allDistinct_append_split _ _ hdist
  have hnd_comb : allDistinct (fout.filter (fun y => decide (y ∈ nodes)) ++ picked) = true :=
    allDistinct_append_join _ _ hd_fout (hpnd hd_pv) (fun a ha hp => hdisj a ha (hpmem a hp).2.2)
  have hacc : ∀ y ∈ fout.filter (fun y => decide (y ∈ nodes)) ++ picked, y ∈ nodes ∧ S y = false := by
    intro y hy
    rcases List.mem_append.mp hy with hf | hp
    · have ⟨hym, hyn⟩ := List.mem_filter.mp hf
      exact ⟨by simpa using hyn, hfout y hym⟩
    · exact ⟨(hpmem y hp).1, (hpmem y hp).2.1⟩
  have hdrop := dropList_ge_count_false S nodes (fout.filter (fun y => decide (y ∈ nodes)) ++ picked) hnd_comb hacc
  rw [List.length_append, hlen] at hdrop
  omega

inductive BnBCert (Leaf : Type) where
  | contra (a b c : Nat) : BnBCert Leaf
  | leaf (cert : Leaf) : BnBCert Leaf
  | branch (v : Nat) (ifIn ifOut : BnBCert Leaf) : BnBCert Leaf

def checkBnBCert {Leaf : Type} (leafOk : List Nat → List Nat → Leaf → Bool)
    (fin fout : List Nat) : BnBCert Leaf → Bool
  | .contra a b c =>
    validTriple a b c && decide (a ∈ fin) && decide (b ∈ fin) && decide (c ∈ fin)
  | .leaf cert => leafOk fin fout cert
  | .branch v ifIn ifOut =>
    checkBnBCert leafOk (v :: fin) fout ifIn && checkBnBCert leafOk fin (v :: fout) ifOut

theorem checkBnBCert_sound {Leaf : Type}
    (leafOk : List Nat → List Nat → Leaf → Bool)
    (P : (Nat → Bool) → Prop)
    (hLeaf : ∀ S, Is302Free S → ∀ fin fout cert,
      (∀ x ∈ fin, S x = true) → (∀ y ∈ fout, S y = false) →
      leafOk fin fout cert = true → P S)
    {S : Nat → Bool} (hS : Is302Free S)
    (fin fout : List Nat)
    (hfin : ∀ x ∈ fin, S x = true)
    (hfout : ∀ y ∈ fout, S y = false)
    (t : BnBCert Leaf) (ht : checkBnBCert leafOk fin fout t = true) :
    P S := by
  induction t generalizing fin fout with
  | contra a b c =>
    simp only [checkBnBCert, Bool.and_eq_true, decide_eq_true_eq] at ht
    have ⟨ha, hab, hbc, heq⟩ := validTriple_sound ht.1.1.1
    exact False.elim (hS a b c ha hab hbc heq ⟨hfin a ht.1.1.2, hfin b ht.1.2, hfin c ht.2⟩)
  | leaf cert => exact hLeaf S hS fin fout cert hfin hfout ht
  | branch v ifIn ifOut ihIn ihOut =>
    simp only [checkBnBCert, Bool.and_eq_true] at ht
    cases hsv : S v with
    | true =>
      apply ihIn (v :: fin) fout _ hfout ht.1
      intro x hx; cases hx with | head => exact hsv | tail _ hm => exact hfin x hm
    | false =>
      apply ihOut fin (v :: fout) hfin _ ht.2
      intro y hy; cases hy with | head => exact hsv | tail _ hm => exact hfout y hm

theorem bnb_drop_sound (nodes : List Nat) (target : Nat)
    {S : Nat → Bool} (hS : Is302Free S)
    (t : BnBCert (List (Nat × Nat × Nat)))
    (ht : checkBnBCert (leafPackingOk nodes target) [] [] t = true) :
    target ≤ dropList S nodes :=
  checkBnBCert_sound (leafPackingOk nodes target) (fun S => target ≤ dropList S nodes)
    (fun _ hS fin fout cert hfin hfout hok => leafPackingOk_sound nodes target hS fin fout hfin hfout cert hok)
    hS [] [] (by intro x hx; cases hx) (by intro y hy; cases hy) t ht


theorem is302Free_fiber {A : Nat → Bool} (hA : Is302Free A) {r : Nat} (hr : 0 < r) :
    Is302Free (fun d => A (d * r)) := by
  intro a b c ha hab hbc heq hmem
  have har : 0 < a * r := Nat.mul_pos ha hr
  have habr : a * r < b * r := Nat.mul_lt_mul_of_pos_right hab hr
  have hbcr : b * r < c * r := Nat.mul_lt_mul_of_pos_right hbc hr
  have heqr : (a * r) * (b * r) + (a * r) * (c * r) = (b * r) * (c * r) := by
    have h1 : (a * r) * (b * r) = (a * b) * (r * r) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm r b r, ← Nat.mul_assoc]
    have h2 : (a * r) * (c * r) = (a * c) * (r * r) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm r c r, ← Nat.mul_assoc]
    have h3 : (b * r) * (c * r) = (b * c) * (r * r) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm r c r, ← Nat.mul_assoc]
    rw [h1, h2, h3, ← Nat.add_mul, heq]
  exact hA (a * r) (b * r) (c * r) har habr hbcr heqr hmem

theorem dropList_map_mul (S : Nat → Bool) (r : Nat) (xs : List Nat) :
    dropList S (xs.map (fun d => d * r)) = dropList (fun d => S (d * r)) xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.map_cons, dropList, ih]

#print axioms validTriple_sound
#print axioms allDistinct_cons
#print axioms allDistinct_append_split
#print axioms allDistinct_erase
#print axioms length_erase_plus_one
#print axioms dropList_ge_count_false
#print axioms exists_false_in_triple
#print axioms pick_false_list
#print axioms allDistinct_append_join
#print axioms leafPackingOk_sound
#print axioms checkBnBCert_sound
#print axioms bnb_drop_sound
#print axioms is302Free_fiber
#print axioms dropList_map_mul

def g0_nodes : List Nat := [200, 220, 240, 264, 300, 600, 825, 1200, 1320, 2200, 2640]
def g0_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 825 (.branch 2200 (.branch 200 (.leaf [(200, 220, 2200), (200, 240, 1200), (200, 264, 825), (200, 300, 600), (825, 1320, 2200)]) (.leaf [(220, 240, 2640), (264, 300, 2200), (600, 825, 2200), (825, 1320, 2200)])) (.branch 240 (.branch 200 (.leaf [(200, 240, 1200), (200, 264, 825), (200, 300, 600), (220, 240, 2640)]) (.branch 220 (.leaf [(220, 240, 2640), (220, 264, 1320), (220, 300, 825)]) (.leaf [(240, 264, 2640), (240, 300, 1200)]))) (.leaf [(200, 264, 825), (220, 300, 825), (825, 1200, 2640)]))) (.branch 240 (.branch 200 (.leaf [(200, 220, 2200), (200, 240, 1200), (200, 300, 600), (240, 264, 2640)]) (.branch 264 (.branch 2640 (.contra 240 264 2640) (.leaf [(220, 264, 1320), (240, 300, 1200)])) (.leaf [(220, 240, 2640), (240, 300, 1200)]))) (.branch 2200 (.leaf [(200, 220, 2200), (264, 300, 2200), (1200, 2200, 2640)]) (.leaf [(200, 300, 600), (220, 264, 1320)]))))
theorem g0_drop_ge_5 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    5 ≤ dropList S (g0_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g0_nodes 5 (is302Free_fiber hS hm) g0_cert (by decide)
#print axioms g0_drop_ge_5

def g1_nodes : List Nat := [16, 18, 20, 32, 36, 40, 45, 48, 60, 72, 80, 90, 96, 120, 144, 160, 180, 240, 288, 360, 480, 720]
def g1_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 120 (.branch 180 (.branch 240 (.branch 144 (.branch 360 (.contra 120 180 360) (.branch 80 (.contra 80 120 240) (.branch 48 (.leaf [(16, 18, 144), (20, 36, 45), (32, 40, 160), (48, 60, 240), (48, 72, 144), (90, 144, 240), (96, 120, 480), (120, 144, 720)]) (.branch 60 (.branch 96 (.leaf [(16, 18, 144), (20, 36, 45), (32, 40, 160), (60, 90, 180), (72, 96, 288), (96, 120, 480), (120, 144, 720)]) (.leaf [(16, 18, 144), (20, 36, 45), (32, 40, 160), (60, 90, 180), (72, 120, 180), (120, 144, 720)])) (.leaf [(16, 18, 144), (20, 36, 45), (32, 40, 160), (72, 96, 288), (90, 144, 240), (120, 144, 720)]))))) (.branch 60 (.branch 360 (.contra 120 180 360) (.leaf [(16, 20, 80), (32, 36, 288), (40, 48, 240), (45, 60, 180), (60, 90, 180), (60, 96, 160), (72, 120, 180), (180, 240, 720)])) (.branch 360 (.contra 120 180 360) (.branch 80 (.contra 80 120 240) (.leaf [(18, 20, 180), (32, 36, 288), (40, 48, 240), (45, 72, 120), (96, 120, 480), (180, 240, 720)]))))) (.branch 72 (.contra 72 120 180) (.branch 36 (.branch 144 (.leaf [(16, 18, 144), (20, 36, 45), (32, 36, 288), (36, 40, 360), (36, 48, 144), (36, 60, 90), (80, 96, 480), (120, 144, 720)]) (.branch 45 (.contra 36 45 180) (.branch 480 (.leaf [(16, 20, 80), (32, 36, 288), (36, 40, 360), (36, 60, 90), (96, 120, 480), (120, 160, 480)]) (.branch 60 (.leaf [(16, 20, 80), (32, 36, 288), (36, 40, 360), (36, 60, 90), (60, 96, 160)]) (.branch 360 (.contra 120 180 360) (.branch 32 (.leaf [(16, 20, 80), (32, 36, 288), (32, 40, 160)]) (.branch 80 (.leaf [(16, 20, 80), (48, 80, 120)]) (.leaf [(18, 20, 180)])))))))) (.branch 80 (.branch 96 (.branch 144 (.contra 80 144 180) (.leaf [(16, 20, 80), (32, 40, 160), (45, 48, 720), (60, 90, 180), (80, 96, 480), (120, 180, 360)])) (.leaf [(16, 18, 144), (32, 40, 160), (45, 48, 720), (60, 90, 180), (120, 180, 360), (180, 288, 480)])) (.leaf [(16, 18, 144), (32, 40, 160), (45, 48, 720), (60, 90, 180), (96, 120, 480), (120, 180, 360)]))))) (.branch 240 (.branch 360 (.branch 48 (.branch 72 (.branch 80 (.contra 48 80 120) (.branch 144 (.contra 48 72 144) (.branch 40 (.contra 40 48 240) (.leaf [(20, 36, 45), (32, 48, 96), (48, 60, 240), (72, 90, 360), (120, 160, 480), (240, 360, 720)])))) (.leaf [(16, 18, 144), (20, 36, 45), (32, 40, 160), (48, 60, 240), (48, 80, 120), (90, 120, 360), (96, 120, 480), (240, 360, 720)])) (.branch 72 (.branch 80 (.contra 80 120 240) (.leaf [(16, 18, 144), (20, 36, 45), (32, 40, 160), (60, 72, 360), (72, 90, 360), (72, 96, 288), (240, 360, 720)])) (.leaf [(16, 18, 144), (20, 36, 45), (32, 40, 160), (60, 80, 240), (90, 120, 360), (96, 120, 480), (240, 360, 720)]))) (.branch 48 (.branch 80 (.contra 48 80 120) (.branch 96 (.branch 144 (.leaf [(16, 18, 144), (20, 36, 45), (32, 40, 160), (48, 60, 240), (48, 72, 144), (90, 144, 240), (96, 120, 480)]) (.branch 160 (.contra 96 160 240) (.leaf [(20, 36, 45), (32, 48, 96), (40, 48, 240), (48, 60, 240), (72, 96, 288)]))) (.branch 144 (.leaf [(16, 18, 144), (20, 36, 45), (32, 40, 160), (48, 60, 240), (48, 72, 144), (90, 144, 240)]) (.branch 40 (.contra 40 48 240) (.branch 36 (.leaf [(20, 36, 45), (32, 36, 288), (36, 60, 90), (120, 160, 480)]) (.leaf [(45, 48, 720), (48, 60, 240), (120, 160, 480)])))))) (.branch 80 (.contra 80 120 240) (.branch 96 (.branch 160 (.contra 96 160 240) (.leaf [(16, 18, 144), (20, 36, 45), (40, 60, 120), (72, 96, 288), (96, 120, 480)])) (.branch 36 (.leaf [(16, 18, 144), (20, 36, 45), (32, 36, 288), (36, 60, 90), (120, 160, 480)]) (.leaf [(16, 18, 144), (32, 40, 160), (45, 72, 120), (288, 480, 720)])))))) (.branch 72 (.branch 96 (.branch 360 (.leaf [(16, 18, 144), (20, 36, 45), (32, 40, 160), (48, 80, 120), (60, 72, 360), (72, 90, 360), (72, 96, 288), (96, 120, 480)]) (.branch 48 (.branch 80 (.contra 48 80 120) (.branch 144 (.contra 48 72 144) (.branch 32 (.contra 32 48 96) (.leaf [(20, 36, 45), (40, 60, 120), (72, 96, 288), (96, 120, 480)])))) (.leaf [(16, 18, 144), (20, 36, 45), (32, 40, 160), (72, 80, 720), (72, 96, 288), (96, 120, 480)]))) (.branch 360 (.leaf [(16, 18, 144), (20, 36, 45), (32, 40, 160), (48, 80, 120), (60, 72, 360), (72, 90, 360), (288, 480, 720)]) (.branch 720 (.branch 36 (.leaf [(16, 18, 144), (20, 36, 45), (32, 36, 288), (36, 60, 90), (48, 80, 120), (120, 160, 480)]) (.leaf [(16, 18, 144), (32, 40, 160), (45, 48, 720), (72, 80, 720), (288, 480, 720)])) (.branch 36 (.leaf [(16, 18, 144), (20, 36, 45), (32, 36, 288), (36, 60, 90), (48, 80, 120)]) (.leaf [(16, 18, 144), (32, 40, 160), (45, 72, 120), (48, 80, 120)]))))) (.branch 36 (.leaf [(16, 18, 144), (20, 36, 45), (32, 36, 288), (36, 40, 360), (36, 60, 90), (48, 80, 120), (96, 120, 480)]) (.branch 96 (.branch 80 (.branch 160 (.leaf [(16, 18, 144), (32, 40, 160), (45, 48, 720), (60, 96, 160), (80, 96, 480), (90, 120, 360)]) (.leaf [(16, 18, 144), (32, 48, 96), (40, 45, 360), (80, 90, 720), (80, 96, 480)])) (.leaf [(16, 18, 144), (32, 40, 160), (45, 48, 720), (90, 120, 360), (96, 120, 480)])) (.branch 720 (.leaf [(16, 18, 144), (32, 40, 160), (45, 48, 720), (80, 90, 720), (288, 480, 720)]) (.leaf [(16, 18, 144), (32, 40, 160), (48, 80, 120), (90, 120, 360)]))))))) (.branch 240 (.branch 144 (.branch 180 (.branch 60 (.leaf [(16, 18, 144), (20, 36, 45), (32, 40, 160), (48, 60, 240), (60, 72, 360), (60, 80, 240), (60, 90, 180), (96, 144, 288), (144, 180, 720)]) (.branch 720 (.contra 144 180 720) (.leaf [(16, 18, 144), (20, 36, 45), (32, 40, 160), (48, 72, 144), (80, 96, 480), (90, 144, 240), (144, 240, 360)]))) (.leaf [(16, 18, 144), (20, 36, 45), (32, 40, 160), (48, 60, 240), (72, 80, 720), (90, 144, 240), (96, 144, 288), (144, 240, 360)])) (.branch 60 (.branch 180 (.branch 360 (.leaf [(16, 20, 80), (32, 36, 288), (40, 45, 360), (48, 60, 240), (60, 72, 360), (60, 90, 180), (60, 96, 160), (180, 240, 720)]) (.leaf [(16, 20, 80), (32, 36, 288), (40, 48, 240), (45, 60, 180), (60, 90, 180), (60, 96, 160), (180, 240, 720)])) (.branch 360 (.leaf [(16, 20, 80), (32, 36, 288), (40, 45, 360), (48, 60, 240), (60, 72, 360), (60, 96, 160), (240, 360, 720)]) (.branch 80 (.contra 60 80 240) (.branch 48 (.contra 48 60 240) (.branch 160 (.leaf [(20, 36, 45), (32, 40, 160), (60, 96, 160), (160, 240, 480)]) (.leaf [(20, 36, 45), (40, 72, 90), (288, 480, 720)])))))) (.branch 720 (.branch 40 (.leaf [(16, 20, 80), (32, 36, 288), (40, 45, 360), (40, 48, 240), (40, 72, 90), (96, 160, 240), (180, 240, 720)]) (.leaf [(16, 20, 80), (32, 36, 288), (45, 48, 720), (72, 90, 360), (96, 160, 240), (180, 240, 720)])) (.branch 40 (.leaf [(16, 20, 80), (32, 36, 288), (40, 45, 360), (40, 48, 240), (40, 72, 90), (96, 160, 240)]) (.branch 96 (.branch 288 (.leaf [(16, 20, 80), (32, 36, 288), (72, 90, 360), (96, 160, 240), (180, 288, 480)]) (.leaf [(16, 20, 80), (32, 48, 96), (36, 45, 180), (72, 90, 360)])) (.leaf [(16, 20, 80), (32, 36, 288), (72, 90, 360), (160, 240, 480)])))))) (.branch 180 (.branch 36 (.branch 72 (.branch 144 (.branch 288 (.leaf [(16, 18, 144), (20, 36, 45), (32, 36, 288), (36, 40, 360), (36, 48, 144), (36, 60, 90), (72, 80, 720), (72, 96, 288)]) (.branch 45 (.contra 36 45 180) (.branch 80 (.contra 80 144 180) (.leaf [(16, 18, 144), (32, 40, 160), (36, 48, 144), (36, 60, 90), (144, 180, 720)])))) (.branch 45 (.contra 36 45 180) (.branch 90 (.branch 288 (.leaf [(16, 20, 80), (32, 36, 288), (36, 40, 360), (36, 60, 90), (72, 96, 288), (180, 288, 480)]) (.branch 60 (.contra 36 60 90) (.branch 80 (.leaf [(16, 20, 80), (32, 40, 160), (72, 80, 720), (72, 90, 360)]) (.leaf [(18, 20, 180), (32, 40, 160), (72, 90, 360)])))) (.branch 288 (.leaf [(16, 20, 80), (32, 36, 288), (36, 40, 360), (60, 96, 160), (180, 288, 480)]) (.branch 80 (.leaf [(16, 20, 80), (32, 40, 160), (60, 72, 360), (72, 80, 720)]) (.leaf [(18, 20, 180), (32, 40, 160), (60, 72, 360)])))))) (.branch 45 (.contra 36 45 180) (.branch 144 (.leaf [(16, 18, 144), (32, 36, 288), (36, 40, 360), (36, 48, 144), (36, 60, 90), (80, 96, 480)]) (.branch 288 (.leaf [(16, 20, 80), (32, 36, 288), (36, 40, 360), (36, 60, 90), (180, 288, 480)]) (.branch 60 (.branch 80 (.leaf [(16, 20, 80), (32, 40, 160), (36, 60, 90), (80, 96, 480)]) (.leaf [(18, 20, 180), (32, 40, 160), (36, 60, 90)])) (.branch 80 (.leaf [(16, 20, 80), (32, 40, 160), (80, 90, 720)]) (.leaf [(18, 20, 180), (32, 40, 160)]))))))) (.branch 72 (.branch 80 (.branch 96 (.branch 144 (.contra 80 144 180) (.leaf [(16, 20, 80), (32, 40, 160), (45, 48, 720), (60, 72, 360), (72, 96, 288), (80, 96, 480)])) (.branch 720 (.contra 72 80 720) (.leaf [(16, 18, 144), (32, 40, 160), (45, 60, 180), (72, 90, 360), (180, 288, 480)]))) (.branch 288 (.leaf [(16, 18, 144), (32, 40, 160), (45, 48, 720), (60, 72, 360), (72, 96, 288), (180, 288, 480)]) (.branch 60 (.leaf [(16, 18, 144), (32, 40, 160), (45, 48, 720), (60, 72, 360), (60, 90, 180)]) (.leaf [(16, 18, 144), (32, 40, 160), (45, 48, 720), (72, 90, 360)])))) (.branch 80 (.branch 96 (.branch 144 (.contra 80 144 180) (.leaf [(16, 20, 80), (32, 40, 160), (45, 48, 720), (60, 90, 180), (80, 96, 480)])) (.leaf [(16, 18, 144), (32, 40, 160), (45, 48, 720), (60, 90, 180), (180, 288, 480)])) (.leaf [(16, 18, 144), (32, 40, 160), (45, 48, 720), (60, 90, 180), (180, 288, 480)])))) (.branch 72 (.branch 36 (.branch 96 (.branch 288 (.contra 72 96 288) (.branch 40 (.leaf [(16, 18, 144), (20, 36, 45), (32, 40, 160), (36, 40, 360), (36, 60, 90), (72, 80, 720)]) (.leaf [(16, 18, 144), (20, 36, 45), (32, 48, 96), (36, 60, 90), (72, 80, 720)]))) (.leaf [(16, 18, 144), (20, 36, 45), (32, 36, 288), (36, 40, 360), (36, 60, 90), (72, 80, 720)])) (.branch 96 (.leaf [(16, 18, 144), (32, 40, 160), (45, 48, 720), (60, 72, 360), (72, 96, 288), (80, 96, 480)]) (.branch 360 (.leaf [(16, 18, 144), (32, 40, 160), (45, 48, 720), (60, 72, 360), (72, 90, 360)]) (.branch 720 (.leaf [(16, 18, 144), (32, 40, 160), (45, 48, 720), (72, 80, 720)]) (.branch 16 (.leaf [(16, 18, 144), (16, 20, 80), (32, 40, 160)]) (.leaf [(32, 40, 160), (48, 72, 144)])))))) (.branch 36 (.leaf [(16, 18, 144), (20, 36, 45), (32, 36, 288), (36, 40, 360), (36, 60, 90), (80, 96, 480)]) (.branch 96 (.branch 80 (.branch 160 (.leaf [(16, 18, 144), (32, 40, 160), (45, 48, 720), (60, 96, 160), (80, 96, 480)]) (.leaf [(16, 18, 144), (32, 48, 96), (40, 45, 360), (80, 90, 720)])) (.branch 160 (.leaf [(16, 18, 144), (32, 40, 160), (45, 48, 720), (60, 96, 160)]) (.leaf [(16, 18, 144), (32, 48, 96), (40, 45, 360)]))) (.branch 720 (.leaf [(16, 18, 144), (32, 40, 160), (45, 48, 720), (80, 90, 720)]) (.branch 16 (.leaf [(16, 18, 144), (16, 20, 80), (32, 40, 160)]) (.branch 40 (.leaf [(32, 40, 160), (40, 45, 360)]) (.leaf [(160, 288, 360)]))))))))))
theorem g1_drop_ge_10 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    10 ≤ dropList S (g1_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g1_nodes 10 (is302Free_fiber hS hm) g1_cert (by decide)
#print axioms g1_drop_ge_10

def g2_nodes : List Nat := [36, 42, 48, 54, 56, 63, 72, 84, 112, 144, 168, 189, 216, 252, 336, 378, 432, 504, 756, 1008, 1512, 3024]
def g2_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 336 (.branch 504 (.branch 252 (.branch 1512 (.branch 144 (.contra 144 252 336) (.branch 56 (.branch 84 (.leaf [(36, 42, 252), (48, 54, 432), (56, 63, 504), (56, 72, 252), (56, 84, 168), (84, 112, 336), (189, 216, 1512), (252, 336, 1008), (252, 378, 756)]) (.leaf [(36, 42, 252), (48, 54, 432), (56, 63, 504), (56, 72, 252), (112, 168, 336), (189, 216, 1512), (252, 336, 1008), (252, 378, 756)])) (.leaf [(36, 42, 252), (48, 54, 432), (63, 72, 504), (84, 112, 336), (168, 189, 1512), (216, 252, 1512), (252, 336, 1008), (252, 378, 756)]))) (.branch 144 (.contra 144 252 336) (.leaf [(36, 42, 252), (48, 54, 432), (56, 63, 504), (72, 84, 504), (112, 168, 336), (189, 252, 756), (216, 378, 504), (252, 336, 1008)]))) (.branch 432 (.leaf [(36, 48, 144), (42, 54, 189), (56, 63, 504), (72, 84, 504), (112, 168, 336), (216, 378, 504), (336, 432, 1512), (336, 504, 1008), (432, 504, 3024)]) (.leaf [(36, 48, 144), (42, 54, 189), (56, 63, 504), (72, 84, 504), (112, 168, 336), (216, 378, 504), (336, 504, 1008), (504, 756, 1512)]))) (.branch 252 (.leaf [(36, 42, 252), (48, 54, 432), (56, 72, 252), (63, 84, 252), (112, 168, 336), (144, 252, 336), (189, 216, 1512), (252, 336, 1008), (252, 378, 756)]) (.branch 48 (.branch 168 (.leaf [(36, 48, 144), (42, 48, 336), (48, 54, 432), (48, 56, 336), (48, 84, 112), (168, 189, 1512), (168, 216, 756), (336, 378, 3024)]) (.leaf [(36, 48, 144), (42, 48, 336), (48, 54, 432), (48, 56, 336), (48, 84, 112), (189, 216, 1512), (336, 378, 3024)])) (.branch 168 (.leaf [(36, 63, 84), (42, 54, 189), (112, 168, 336), (144, 168, 1008), (168, 216, 756), (336, 378, 3024), (336, 432, 1512)]) (.branch 432 (.leaf [(36, 63, 84), (42, 54, 189), (144, 216, 432), (336, 378, 3024), (336, 432, 1512), (432, 756, 1008)]) (.branch 54 (.leaf [(36, 63, 84), (42, 54, 189), (54, 56, 1512), (54, 72, 216), (336, 378, 3024)]) (.branch 3024 (.leaf [(36, 63, 84), (189, 216, 1512), (336, 378, 3024), (756, 1008, 3024)]) (.branch 63 (.leaf [(36, 63, 84), (63, 112, 144), (189, 216, 1512)]) (.leaf [(84, 112, 336), (189, 216, 1512)]))))))))) (.branch 504 (.branch 252 (.branch 1512 (.leaf [(36, 42, 252), (48, 54, 432), (56, 63, 504), (72, 84, 504), (112, 144, 504), (168, 189, 1512), (216, 252, 1512), (252, 378, 756), (1008, 1512, 3024)]) (.branch 63 (.branch 144 (.leaf [(36, 42, 252), (48, 54, 432), (56, 63, 504), (63, 72, 504), (63, 84, 252), (63, 112, 144), (144, 168, 1008), (189, 252, 756)]) (.branch 84 (.contra 63 84 252) (.branch 756 (.leaf [(36, 42, 252), (48, 54, 432), (56, 63, 504), (63, 72, 504), (168, 216, 756), (189, 252, 756)]) (.leaf [(36, 42, 252), (48, 54, 432), (56, 63, 504), (63, 72, 504), (168, 252, 504)])))) (.branch 144 (.leaf [(36, 42, 252), (48, 54, 432), (56, 72, 252), (112, 144, 504), (144, 168, 1008), (189, 252, 756), (216, 378, 504)]) (.branch 756 (.leaf [(36, 42, 252), (48, 54, 432), (56, 72, 252), (168, 216, 756), (189, 252, 756), (252, 378, 756)]) (.leaf [(36, 42, 252), (48, 54, 432), (56, 72, 252), (168, 252, 504), (216, 378, 504)]))))) (.branch 144 (.leaf [(36, 48, 144), (42, 54, 189), (56, 63, 504), (72, 84, 504), (112, 144, 504), (144, 168, 1008), (144, 216, 432), (378, 504, 1512)]) (.branch 1512 (.branch 54 (.leaf [(36, 63, 84), (42, 54, 189), (48, 54, 432), (54, 56, 1512), (54, 72, 216), (378, 504, 1512), (504, 756, 1512)]) (.branch 84 (.leaf [(36, 63, 84), (42, 56, 168), (48, 84, 112), (72, 84, 504), (189, 216, 1512), (378, 432, 3024)]) (.leaf [(42, 56, 168), (63, 72, 504), (189, 216, 1512), (378, 432, 3024), (504, 756, 1512)]))) (.branch 54 (.branch 63 (.leaf [(36, 63, 84), (42, 54, 189), (48, 54, 432), (54, 63, 378), (54, 72, 216), (56, 63, 504)]) (.leaf [(42, 54, 189), (48, 54, 432), (54, 72, 216), (56, 84, 168), (756, 1008, 3024)])) (.branch 84 (.leaf [(36, 63, 84), (42, 56, 168), (48, 84, 112), (72, 84, 504), (216, 378, 504)]) (.leaf [(42, 56, 168), (63, 72, 504), (216, 378, 504), (432, 504, 3024)])))))) (.branch 252 (.branch 54 (.branch 144 (.branch 168 (.branch 216 (.branch 756 (.contra 168 216 756) (.branch 1512 (.contra 216 252 1512) (.leaf [(36, 42, 252), (48, 54, 432), (54, 63, 378), (54, 72, 216), (56, 84, 168), (144, 168, 1008)]))) (.branch 48 (.leaf [(36, 42, 252), (48, 54, 432), (48, 72, 144), (48, 84, 112), (54, 56, 1512), (54, 63, 378), (144, 168, 1008)]) (.branch 56 (.leaf [(36, 42, 252), (54, 56, 1512), (54, 63, 378), (56, 72, 252), (56, 84, 168), (144, 168, 1008)]) (.branch 63 (.leaf [(36, 42, 252), (54, 63, 378), (63, 84, 252), (63, 112, 144), (144, 168, 1008)]) (.leaf [(36, 42, 252), (144, 168, 1008), (168, 189, 1512), (252, 378, 756)]))))) (.branch 48 (.leaf [(36, 42, 252), (48, 54, 432), (48, 72, 144), (48, 84, 112), (54, 56, 1512), (54, 63, 378), (189, 252, 756)]) (.branch 63 (.leaf [(36, 42, 252), (54, 56, 1512), (54, 63, 378), (54, 72, 216), (63, 84, 252), (63, 112, 144)]) (.leaf [(36, 42, 252), (54, 56, 1512), (54, 72, 216), (189, 252, 756), (378, 432, 3024)])))) (.branch 756 (.leaf [(36, 42, 252), (48, 54, 432), (54, 56, 1512), (54, 63, 378), (54, 72, 216), (189, 252, 756), (756, 1008, 3024)]) (.branch 1512 (.leaf [(36, 42, 252), (48, 54, 432), (54, 56, 1512), (54, 63, 378), (54, 72, 216), (168, 189, 1512)]) (.leaf [(36, 42, 252), (48, 54, 432), (54, 63, 378), (54, 72, 216), (56, 84, 168)])))) (.branch 144 (.leaf [(36, 42, 252), (48, 72, 144), (56, 84, 168), (63, 112, 144), (144, 216, 432), (189, 252, 756), (1008, 1512, 3024)]) (.branch 756 (.leaf [(36, 42, 252), (48, 84, 112), (56, 72, 252), (168, 189, 1512), (252, 378, 756), (432, 756, 1008)]) (.leaf [(36, 42, 252), (48, 84, 112), (56, 72, 252), (168, 189, 1512), (378, 432, 3024)])))) (.branch 54 (.branch 144 (.branch 168 (.branch 48 (.leaf [(36, 48, 144), (42, 54, 189), (48, 54, 432), (48, 72, 144), (48, 84, 112), (54, 56, 1512), (54, 63, 378)]) (.leaf [(36, 63, 84), (42, 54, 189), (54, 56, 1512), (54, 72, 216), (144, 168, 1008), (378, 432, 3024)])) (.leaf [(36, 48, 144), (42, 54, 189), (54, 56, 1512), (54, 63, 378), (54, 72, 216), (432, 756, 1008)])) (.leaf [(36, 63, 84), (42, 54, 189), (48, 54, 432), (54, 56, 1512), (54, 72, 216), (756, 1008, 3024)])) (.branch 144 (.branch 168 (.leaf [(36, 48, 144), (42, 56, 168), (63, 112, 144), (144, 168, 1008), (144, 216, 432), (168, 189, 1512)]) (.branch 48 (.leaf [(36, 48, 144), (48, 72, 144), (48, 84, 112), (144, 216, 432), (756, 1008, 3024)]) (.branch 432 (.leaf [(36, 63, 84), (144, 216, 432), (378, 432, 3024), (432, 756, 1008)]) (.leaf [(36, 63, 84), (189, 216, 1512), (756, 1008, 3024)])))) (.branch 168 (.leaf [(36, 63, 84), (42, 56, 168), (168, 189, 1512), (168, 216, 756), (378, 432, 3024)]) (.branch 1008 (.branch 3024 (.leaf [(36, 63, 84), (189, 216, 1512), (378, 432, 3024), (756, 1008, 3024)]) (.leaf [(36, 63, 84), (189, 216, 1512), (432, 756, 1008)])) (.leaf [(36, 63, 84), (189, 216, 1512), (378, 432, 3024)]))))))))
theorem g2_drop_ge_10 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    10 ≤ dropList S (g2_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g2_nodes 10 (is302Free_fiber hS hm) g2_cert (by decide)
#print axioms g2_drop_ge_10

def g3_nodes : List Nat := [6, 7, 8, 9, 12, 14, 18, 21, 24, 28, 36, 42, 56, 63, 72, 84, 126, 168, 252, 504]
def g3_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 84 (.branch 24 (.branch 42 (.branch 72 (.branch 168 (.branch 36 (.contra 24 36 72) (.branch 56 (.contra 24 42 56) (.branch 21 (.contra 21 24 168) (.leaf [(6, 7, 42), (8, 9, 72), (12, 14, 84), (18, 24, 72), (24, 28, 168), (42, 63, 126)])))) (.leaf [(6, 7, 42), (8, 9, 72), (12, 14, 84), (18, 21, 126), (24, 36, 72), (24, 42, 56), (28, 42, 84), (63, 72, 504)])) (.branch 168 (.leaf [(6, 7, 42), (8, 12, 24), (14, 18, 63), (21, 24, 168), (24, 28, 168), (24, 42, 56), (36, 42, 252), (126, 168, 504)]) (.branch 12 (.leaf [(6, 7, 42), (8, 12, 24), (9, 12, 36), (12, 14, 84), (12, 21, 28), (24, 42, 56), (42, 63, 126)]) (.branch 63 (.leaf [(6, 7, 42), (14, 18, 63), (21, 28, 84), (24, 42, 56), (36, 42, 252), (42, 63, 126)]) (.branch 6 (.leaf [(6, 7, 42), (6, 8, 24), (6, 9, 18), (14, 21, 42), (24, 42, 56)]) (.branch 21 (.leaf [(7, 8, 56), (14, 21, 42), (18, 21, 126), (21, 28, 84)]) (.branch 28 (.contra 28 42 84) (.leaf [(7, 8, 56), (36, 42, 252)])))))))) (.branch 72 (.branch 168 (.leaf [(6, 8, 24), (9, 12, 36), (14, 18, 63), (21, 24, 168), (24, 28, 168), (56, 72, 252), (72, 84, 504), (72, 126, 168)]) (.branch 12 (.leaf [(6, 8, 24), (9, 12, 36), (12, 14, 84), (12, 21, 28), (18, 24, 72), (56, 63, 504), (84, 126, 252)]) (.leaf [(6, 8, 24), (14, 18, 63), (21, 28, 84), (24, 36, 72), (56, 72, 252), (72, 84, 504)]))) (.branch 12 (.branch 168 (.branch 18 (.branch 21 (.contra 21 24 168) (.leaf [(6, 8, 24), (9, 12, 36), (12, 14, 84), (24, 28, 168), (56, 63, 504), (84, 126, 252)])) (.leaf [(6, 8, 24), (9, 12, 36), (12, 14, 84), (12, 21, 28), (56, 63, 504), (84, 126, 252)])) (.leaf [(6, 8, 24), (9, 12, 36), (12, 14, 84), (12, 21, 28), (56, 63, 504), (84, 126, 252)])) (.branch 168 (.leaf [(6, 8, 24), (14, 18, 63), (21, 24, 168), (24, 28, 168), (56, 84, 168), (84, 126, 252)]) (.branch 63 (.leaf [(6, 8, 24), (14, 18, 63), (21, 28, 84), (36, 63, 84), (56, 63, 504)]) (.branch 126 (.leaf [(6, 8, 24), (18, 21, 126), (28, 36, 126), (84, 126, 252)]) (.branch 6 (.leaf [(6, 8, 24), (6, 9, 18), (21, 28, 84)]) (.leaf [(7, 8, 56), (21, 28, 84)])))))))) (.branch 42 (.branch 63 (.branch 126 (.contra 42 63 126) (.branch 56 (.leaf [(6, 7, 42), (8, 9, 72), (12, 14, 84), (21, 28, 84), (36, 42, 252), (42, 56, 168), (56, 63, 504)]) (.branch 12 (.leaf [(6, 7, 42), (8, 9, 72), (12, 14, 84), (12, 18, 36), (12, 21, 28), (63, 84, 252)]) (.leaf [(6, 7, 42), (8, 9, 72), (14, 18, 63), (21, 28, 84), (36, 42, 252)])))) (.leaf [(6, 7, 42), (8, 9, 72), (12, 14, 84), (18, 21, 126), (28, 42, 84), (36, 42, 252), (42, 56, 168)])) (.leaf [(6, 9, 18), (7, 8, 56), (12, 14, 84), (21, 28, 84), (36, 63, 84), (72, 84, 504), (84, 126, 252)]))) (.branch 24 (.branch 42 (.branch 72 (.branch 168 (.leaf [(6, 7, 42), (8, 9, 72), (12, 18, 36), (14, 21, 42), (24, 28, 168), (24, 42, 56), (42, 63, 126), (168, 252, 504)]) (.branch 18 (.contra 18 24 72) (.leaf [(6, 7, 42), (8, 9, 72), (12, 21, 28), (24, 36, 72), (24, 42, 56), (42, 63, 126)]))) (.branch 168 (.leaf [(6, 7, 42), (8, 12, 24), (14, 18, 63), (21, 24, 168), (24, 28, 168), (24, 42, 56), (36, 42, 252)]) (.branch 12 (.leaf [(6, 7, 42), (8, 12, 24), (9, 12, 36), (12, 21, 28), (14, 18, 63), (24, 42, 56)]) (.branch 6 (.leaf [(6, 7, 42), (6, 8, 24), (6, 9, 18), (14, 21, 42), (24, 42, 56)]) (.branch 56 (.contra 24 42 56) (.branch 126 (.branch 14 (.leaf [(14, 18, 63), (14, 21, 42), (28, 36, 126)]) (.leaf [(18, 21, 126), (28, 36, 126)])) (.leaf [(14, 18, 63), (36, 42, 252)]))))))) (.branch 72 (.branch 18 (.contra 18 24 72) (.branch 168 (.leaf [(6, 8, 24), (9, 12, 36), (21, 24, 168), (24, 28, 168), (56, 63, 504), (72, 126, 168)]) (.branch 8 (.leaf [(6, 8, 24), (7, 8, 56), (8, 9, 72), (8, 12, 24), (24, 36, 72)]) (.branch 36 (.contra 24 36 72) (.branch 56 (.leaf [(12, 21, 28), (56, 63, 504), (56, 72, 252)]) (.leaf [(12, 21, 28), (63, 72, 504)])))))) (.branch 12 (.branch 18 (.branch 168 (.branch 8 (.contra 8 12 24) (.leaf [(6, 9, 18), (12, 18, 36), (12, 21, 28), (14, 18, 63), (126, 168, 504)])) (.branch 8 (.contra 8 12 24) (.leaf [(6, 9, 18), (12, 18, 36), (12, 21, 28), (14, 18, 63)]))) (.branch 168 (.branch 8 (.contra 8 12 24) (.branch 28 (.contra 24 28 168) (.leaf [(9, 12, 36), (21, 24, 168), (56, 63, 504)]))) (.leaf [(6, 8, 24), (9, 12, 36), (12, 21, 28), (56, 63, 504)]))) (.branch 168 (.leaf [(6, 8, 24), (14, 18, 63), (21, 24, 168), (24, 28, 168), (126, 168, 504)]) (.branch 18 (.branch 6 (.leaf [(6, 8, 24), (6, 9, 18), (14, 18, 63), (18, 21, 126)]) (.leaf [(7, 8, 56), (14, 18, 63), (18, 21, 126)])) (.leaf [(6, 8, 24), (28, 36, 126), (56, 63, 504)])))))) (.branch 42 (.branch 126 (.branch 18 (.branch 36 (.leaf [(6, 7, 42), (8, 9, 72), (12, 18, 36), (14, 18, 63), (18, 21, 126), (28, 36, 126), (36, 42, 252)]) (.branch 56 (.branch 63 (.contra 42 63 126) (.branch 168 (.contra 42 56 168) (.branch 21 (.contra 18 21 126) (.branch 6 (.leaf [(6, 7, 42), (6, 9, 18), (56, 72, 252)]) (.leaf [(7, 8, 56), (56, 72, 252)]))))) (.leaf [(6, 7, 42), (8, 9, 72), (12, 21, 28), (14, 18, 63), (126, 168, 504)]))) (.leaf [(6, 7, 42), (8, 9, 72), (12, 21, 28), (36, 42, 252), (42, 56, 168), (42, 63, 126)])) (.branch 56 (.leaf [(6, 7, 42), (8, 9, 72), (12, 18, 36), (14, 21, 42), (42, 56, 168), (56, 63, 504)]) (.leaf [(6, 7, 42), (8, 9, 72), (12, 18, 36), (14, 21, 42), (168, 252, 504)]))) (.branch 18 (.leaf [(6, 9, 18), (7, 8, 56), (12, 18, 36), (14, 18, 63), (18, 21, 126), (168, 252, 504)]) (.branch 72 (.branch 504 (.branch 56 (.leaf [(7, 8, 56), (9, 12, 36), (56, 63, 504), (56, 72, 252), (72, 126, 168)]) (.leaf [(8, 9, 72), (12, 21, 28), (63, 72, 504), (72, 126, 168)])) (.branch 8 (.leaf [(7, 8, 56), (8, 9, 72), (12, 21, 28), (72, 126, 168)]) (.leaf [(9, 12, 36), (56, 72, 252), (72, 126, 168)]))) (.branch 504 (.branch 12 (.leaf [(7, 8, 56), (9, 12, 36), (12, 21, 28), (126, 168, 504)]) (.leaf [(7, 8, 56), (28, 36, 126), (168, 252, 504)])) (.branch 12 (.leaf [(7, 8, 56), (9, 12, 36), (12, 21, 28)]) (.leaf [(7, 8, 56), (28, 36, 126)]))))))))
theorem g3_drop_ge_9 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    9 ≤ dropList S (g3_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g3_nodes 9 (is302Free_fiber hS hm) g3_cert (by decide)
#print axioms g3_drop_ge_9

def g4_nodes : List Nat := [66, 88, 99, 132, 154, 168, 198, 231, 252, 264, 308, 396, 504, 616, 693, 792, 924, 1386, 1848, 2772]
def g4_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 396 (.branch 792 (.branch 924 (.branch 1848 (.branch 132 (.leaf [(66, 88, 264), (99, 132, 396), (132, 154, 924), (132, 168, 616), (132, 198, 396), (132, 231, 308), (252, 396, 693), (396, 504, 1848), (792, 1386, 1848)]) (.branch 252 (.branch 504 (.contra 396 504 1848) (.branch 198 (.contra 198 252 924) (.leaf [(66, 88, 264), (154, 168, 1848), (231, 252, 2772), (252, 308, 1386), (252, 396, 693), (616, 924, 1848)]))) (.branch 264 (.contra 264 396 792) (.leaf [(66, 99, 198), (154, 168, 1848), (231, 308, 924), (396, 504, 1848), (396, 693, 924), (616, 792, 2772)])))) (.branch 132 (.leaf [(66, 88, 264), (99, 132, 396), (132, 154, 924), (132, 168, 616), (132, 198, 396), (132, 231, 308), (252, 396, 693), (504, 792, 1386)]) (.branch 252 (.branch 198 (.contra 198 252 924) (.branch 2772 (.branch 308 (.leaf [(66, 88, 264), (154, 252, 396), (168, 231, 616), (252, 308, 1386), (252, 396, 693), (308, 504, 792)]) (.leaf [(66, 88, 264), (154, 252, 396), (168, 231, 616), (252, 396, 693), (504, 792, 1386)])) (.leaf [(66, 88, 264), (154, 252, 396), (168, 231, 616), (252, 308, 1386), (252, 396, 693)]))) (.branch 198 (.branch 1386 (.leaf [(66, 88, 264), (154, 198, 693), (168, 231, 616), (308, 396, 1386), (504, 792, 1386), (924, 1386, 2772)]) (.branch 264 (.contra 198 264 792) (.leaf [(66, 99, 198), (154, 198, 693), (168, 231, 616), (308, 504, 792)]))) (.branch 2772 (.branch 308 (.leaf [(66, 88, 264), (168, 231, 616), (308, 396, 1386), (308, 504, 792), (396, 693, 924)]) (.leaf [(66, 88, 264), (168, 231, 616), (396, 693, 924), (504, 792, 1386)])) (.leaf [(66, 88, 264), (168, 231, 616), (308, 396, 1386), (396, 693, 924)])))))) (.branch 264 (.contra 264 396 792) (.branch 504 (.branch 252 (.leaf [(66, 99, 198), (132, 168, 616), (154, 252, 396), (231, 252, 2772), (252, 308, 1386), (252, 396, 693), (396, 504, 1848)]) (.branch 132 (.branch 198 (.contra 132 198 396) (.leaf [(88, 99, 792), (132, 168, 616), (132, 231, 308), (396, 504, 1848), (504, 792, 1386)])) (.branch 1386 (.contra 504 792 1386) (.leaf [(66, 99, 198), (154, 168, 1848), (308, 504, 792), (504, 616, 2772)])))) (.branch 132 (.branch 198 (.contra 132 198 396) (.leaf [(88, 99, 792), (132, 168, 616), (132, 231, 308), (154, 252, 396), (792, 1386, 1848)])) (.branch 252 (.leaf [(66, 99, 198), (154, 168, 1848), (231, 252, 2772), (252, 308, 1386), (252, 396, 693)]) (.leaf [(66, 99, 198), (154, 168, 1848), (308, 396, 1386), (616, 792, 2772)])))))) (.branch 924 (.branch 132 (.leaf [(66, 88, 264), (99, 132, 396), (132, 154, 924), (132, 168, 616), (132, 198, 396), (132, 231, 308), (252, 396, 693), (396, 504, 1848)]) (.branch 252 (.branch 1848 (.branch 231 (.leaf [(66, 88, 264), (154, 168, 1848), (198, 231, 1386), (231, 252, 2772), (231, 308, 924), (252, 396, 693), (396, 504, 1848)]) (.leaf [(66, 88, 264), (154, 168, 1848), (198, 252, 924), (252, 308, 1386), (252, 396, 693), (396, 504, 1848)])) (.branch 198 (.contra 198 252 924) (.leaf [(66, 88, 264), (154, 252, 396), (168, 231, 616), (252, 308, 1386), (252, 396, 693)]))) (.branch 1848 (.leaf [(66, 88, 264), (154, 168, 1848), (198, 231, 1386), (396, 504, 1848), (396, 693, 924), (616, 924, 1848)]) (.branch 198 (.branch 231 (.leaf [(66, 88, 264), (154, 198, 693), (168, 231, 616), (198, 231, 1386), (231, 308, 924)]) (.leaf [(66, 88, 264), (154, 198, 693), (308, 396, 1386), (504, 616, 2772)])) (.leaf [(66, 88, 264), (168, 231, 616), (308, 396, 1386), (396, 693, 924)]))))) (.branch 132 (.leaf [(66, 88, 264), (99, 132, 396), (132, 168, 616), (132, 198, 396), (132, 231, 308), (154, 252, 396), (396, 504, 1848)]) (.branch 252 (.branch 1848 (.branch 231 (.leaf [(66, 88, 264), (154, 168, 1848), (198, 231, 1386), (231, 252, 2772), (252, 396, 693), (396, 504, 1848)]) (.leaf [(66, 88, 264), (154, 168, 1848), (252, 308, 1386), (252, 396, 693), (396, 504, 1848)])) (.branch 198 (.branch 231 (.leaf [(66, 88, 264), (154, 198, 693), (168, 231, 616), (198, 231, 1386), (231, 252, 2772)]) (.leaf [(66, 88, 264), (154, 198, 693), (168, 252, 504), (252, 308, 1386)])) (.leaf [(66, 88, 264), (154, 252, 396), (168, 231, 616), (252, 308, 1386)]))) (.branch 1848 (.branch 198 (.branch 231 (.branch 264 (.contra 231 264 1848) (.leaf [(66, 99, 198), (154, 168, 1848), (198, 231, 1386), (396, 504, 1848)])) (.leaf [(66, 88, 264), (154, 168, 1848), (308, 396, 1386), (396, 504, 1848)])) (.leaf [(66, 88, 264), (154, 168, 1848), (308, 396, 1386), (396, 504, 1848)])) (.leaf [(66, 88, 264), (154, 198, 693), (168, 231, 616), (308, 396, 1386)])))))) (.branch 231 (.branch 792 (.branch 924 (.branch 1848 (.branch 198 (.branch 264 (.contra 198 264 792) (.leaf [(66, 99, 198), (132, 154, 924), (168, 231, 616), (198, 231, 1386), (198, 252, 924), (231, 308, 924), (504, 693, 1848)])) (.leaf [(66, 88, 264), (132, 154, 924), (168, 231, 616), (231, 252, 2772), (231, 308, 924), (504, 693, 1848), (792, 1386, 1848)])) (.branch 198 (.leaf [(66, 88, 264), (132, 154, 924), (168, 231, 616), (198, 231, 1386), (198, 252, 924), (231, 308, 924), (693, 924, 2772)]) (.leaf [(66, 88, 264), (132, 154, 924), (168, 231, 616), (231, 252, 2772), (231, 308, 924), (504, 792, 1386)]))) (.branch 264 (.branch 504 (.leaf [(66, 88, 264), (132, 168, 616), (154, 198, 693), (231, 252, 2772), (231, 264, 1848), (308, 504, 792), (504, 792, 1386)]) (.branch 198 (.contra 198 264 792) (.branch 1848 (.contra 231 264 1848) (.branch 88 (.leaf [(66, 88, 264), (88, 99, 792), (88, 132, 264), (168, 231, 616)]) (.branch 616 (.branch 132 (.leaf [(132, 168, 616), (132, 231, 308), (231, 252, 2772)]) (.leaf [(168, 231, 616), (231, 252, 2772)])) (.leaf [(132, 231, 308), (231, 252, 2772)])))))) (.branch 504 (.leaf [(66, 99, 198), (132, 168, 616), (231, 252, 2772), (308, 504, 792), (504, 693, 1848), (504, 792, 1386)]) (.branch 168 (.branch 198 (.leaf [(66, 99, 198), (132, 168, 616), (154, 168, 1848), (198, 231, 1386), (231, 252, 2772)]) (.leaf [(88, 99, 792), (132, 168, 616), (154, 168, 1848), (231, 252, 2772)])) (.leaf [(66, 99, 198), (132, 231, 308), (231, 252, 2772), (792, 1386, 1848)]))))) (.branch 924 (.leaf [(66, 88, 264), (132, 154, 924), (168, 231, 616), (198, 231, 1386), (231, 252, 2772), (231, 308, 924), (504, 693, 1848)]) (.branch 168 (.branch 264 (.branch 1848 (.contra 231 264 1848) (.branch 132 (.leaf [(66, 88, 264), (132, 168, 616), (132, 231, 308), (154, 198, 693), (168, 252, 504)]) (.leaf [(66, 88, 264), (154, 198, 693), (168, 231, 616), (168, 252, 504)]))) (.branch 198 (.leaf [(66, 99, 198), (132, 168, 616), (154, 168, 1848), (168, 252, 504), (198, 231, 1386)]) (.branch 252 (.leaf [(132, 168, 616), (154, 168, 1848), (168, 252, 504), (231, 252, 2772)]) (.branch 616 (.contra 168 231 616) (.leaf [(132, 231, 308), (154, 168, 1848)]))))) (.branch 264 (.leaf [(66, 88, 264), (132, 231, 308), (154, 198, 693), (231, 252, 2772), (231, 264, 1848)]) (.leaf [(66, 99, 198), (132, 231, 308), (231, 252, 2772), (504, 693, 1848)]))))) (.branch 792 (.branch 504 (.leaf [(66, 88, 264), (132, 154, 924), (168, 252, 504), (308, 504, 792), (504, 616, 2772), (504, 693, 1848), (504, 792, 1386)]) (.branch 924 (.branch 198 (.branch 264 (.contra 198 264 792) (.leaf [(66, 99, 198), (132, 154, 924), (198, 252, 924), (616, 792, 2772), (792, 1386, 1848)])) (.branch 1848 (.branch 88 (.leaf [(66, 88, 264), (88, 99, 792), (132, 154, 924), (252, 308, 1386), (616, 792, 2772)]) (.branch 616 (.contra 616 924 1848) (.leaf [(132, 154, 924), (252, 308, 1386), (693, 924, 2772)]))) (.leaf [(66, 88, 264), (132, 154, 924), (252, 308, 1386), (616, 792, 2772)]))) (.branch 264 (.branch 88 (.leaf [(66, 88, 264), (88, 99, 792), (88, 132, 264), (154, 168, 1848), (198, 264, 792)]) (.branch 198 (.contra 198 264 792) (.branch 1848 (.branch 168 (.leaf [(132, 168, 616), (154, 168, 1848), (252, 308, 1386)]) (.leaf [(252, 308, 1386), (616, 792, 2772)])) (.leaf [(132, 168, 616), (252, 308, 1386)])))) (.branch 99 (.leaf [(66, 99, 198), (88, 99, 792), (132, 168, 616), (252, 308, 1386)]) (.leaf [(132, 168, 616), (154, 198, 693), (252, 308, 1386)]))))) (.branch 924 (.branch 1848 (.branch 132 (.leaf [(66, 88, 264), (132, 154, 924), (132, 168, 616), (198, 252, 924), (504, 693, 1848), (924, 1386, 2772)]) (.branch 198 (.branch 252 (.contra 198 252 924) (.branch 693 (.branch 2772 (.contra 693 924 2772) (.leaf [(66, 88, 264), (154, 168, 1848), (504, 693, 1848)])) (.leaf [(66, 88, 264), (154, 168, 1848), (504, 616, 2772)]))) (.leaf [(66, 88, 264), (154, 168, 1848), (252, 308, 1386), (504, 616, 2772)]))) (.branch 132 (.leaf [(66, 88, 264), (132, 154, 924), (132, 168, 616), (198, 252, 924), (693, 924, 2772)]) (.leaf [(66, 88, 264), (154, 198, 693), (168, 252, 504), (924, 1386, 2772)]))) (.branch 168 (.branch 264 (.branch 504 (.branch 1848 (.leaf [(66, 88, 264), (132, 168, 616), (154, 168, 1848), (168, 252, 504), (264, 308, 1848)]) (.leaf [(66, 88, 264), (132, 168, 616), (154, 198, 693), (168, 252, 504)])) (.leaf [(66, 88, 264), (132, 168, 616), (154, 168, 1848), (252, 308, 1386)])) (.leaf [(66, 99, 198), (132, 168, 616), (154, 168, 1848), (168, 252, 504)])) (.leaf [(66, 88, 264), (154, 198, 693), (252, 308, 1386), (504, 616, 2772)]))))))
theorem g4_drop_ge_9 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    9 ≤ dropList S (g4_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g4_nodes 9 (is302Free_fiber hS hm) g4_cert (by decide)
#print axioms g4_drop_ge_9

def g5_nodes : List Nat := [6, 8, 10, 12, 15, 20, 24, 30, 60]
def g5_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 12 (.branch 15 (.branch 60 (.contra 12 15 60) (.branch 6 (.leaf [(6, 8, 24), (6, 10, 15), (12, 20, 30)]) (.leaf [(8, 12, 24), (10, 15, 30)]))) (.leaf [(6, 8, 24), (10, 12, 60), (12, 20, 30)])) (.branch 15 (.leaf [(6, 8, 24), (10, 15, 30), (15, 20, 60)]) (.leaf [(6, 8, 24), (20, 30, 60)])))
theorem g5_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g5_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g5_nodes 4 (is302Free_fiber hS hm) g5_cert (by decide)
#print axioms g5_drop_ge_4

def g6_nodes : List Nat := [8, 10, 12, 15, 20, 24, 30, 40, 60]
def g6_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 60 (.branch 12 (.branch 15 (.contra 12 15 60) (.branch 8 (.leaf [(8, 10, 40), (8, 12, 24), (12, 20, 30)]) (.leaf [(10, 12, 60), (12, 20, 30)]))) (.branch 15 (.branch 40 (.leaf [(8, 10, 40), (15, 20, 60), (15, 24, 40)]) (.leaf [(10, 15, 30), (15, 20, 60)])) (.leaf [(8, 10, 40), (20, 30, 60)]))) (.branch 8 (.branch 10 (.leaf [(8, 10, 40), (8, 12, 24), (10, 15, 30)]) (.branch 12 (.leaf [(8, 12, 24), (12, 20, 30)]) (.leaf [(15, 24, 40)]))) (.branch 15 (.leaf [(10, 15, 30), (15, 24, 40)]) (.leaf [(12, 20, 30)]))))
theorem g6_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g6_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g6_nodes 4 (is302Free_fiber hS hm) g6_cert (by decide)
#print axioms g6_drop_ge_4

def g7_nodes : List Nat := [4, 5, 6, 10, 12, 15, 20, 30, 60]
def g7_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 12 (.branch 15 (.branch 20 (.leaf [(4, 5, 20), (6, 10, 15), (12, 15, 60), (12, 20, 30)]) (.branch 6 (.leaf [(4, 6, 12), (5, 6, 30), (6, 10, 15)]) (.branch 10 (.leaf [(10, 12, 60), (10, 15, 30)]) (.leaf [(12, 15, 60)])))) (.branch 20 (.leaf [(4, 5, 20), (10, 12, 60), (12, 20, 30)]) (.leaf [(4, 6, 12), (10, 12, 60)]))) (.branch 15 (.branch 20 (.leaf [(4, 5, 20), (6, 10, 15), (15, 20, 60)]) (.branch 6 (.leaf [(5, 6, 30), (6, 10, 15)]) (.leaf [(10, 15, 30)]))) (.branch 5 (.leaf [(4, 5, 20), (5, 6, 30)]) (.leaf [(20, 30, 60)]))))
theorem g7_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g7_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g7_nodes 4 (is302Free_fiber hS hm) g7_cert (by decide)
#print axioms g7_drop_ge_4

def g8_nodes : List Nat := [12, 14, 21, 24, 28, 42, 56, 84, 168]
def g8_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 21 (.branch 28 (.branch 42 (.branch 84 (.contra 21 28 84) (.leaf [(12, 21, 28), (14, 21, 42), (21, 24, 168)])) (.branch 84 (.contra 21 28 84) (.leaf [(12, 21, 28), (21, 24, 168)]))) (.branch 42 (.branch 56 (.branch 168 (.contra 42 56 168) (.leaf [(12, 14, 84), (24, 42, 56)])) (.leaf [(12, 14, 84), (21, 24, 168)])) (.leaf [(12, 14, 84), (21, 24, 168)]))) (.branch 42 (.branch 56 (.branch 84 (.branch 168 (.contra 42 56 168) (.leaf [(12, 14, 84), (24, 42, 56)])) (.branch 24 (.contra 24 42 56) (.leaf [(42, 56, 168)]))) (.leaf [(12, 14, 84), (24, 28, 168)])) (.leaf [(12, 14, 84), (24, 28, 168)])))
theorem g8_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g8_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g8_nodes 4 (is302Free_fiber hS hm) g8_cert (by decide)
#print axioms g8_drop_ge_4

def g9_nodes : List Nat := [12, 15, 18, 20, 30, 36, 45, 60, 180]
def g9_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 20 (.branch 30 (.branch 36 (.branch 45 (.contra 20 36 45) (.branch 12 (.contra 12 20 30) (.leaf [(15, 20, 60), (18, 20, 180)]))) (.branch 60 (.contra 20 30 60) (.leaf [(12, 20, 30), (18, 20, 180)]))) (.leaf [(12, 15, 60), (18, 20, 180), (20, 36, 45)])) (.branch 36 (.branch 45 (.leaf [(12, 15, 60), (18, 30, 45), (36, 45, 180)]) (.leaf [(12, 15, 60), (30, 36, 180)])) (.leaf [(12, 15, 60), (18, 30, 45)])))
theorem g9_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g9_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g9_nodes 4 (is302Free_fiber hS hm) g9_cert (by decide)
#print axioms g9_drop_ge_4

def g10_nodes : List Nat := [21, 30, 35, 42, 60, 70, 84, 105, 210]
def g10_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 210 (.branch 30 (.leaf [(21, 30, 70), (30, 35, 210), (30, 42, 105), (60, 84, 210)]) (.leaf [(35, 42, 210), (60, 84, 210), (70, 105, 210)])) (.branch 30 (.leaf [(21, 30, 70), (30, 42, 105), (35, 60, 84)]) (.leaf [(35, 60, 84), (42, 70, 105)])))
theorem g10_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g10_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g10_nodes 4 (is302Free_fiber hS hm) g10_cert (by decide)
#print axioms g10_drop_ge_4

def g11_nodes : List Nat := [28, 35, 42, 60, 70, 84, 105, 140, 210]
def g11_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 42 (.branch 60 (.branch 84 (.branch 140 (.contra 42 60 140) (.leaf [(28, 42, 84), (35, 42, 210), (42, 70, 105)])) (.branch 105 (.branch 140 (.contra 42 60 140) (.leaf [(35, 42, 210), (42, 70, 105)])) (.branch 35 (.leaf [(28, 35, 140), (35, 42, 210)]) (.leaf [(42, 60, 140)])))) (.branch 210 (.branch 28 (.leaf [(28, 35, 140), (28, 42, 84), (42, 70, 105)]) (.leaf [(35, 42, 210), (42, 70, 105)])) (.leaf [(28, 35, 140), (42, 70, 105)]))) (.branch 60 (.branch 84 (.branch 140 (.leaf [(28, 35, 140), (60, 84, 210), (60, 105, 140)]) (.leaf [(35, 60, 84), (60, 84, 210)])) (.leaf [(28, 35, 140), (70, 105, 210)])) (.leaf [(28, 35, 140), (70, 105, 210)])))
theorem g11_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g11_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g11_nodes 4 (is302Free_fiber hS hm) g11_cert (by decide)
#print axioms g11_drop_ge_4

def g12_nodes : List Nat := [45, 63, 70, 90, 105, 126, 210, 315, 630]
def g12_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 70 (.leaf [(45, 70, 126), (63, 70, 630), (70, 90, 315), (70, 105, 210)]) (.branch 90 (.leaf [(63, 90, 210), (90, 105, 630), (90, 126, 315)]) (.branch 126 (.leaf [(105, 126, 630), (126, 210, 315)]) (.leaf [(210, 315, 630)]))))
theorem g12_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g12_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g12_nodes 4 (is302Free_fiber hS hm) g12_cert (by decide)
#print axioms g12_drop_ge_4

def g13_nodes : List Nat := [90, 99, 110, 180, 198, 220, 495, 990, 1980]
def g13_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 99 (.branch 180 (.branch 220 (.contra 99 180 220) (.branch 90 (.leaf [(90, 99, 990), (90, 110, 495), (180, 198, 1980)]) (.leaf [(99, 110, 990), (180, 198, 1980)]))) (.branch 90 (.leaf [(90, 99, 990), (90, 110, 495), (198, 220, 1980)]) (.leaf [(99, 110, 990), (198, 220, 1980)]))) (.branch 180 (.leaf [(90, 110, 495), (180, 198, 1980), (180, 220, 990)]) (.leaf [(90, 110, 495), (198, 220, 1980)])))
theorem g13_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g13_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g13_nodes 4 (is302Free_fiber hS hm) g13_cert (by decide)
#print axioms g13_drop_ge_4

def g14_nodes : List Nat := [32, 36, 40, 45, 60, 72, 80, 90, 96, 120, 160, 180, 288, 360, 480, 720]
def g14_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 72 (.branch 120 (.branch 360 (.leaf [(32, 36, 288), (40, 45, 360), (60, 72, 360), (72, 80, 720), (72, 90, 360), (72, 120, 180), (96, 120, 480)]) (.leaf [(32, 36, 288), (40, 60, 120), (45, 72, 120), (72, 80, 720), (72, 120, 180), (96, 120, 480)])) (.branch 60 (.branch 90 (.branch 288 (.branch 360 (.contra 60 72 360) (.leaf [(32, 36, 288), (40, 72, 90), (45, 60, 180), (60, 96, 160), (72, 80, 720)])) (.branch 40 (.contra 40 72 90) (.leaf [(36, 45, 180), (60, 72, 360), (60, 96, 160), (72, 80, 720)]))) (.branch 288 (.leaf [(32, 36, 288), (40, 45, 360), (60, 96, 160), (72, 80, 720), (180, 288, 480)]) (.leaf [(32, 40, 160), (36, 45, 180), (60, 72, 360), (72, 80, 720)]))) (.branch 288 (.leaf [(32, 36, 288), (40, 45, 360), (72, 80, 720), (72, 96, 288), (180, 288, 480)]) (.leaf [(32, 40, 160), (36, 45, 180), (72, 80, 720), (72, 90, 360)])))) (.branch 60 (.branch 120 (.branch 180 (.branch 360 (.contra 120 180 360) (.leaf [(32, 36, 288), (40, 60, 120), (45, 60, 180), (60, 90, 180), (60, 96, 160)])) (.branch 40 (.contra 40 60 120) (.branch 480 (.branch 90 (.leaf [(32, 36, 288), (60, 96, 160), (80, 90, 720), (90, 120, 360)]) (.branch 96 (.contra 96 120 480) (.leaf [(32, 36, 288), (120, 160, 480)]))) (.leaf [(32, 36, 288), (60, 96, 160), (80, 90, 720)])))) (.branch 36 (.leaf [(32, 36, 288), (36, 40, 360), (36, 45, 180), (36, 60, 90), (60, 96, 160)]) (.branch 160 (.leaf [(32, 40, 160), (45, 60, 180), (60, 96, 160), (80, 90, 720)]) (.leaf [(40, 45, 360), (60, 90, 180), (80, 96, 480)])))) (.branch 360 (.branch 480 (.branch 120 (.leaf [(32, 36, 288), (40, 45, 360), (80, 90, 720), (96, 120, 480), (120, 160, 480)]) (.branch 288 (.leaf [(32, 36, 288), (40, 45, 360), (80, 90, 720), (160, 288, 360)]) (.leaf [(32, 40, 160), (36, 45, 180), (80, 90, 720)]))) (.leaf [(32, 36, 288), (40, 45, 360), (80, 90, 720), (120, 180, 360)])) (.branch 480 (.branch 288 (.leaf [(32, 36, 288), (80, 90, 720), (96, 120, 480), (180, 288, 480)]) (.leaf [(32, 40, 160), (36, 45, 180), (80, 90, 720)])) (.branch 32 (.leaf [(32, 36, 288), (32, 40, 160), (80, 90, 720)]) (.leaf [(36, 45, 180), (80, 90, 720)]))))))
theorem g14_drop_ge_7 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    7 ≤ dropList S (g14_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g14_nodes 7 (is302Free_fiber hS hm) g14_cert (by decide)
#print axioms g14_drop_ge_7

def g15_nodes : List Nat := [48, 56, 60, 80, 105, 112, 120, 140, 168, 240, 280, 336, 420, 560, 840, 1680]
def g15_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 240 (.branch 336 (.branch 840 (.contra 240 336 840) (.branch 105 (.branch 420 (.leaf [(48, 56, 336), (60, 80, 240), (105, 112, 1680), (105, 140, 420), (105, 168, 280), (240, 420, 560)]) (.leaf [(48, 56, 336), (60, 80, 240), (105, 112, 1680), (105, 168, 280), (140, 240, 336)])) (.leaf [(48, 56, 336), (60, 80, 240), (112, 120, 1680), (140, 240, 336), (168, 240, 560)]))) (.branch 120 (.branch 105 (.leaf [(48, 60, 240), (56, 105, 120), (80, 112, 280), (105, 120, 840), (105, 140, 420), (168, 240, 560)]) (.branch 420 (.leaf [(48, 60, 240), (80, 112, 280), (120, 140, 840), (120, 168, 420), (240, 420, 560)]) (.leaf [(48, 60, 240), (80, 112, 280), (120, 140, 840), (168, 240, 560)]))) (.branch 280 (.leaf [(48, 60, 240), (80, 112, 280), (105, 140, 420), (168, 240, 560), (240, 280, 1680)]) (.leaf [(48, 60, 240), (105, 112, 1680), (140, 168, 840), (240, 420, 560)])))) (.branch 105 (.branch 840 (.branch 120 (.contra 105 120 840) (.branch 336 (.leaf [(48, 56, 336), (60, 105, 140), (80, 105, 336), (105, 112, 1680), (105, 168, 280)]) (.leaf [(56, 60, 840), (80, 112, 280), (105, 140, 420), (560, 840, 1680)]))) (.branch 112 (.leaf [(48, 56, 336), (60, 105, 140), (80, 112, 280), (105, 112, 1680), (120, 168, 420)]) (.leaf [(48, 56, 336), (60, 105, 140), (105, 168, 280), (420, 560, 1680)]))) (.branch 840 (.branch 336 (.leaf [(48, 56, 336), (80, 112, 280), (120, 140, 840), (336, 420, 1680), (336, 560, 840)]) (.leaf [(48, 80, 120), (56, 60, 840), (112, 140, 560), (168, 280, 420)])) (.branch 112 (.leaf [(48, 56, 336), (80, 112, 280), (112, 120, 1680), (112, 140, 560)]) (.branch 420 (.leaf [(48, 56, 336), (120, 168, 420), (420, 560, 1680)]) (.branch 48 (.leaf [(48, 56, 336), (48, 80, 120)]) (.leaf [(280, 336, 1680)])))))))
theorem g15_drop_ge_7 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    7 ≤ dropList S (g15_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g15_nodes 7 (is302Free_fiber hS hm) g15_cert (by decide)
#print axioms g15_drop_ge_7

def g18_nodes : List Nat := [16, 20, 32, 36, 40, 45, 48, 60, 64, 72, 80, 90, 96, 120, 144, 160, 192, 240, 288, 360, 480, 576, 720]
def g18_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 240 (.branch 48 (.branch 72 (.branch 96 (.branch 120 (.branch 360 (.leaf [(16, 20, 80), (32, 36, 288), (40, 45, 360), (48, 60, 240), (48, 64, 192), (48, 72, 144), (72, 90, 360), (96, 120, 480), (96, 160, 240), (240, 360, 720)]) (.leaf [(16, 20, 80), (32, 36, 288), (40, 48, 240), (45, 48, 720), (48, 60, 240), (48, 64, 192), (48, 72, 144), (96, 120, 480), (96, 160, 240)])) (.branch 360 (.leaf [(16, 20, 80), (32, 36, 288), (40, 45, 360), (48, 60, 240), (48, 64, 192), (48, 72, 144), (72, 90, 360), (96, 160, 240), (240, 360, 720)]) (.leaf [(16, 20, 80), (32, 36, 288), (40, 48, 240), (45, 48, 720), (48, 60, 240), (48, 64, 192), (48, 72, 144), (96, 160, 240)]))) (.branch 360 (.leaf [(16, 20, 80), (32, 36, 288), (40, 45, 360), (48, 60, 240), (48, 64, 192), (48, 72, 144), (72, 90, 360), (120, 160, 480), (240, 360, 720)]) (.leaf [(16, 20, 80), (32, 36, 288), (40, 48, 240), (45, 48, 720), (48, 60, 240), (48, 64, 192), (48, 72, 144), (120, 160, 480)]))) (.branch 96 (.branch 120 (.branch 80 (.contra 48 80 120) (.branch 144 (.leaf [(20, 36, 45), (32, 40, 160), (48, 60, 240), (48, 64, 192), (90, 120, 360), (96, 120, 480), (96, 144, 288), (120, 144, 720)]) (.branch 160 (.contra 96 160 240) (.leaf [(20, 36, 45), (32, 48, 96), (40, 48, 240), (48, 60, 240), (48, 64, 192), (90, 120, 360)])))) (.branch 36 (.leaf [(16, 20, 80), (32, 36, 288), (36, 40, 360), (36, 48, 144), (36, 60, 90), (45, 48, 720), (48, 64, 192), (96, 160, 240)]) (.branch 160 (.contra 96 160 240) (.leaf [(16, 20, 80), (32, 48, 96), (40, 45, 360), (48, 60, 240), (48, 64, 192), (90, 144, 240)])))) (.branch 120 (.branch 360 (.leaf [(16, 20, 80), (32, 36, 288), (40, 45, 360), (48, 60, 240), (48, 64, 192), (90, 120, 360), (120, 144, 720), (120, 160, 480)]) (.leaf [(16, 20, 80), (32, 36, 288), (40, 48, 240), (45, 48, 720), (48, 60, 240), (48, 64, 192), (90, 144, 240)])) (.leaf [(16, 20, 80), (32, 36, 288), (40, 45, 360), (48, 60, 240), (48, 64, 192), (90, 144, 240), (160, 240, 480)])))) (.branch 360 (.leaf [(16, 20, 80), (32, 36, 288), (40, 45, 360), (60, 72, 360), (64, 96, 192), (90, 120, 360), (144, 240, 360), (160, 240, 480), (240, 360, 720)]) (.branch 96 (.branch 80 (.branch 120 (.contra 80 120 240) (.leaf [(16, 20, 80), (32, 36, 288), (40, 72, 90), (60, 80, 240), (64, 96, 192), (80, 96, 480), (96, 160, 240)])) (.branch 120 (.branch 160 (.contra 96 160 240) (.branch 288 (.branch 72 (.contra 72 96 288) (.leaf [(20, 36, 45), (40, 60, 120), (64, 96, 192), (90, 144, 240), (96, 120, 480)])) (.leaf [(20, 36, 45), (40, 60, 120), (64, 72, 576), (90, 144, 240), (96, 120, 480)]))) (.branch 288 (.branch 160 (.contra 96 160 240) (.leaf [(20, 36, 45), (40, 72, 90), (64, 96, 192), (96, 144, 288), (288, 480, 720)])) (.branch 160 (.contra 96 160 240) (.branch 90 (.leaf [(20, 36, 45), (40, 72, 90), (64, 96, 192), (90, 144, 240)]) (.branch 64 (.leaf [(20, 36, 45), (64, 72, 576), (64, 96, 192)]) (.leaf [(20, 36, 45), (144, 192, 576)]))))))) (.branch 80 (.branch 120 (.contra 80 120 240) (.leaf [(16, 20, 80), (32, 36, 288), (40, 72, 90), (60, 80, 240), (144, 192, 576), (160, 240, 480)])) (.branch 120 (.branch 36 (.leaf [(20, 36, 45), (32, 36, 288), (36, 60, 90), (64, 72, 576), (120, 144, 720), (120, 160, 480)]) (.branch 40 (.leaf [(32, 40, 160), (40, 60, 120), (40, 72, 90), (120, 144, 720), (192, 288, 576)]) (.leaf [(45, 72, 120), (90, 144, 240), (120, 160, 480), (192, 288, 576)]))) (.leaf [(20, 36, 45), (32, 40, 160), (64, 72, 576), (90, 144, 240), (288, 480, 720)])))))) (.branch 72 (.branch 96 (.branch 120 (.branch 48 (.branch 288 (.contra 72 96 288) (.branch 40 (.leaf [(16, 20, 80), (32, 40, 160), (36, 40, 360), (40, 60, 120), (40, 72, 90), (45, 48, 720), (48, 64, 192), (48, 72, 144)]) (.leaf [(16, 20, 80), (32, 48, 96), (36, 48, 144), (45, 48, 720), (48, 64, 192), (60, 72, 360), (96, 120, 480)]))) (.branch 288 (.contra 72 96 288) (.leaf [(16, 20, 80), (32, 40, 160), (36, 60, 90), (45, 72, 120), (64, 72, 576), (96, 120, 480), (120, 144, 720)]))) (.branch 288 (.contra 72 96 288) (.branch 48 (.branch 36 (.branch 40 (.leaf [(16, 20, 80), (32, 40, 160), (36, 40, 360), (36, 48, 144), (36, 60, 90), (45, 48, 720), (48, 64, 192)]) (.leaf [(16, 20, 80), (32, 48, 96), (36, 48, 144), (36, 60, 90), (45, 48, 720), (48, 64, 192)])) (.leaf [(16, 20, 80), (32, 40, 160), (45, 48, 720), (48, 64, 192), (48, 72, 144), (60, 72, 360)])) (.branch 40 (.branch 80 (.leaf [(16, 20, 80), (32, 40, 160), (36, 40, 360), (40, 72, 90), (64, 72, 576), (72, 80, 720)]) (.leaf [(20, 36, 45), (32, 40, 160), (40, 72, 90), (60, 72, 360), (64, 72, 576)])) (.branch 80 (.leaf [(16, 20, 80), (36, 60, 90), (64, 72, 576), (72, 80, 720), (80, 96, 480)]) (.branch 60 (.leaf [(20, 36, 45), (60, 72, 360), (60, 96, 160), (64, 72, 576)]) (.leaf [(20, 36, 45), (64, 72, 576), (72, 90, 360)]))))))) (.branch 120 (.branch 360 (.leaf [(16, 20, 80), (32, 36, 288), (40, 45, 360), (48, 64, 192), (60, 72, 360), (72, 90, 360), (120, 144, 720), (120, 160, 480)]) (.branch 48 (.leaf [(16, 20, 80), (32, 36, 288), (40, 60, 120), (45, 48, 720), (48, 64, 192), (48, 72, 144), (120, 160, 480)]) (.leaf [(16, 20, 80), (32, 36, 288), (40, 60, 120), (45, 72, 120), (64, 72, 576), (120, 144, 720)]))) (.branch 36 (.branch 360 (.branch 40 (.contra 36 40 360) (.branch 48 (.leaf [(16, 20, 80), (32, 36, 288), (36, 48, 144), (36, 60, 90), (45, 48, 720), (48, 64, 192)]) (.branch 288 (.leaf [(16, 20, 80), (32, 36, 288), (36, 60, 90), (64, 72, 576), (160, 288, 360)]) (.branch 80 (.leaf [(16, 20, 80), (36, 60, 90), (64, 72, 576), (72, 80, 720)]) (.leaf [(20, 36, 45), (36, 60, 90), (64, 72, 576)]))))) (.branch 48 (.leaf [(16, 20, 80), (32, 36, 288), (36, 48, 144), (36, 60, 90), (45, 48, 720), (48, 64, 192)]) (.branch 80 (.leaf [(16, 20, 80), (32, 36, 288), (36, 60, 90), (64, 72, 576), (72, 80, 720)]) (.leaf [(20, 36, 45), (32, 36, 288), (36, 60, 90), (64, 72, 576)])))) (.branch 360 (.leaf [(16, 20, 80), (32, 40, 160), (45, 48, 720), (60, 72, 360), (64, 72, 576), (72, 90, 360)]) (.branch 720 (.leaf [(16, 20, 80), (32, 40, 160), (45, 48, 720), (64, 72, 576), (288, 480, 720)]) (.branch 192 (.leaf [(16, 20, 80), (32, 40, 160), (48, 64, 192), (144, 192, 576)]) (.leaf [(16, 20, 80), (32, 40, 160), (48, 72, 144)]))))))) (.branch 96 (.branch 120 (.branch 36 (.branch 48 (.leaf [(16, 20, 80), (32, 36, 288), (36, 40, 360), (36, 48, 144), (36, 60, 90), (45, 48, 720), (48, 64, 192), (96, 120, 480)]) (.leaf [(16, 20, 80), (32, 36, 288), (36, 40, 360), (36, 60, 90), (64, 96, 192), (96, 120, 480), (120, 144, 720)])) (.leaf [(16, 20, 80), (32, 40, 160), (45, 48, 720), (64, 96, 192), (90, 120, 360), (96, 120, 480), (96, 144, 288)])) (.branch 36 (.branch 288 (.leaf [(16, 20, 80), (32, 36, 288), (36, 40, 360), (36, 48, 144), (36, 60, 90), (64, 96, 192), (288, 480, 720)]) (.branch 48 (.leaf [(16, 20, 80), (32, 40, 160), (36, 48, 144), (36, 60, 90), (45, 48, 720), (48, 64, 192)]) (.branch 40 (.leaf [(16, 20, 80), (32, 40, 160), (36, 40, 360), (36, 60, 90), (64, 96, 192)]) (.branch 80 (.leaf [(16, 20, 80), (36, 60, 90), (64, 96, 192), (80, 96, 480)]) (.leaf [(20, 36, 45), (36, 60, 90), (64, 96, 192)]))))) (.branch 192 (.branch 288 (.leaf [(16, 20, 80), (32, 40, 160), (45, 48, 720), (64, 96, 192), (96, 144, 288), (192, 288, 576)]) (.leaf [(16, 20, 80), (32, 40, 160), (45, 48, 720), (64, 96, 192), (144, 192, 576)])) (.branch 80 (.leaf [(16, 20, 80), (32, 40, 160), (45, 48, 720), (80, 96, 480), (96, 144, 288)]) (.branch 160 (.leaf [(32, 40, 160), (45, 48, 720), (60, 96, 160), (96, 144, 288)]) (.leaf [(32, 48, 96), (40, 45, 360), (96, 144, 288)])))))) (.branch 36 (.branch 120 (.branch 40 (.branch 48 (.leaf [(16, 20, 80), (32, 36, 288), (36, 40, 360), (36, 48, 144), (36, 60, 90), (45, 48, 720), (48, 64, 192)]) (.leaf [(16, 20, 80), (32, 36, 288), (36, 40, 360), (36, 60, 90), (120, 144, 720), (120, 160, 480)])) (.branch 48 (.leaf [(16, 20, 80), (32, 36, 288), (36, 48, 144), (36, 60, 90), (45, 48, 720), (48, 64, 192)]) (.leaf [(16, 20, 80), (32, 36, 288), (36, 60, 90), (120, 144, 720), (120, 160, 480)]))) (.branch 288 (.leaf [(16, 20, 80), (32, 36, 288), (36, 40, 360), (36, 48, 144), (36, 60, 90), (192, 288, 576)]) (.branch 40 (.leaf [(16, 20, 80), (32, 40, 160), (36, 40, 360), (36, 48, 144), (36, 60, 90)]) (.branch 48 (.leaf [(16, 20, 80), (36, 48, 144), (36, 60, 90), (45, 48, 720)]) (.leaf [(16, 20, 80), (36, 60, 90), (144, 192, 576)]))))) (.branch 120 (.branch 720 (.leaf [(16, 20, 80), (32, 40, 160), (45, 48, 720), (90, 120, 360), (120, 144, 720), (192, 288, 576)]) (.branch 40 (.leaf [(16, 20, 80), (32, 40, 160), (40, 45, 360), (40, 60, 120), (48, 64, 192)]) (.leaf [(16, 20, 80), (48, 64, 192), (90, 120, 360), (120, 160, 480)]))) (.branch 192 (.branch 288 (.branch 720 (.leaf [(16, 20, 80), (32, 40, 160), (45, 48, 720), (144, 192, 576), (288, 480, 720)]) (.leaf [(16, 20, 80), (32, 40, 160), (48, 64, 192), (144, 192, 576)])) (.leaf [(16, 20, 80), (32, 40, 160), (45, 48, 720), (144, 192, 576)])) (.branch 720 (.leaf [(16, 20, 80), (32, 40, 160), (45, 48, 720), (288, 480, 720)]) (.branch 40 (.leaf [(16, 20, 80), (32, 40, 160), (40, 45, 360)]) (.leaf [(16, 20, 80), (160, 288, 360)])))))))))
theorem g18_drop_ge_10 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    10 ≤ dropList S (g18_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g18_nodes 10 (is302Free_fiber hS hm) g18_cert (by decide)
#print axioms g18_drop_ge_10

def g19_nodes : List Nat := [12, 15, 20, 24, 30, 40, 60]
def g19_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 60 (.leaf [(12, 15, 60), (20, 30, 60), (24, 40, 60)]) (.leaf [(12, 20, 30), (15, 24, 40)]))
theorem g19_drop_ge_3 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    3 ≤ dropList S (g19_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g19_nodes 3 (is302Free_fiber hS hm) g19_cert (by decide)
#print axioms g19_drop_ge_3

def g20_nodes : List Nat := [6, 10, 12, 15, 20, 30, 60]
def g20_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 15 (.branch 60 (.leaf [(6, 10, 15), (12, 15, 60), (15, 20, 60)]) (.leaf [(6, 10, 15), (12, 20, 30)])) (.branch 12 (.leaf [(10, 12, 60), (12, 20, 30)]) (.leaf [(20, 30, 60)])))
theorem g20_drop_ge_3 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    3 ≤ dropList S (g20_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g20_nodes 3 (is302Free_fiber hS hm) g20_cert (by decide)
#print axioms g20_drop_ge_3

def g21_nodes : List Nat := [15, 20, 24, 30, 40, 60, 120]
def g21_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 24 (.branch 40 (.branch 60 (.contra 24 40 60) (.leaf [(15, 24, 40), (20, 24, 120)])) (.leaf [(15, 20, 60), (24, 30, 120)])) (.leaf [(15, 20, 60), (30, 40, 120)]))
theorem g21_drop_ge_3 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    3 ≤ dropList S (g21_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g21_nodes 3 (is302Free_fiber hS hm) g21_cert (by decide)
#print axioms g21_drop_ge_3

def g22_nodes : List Nat := [21, 30, 42, 60, 70, 105, 140]
def g22_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 42 (.branch 105 (.branch 30 (.contra 30 42 105) (.leaf [(42, 60, 140), (42, 70, 105)])) (.leaf [(21, 30, 70), (42, 60, 140)])) (.leaf [(21, 30, 70), (60, 105, 140)]))
theorem g22_drop_ge_3 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    3 ≤ dropList S (g22_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g22_nodes 3 (is302Free_fiber hS hm) g22_cert (by decide)
#print axioms g22_drop_ge_3

def g23_nodes : List Nat := [12, 14, 21, 24, 28, 84, 168]
def g23_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 21 (.branch 28 (.branch 12 (.contra 12 21 28) (.leaf [(21, 24, 168), (21, 28, 84)])) (.leaf [(12, 14, 84), (21, 24, 168)])) (.leaf [(12, 14, 84), (24, 28, 168)]))
theorem g23_drop_ge_3 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    3 ≤ dropList S (g23_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g23_nodes 3 (is302Free_fiber hS hm) g23_cert (by decide)
#print axioms g23_drop_ge_3

def g24_nodes : List Nat := [20, 30, 36, 45, 60, 90, 180]
def g24_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 36 (.branch 45 (.branch 60 (.leaf [(20, 30, 60), (36, 45, 180), (36, 60, 90)]) (.leaf [(20, 36, 45), (30, 36, 180)])) (.branch 60 (.leaf [(20, 30, 60), (36, 60, 90)]) (.leaf [(30, 36, 180)]))) (.branch 60 (.leaf [(20, 30, 60), (45, 60, 180)]) (.leaf [(30, 45, 90)])))
theorem g24_drop_ge_3 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    3 ≤ dropList S (g24_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g24_nodes 3 (is302Free_fiber hS hm) g24_cert (by decide)
#print axioms g24_drop_ge_3

def g25_nodes : List Nat := [21, 30, 35, 42, 70, 105, 210]
def g25_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 30 (.leaf [(21, 30, 70), (30, 35, 210), (30, 42, 105)]) (.branch 42 (.leaf [(35, 42, 210), (42, 70, 105)]) (.leaf [(70, 105, 210)])))
theorem g25_drop_ge_3 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    3 ≤ dropList S (g25_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g25_nodes 3 (is302Free_fiber hS hm) g25_cert (by decide)
#print axioms g25_drop_ge_3

def g26_nodes : List Nat := [28, 36, 42, 63, 84, 126, 252]
def g26_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 84 (.branch 36 (.leaf [(28, 36, 126), (36, 42, 252), (36, 63, 84)]) (.leaf [(28, 42, 84), (63, 84, 252)])) (.branch 36 (.leaf [(28, 36, 126), (36, 42, 252)]) (.leaf [(42, 63, 126)])))
theorem g26_drop_ge_3 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    3 ≤ dropList S (g26_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g26_nodes 3 (is302Free_fiber hS hm) g26_cert (by decide)
#print axioms g26_drop_ge_3

def g27_nodes : List Nat := [56, 63, 72, 84, 168, 252, 504]
def g27_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 504 (.leaf [(56, 63, 504), (72, 84, 504), (168, 252, 504)]) (.branch 56 (.leaf [(56, 72, 252), (56, 84, 168)]) (.leaf [(63, 84, 252)])))
theorem g27_drop_ge_3 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    3 ≤ dropList S (g27_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g27_nodes 3 (is302Free_fiber hS hm) g27_cert (by decide)
#print axioms g27_drop_ge_3

def g28_nodes : List Nat := [65, 78, 90, 117, 234, 390, 585]
def g28_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 78 (.leaf [(65, 78, 390), (78, 90, 585), (78, 117, 234)]) (.branch 90 (.leaf [(65, 90, 234), (90, 117, 390)]) (.leaf [(234, 390, 585)])))
theorem g28_drop_ge_3 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    3 ≤ dropList S (g28_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g28_nodes 3 (is302Free_fiber hS hm) g28_cert (by decide)
#print axioms g28_drop_ge_3

def g29_nodes : List Nat := [42, 45, 63, 70, 105, 126, 630]
def g29_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 42 (.leaf [(42, 45, 630), (42, 63, 126), (42, 70, 105)]) (.branch 70 (.leaf [(45, 70, 126), (63, 70, 630)]) (.leaf [(105, 126, 630)])))
theorem g29_drop_ge_3 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    3 ≤ dropList S (g29_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g29_nodes 3 (is302Free_fiber hS hm) g29_cert (by decide)
#print axioms g29_drop_ge_3

def g31_nodes : List Nat := [104, 120, 156, 195, 312, 520, 780]
def g31_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 312 (.branch 120 (.leaf [(104, 120, 780), (120, 156, 520), (120, 195, 312)]) (.leaf [(104, 156, 312), (195, 312, 520)])) (.branch 120 (.leaf [(104, 120, 780), (120, 156, 520)]) (.leaf [(156, 195, 780)])))
theorem g31_drop_ge_3 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    3 ≤ dropList S (g31_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g31_nodes 3 (is302Free_fiber hS hm) g31_cert (by decide)
#print axioms g31_drop_ge_3

def g32_nodes : List Nat := [510, 660, 935, 1020, 1122, 1870, 2244]
def g32_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 660 (.branch 2244 (.leaf [(510, 660, 2244), (660, 935, 2244), (660, 1020, 1870)]) (.leaf [(510, 935, 1122), (660, 1020, 1870)])) (.leaf [(510, 935, 1122), (1020, 1870, 2244)]))
theorem g32_drop_ge_3 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    3 ≤ dropList S (g32_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g32_nodes 3 (is302Free_fiber hS hm) g32_cert (by decide)
#print axioms g32_drop_ge_3

def g33_nodes : List Nat := [14, 15, 21, 28, 30, 35, 42, 60, 70, 84, 105, 140, 210, 420]
def g33_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 84 (.branch 210 (.branch 42 (.branch 105 (.leaf [(14, 15, 210), (21, 28, 84), (30, 35, 210), (42, 60, 140), (42, 70, 105), (84, 105, 420)]) (.leaf [(14, 15, 210), (21, 28, 84), (30, 35, 210), (42, 60, 140), (70, 84, 420)])) (.leaf [(14, 15, 210), (21, 28, 84), (30, 35, 210), (60, 70, 420), (84, 140, 210)])) (.branch 42 (.branch 105 (.branch 420 (.contra 84 105 420) (.leaf [(14, 21, 42), (28, 35, 140), (30, 42, 105), (42, 70, 105)])) (.branch 28 (.contra 28 42 84) (.leaf [(14, 21, 42), (35, 60, 84), (70, 84, 420)]))) (.branch 420 (.leaf [(21, 28, 84), (35, 60, 84), (70, 84, 420), (84, 105, 420)]) (.branch 21 (.leaf [(21, 28, 84), (21, 30, 70), (35, 60, 84)]) (.branch 35 (.leaf [(28, 35, 140), (35, 60, 84)]) (.leaf [(60, 105, 140)])))))) (.branch 42 (.branch 105 (.branch 140 (.leaf [(14, 15, 210), (21, 30, 70), (28, 35, 140), (42, 60, 140), (105, 140, 420)]) (.branch 30 (.contra 30 42 105) (.branch 70 (.contra 42 70 105) (.branch 14 (.leaf [(14, 15, 210), (14, 21, 42)]) (.leaf [(35, 42, 210)]))))) (.branch 210 (.branch 30 (.leaf [(14, 15, 210), (21, 30, 70), (28, 30, 420), (30, 35, 210)]) (.leaf [(14, 15, 210), (28, 35, 140), (60, 70, 420)])) (.leaf [(14, 21, 42), (28, 30, 420), (42, 60, 140)]))) (.branch 140 (.leaf [(14, 15, 210), (21, 30, 70), (28, 35, 140), (60, 105, 140)]) (.branch 30 (.leaf [(14, 15, 210), (21, 30, 70), (28, 30, 420)]) (.leaf [(14, 15, 210), (60, 70, 420)])))))
theorem g33_drop_ge_6 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    6 ≤ dropList S (g33_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g33_nodes 6 (is302Free_fiber hS hm) g33_cert (by decide)
#print axioms g33_drop_ge_6

def g36_nodes : List Nat := [117, 198, 234, 286, 351, 396, 572, 594, 702, 858, 1188, 1287, 1716, 3861]
def g36_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 234 (.branch 702 (.branch 396 (.branch 572 (.contra 234 396 572) (.branch 594 (.branch 1188 (.contra 396 594 1188) (.branch 198 (.leaf [(117, 198, 286), (198, 234, 1287), (234, 351, 702), (594, 702, 3861)]) (.leaf [(234, 286, 1287), (234, 351, 702), (594, 702, 3861)]))) (.leaf [(117, 198, 286), (234, 351, 702), (702, 858, 3861), (702, 1188, 1716)]))) (.branch 858 (.branch 1716 (.leaf [(117, 198, 286), (234, 351, 702), (572, 858, 1716), (594, 702, 3861), (702, 1188, 1716)]) (.branch 198 (.leaf [(117, 198, 286), (198, 234, 1287), (234, 351, 702), (594, 702, 3861)]) (.leaf [(234, 286, 1287), (234, 351, 702), (594, 702, 3861)]))) (.leaf [(117, 198, 286), (234, 351, 702), (594, 702, 3861), (702, 1188, 1716)]))) (.branch 396 (.branch 572 (.contra 234 396 572) (.branch 198 (.leaf [(117, 198, 286), (198, 234, 1287), (351, 594, 858), (1188, 1716, 3861)]) (.leaf [(234, 286, 1287), (351, 594, 858), (1188, 1716, 3861)]))) (.branch 198 (.leaf [(117, 198, 286), (198, 234, 1287), (351, 594, 858), (1188, 1716, 3861)]) (.leaf [(234, 286, 1287), (351, 594, 858), (1188, 1716, 3861)])))) (.branch 594 (.branch 702 (.leaf [(117, 198, 286), (351, 594, 858), (396, 572, 1287), (594, 702, 3861), (702, 1188, 1716)]) (.leaf [(117, 198, 286), (351, 594, 858), (396, 572, 1287), (1188, 1716, 3861)])) (.branch 1716 (.branch 572 (.leaf [(117, 198, 286), (396, 572, 1287), (572, 858, 1716), (702, 1188, 1716)]) (.branch 702 (.leaf [(117, 198, 286), (702, 858, 3861), (702, 1188, 1716)]) (.leaf [(117, 198, 286), (1188, 1716, 3861)]))) (.leaf [(117, 198, 286), (396, 572, 1287), (702, 858, 3861)]))))
theorem g36_drop_ge_6 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    6 ≤ dropList S (g36_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g36_nodes 6 (is302Free_fiber hS hm) g36_cert (by decide)
#print axioms g36_drop_ge_6

def g37_nodes : List Nat := [12, 14, 18, 21, 24, 27, 28, 36, 54, 56, 63, 72, 84, 108, 168, 189, 216, 252, 378, 504, 1512]
def g37_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 72 (.branch 84 (.branch 63 (.branch 216 (.branch 504 (.contra 63 72 504) (.branch 24 (.leaf [(12, 14, 84), (18, 24, 72), (21, 24, 168), (24, 27, 216), (24, 36, 72), (54, 56, 1512), (63, 84, 252), (72, 108, 216)]) (.leaf [(12, 14, 84), (18, 27, 54), (21, 28, 84), (36, 63, 84), (56, 72, 252), (72, 108, 216), (168, 189, 1512)]))) (.branch 36 (.contra 36 63 84) (.leaf [(12, 14, 84), (18, 24, 72), (21, 28, 84), (54, 56, 1512), (63, 72, 504), (63, 84, 252), (84, 108, 378)]))) (.branch 216 (.branch 24 (.leaf [(12, 14, 84), (18, 24, 72), (21, 24, 168), (24, 27, 216), (24, 36, 72), (54, 56, 1512), (72, 84, 504), (72, 108, 216)]) (.leaf [(12, 14, 84), (18, 27, 54), (21, 28, 84), (56, 72, 252), (72, 84, 504), (72, 108, 216), (168, 189, 1512)])) (.branch 168 (.branch 24 (.leaf [(12, 14, 84), (18, 24, 72), (21, 24, 168), (24, 28, 168), (24, 36, 72), (54, 56, 1512), (72, 84, 504)]) (.leaf [(12, 14, 84), (18, 27, 54), (21, 28, 84), (56, 72, 252), (72, 84, 504), (84, 108, 378)])) (.leaf [(12, 14, 84), (18, 24, 72), (21, 28, 84), (27, 36, 108), (54, 56, 1512), (72, 84, 504)])))) (.branch 216 (.branch 24 (.branch 54 (.contra 54 72 216) (.branch 504 (.leaf [(12, 18, 36), (21, 24, 168), (24, 27, 216), (56, 63, 504), (72, 108, 216), (189, 216, 1512), (216, 378, 504)]) (.leaf [(12, 18, 36), (21, 24, 168), (24, 27, 216), (56, 72, 252), (72, 108, 216), (189, 216, 1512)]))) (.branch 54 (.contra 54 72 216) (.branch 504 (.branch 252 (.branch 1512 (.contra 216 252 1512) (.leaf [(12, 18, 36), (56, 63, 504), (72, 108, 216), (168, 252, 504), (216, 378, 504)])) (.leaf [(12, 18, 36), (56, 63, 504), (72, 108, 216), (168, 189, 1512), (216, 378, 504)])) (.branch 108 (.contra 72 108 216) (.branch 1512 (.branch 12 (.leaf [(12, 18, 36), (12, 21, 28), (56, 72, 252), (168, 189, 1512)]) (.leaf [(14, 18, 63), (56, 72, 252), (168, 189, 1512)])) (.branch 12 (.leaf [(12, 18, 36), (12, 21, 28), (56, 72, 252)]) (.leaf [(14, 18, 63), (56, 72, 252)]))))))) (.branch 18 (.branch 24 (.contra 18 24 72) (.branch 54 (.branch 63 (.leaf [(12, 18, 36), (14, 18, 63), (18, 27, 54), (54, 56, 1512), (54, 63, 378), (63, 72, 504)]) (.branch 36 (.leaf [(12, 18, 36), (18, 27, 54), (36, 54, 108), (54, 56, 1512), (168, 252, 504)]) (.leaf [(12, 21, 28), (18, 27, 54), (54, 56, 1512), (108, 189, 252)]))) (.branch 504 (.branch 63 (.contra 63 72 504) (.branch 252 (.leaf [(12, 18, 36), (56, 72, 252), (108, 189, 252), (168, 252, 504)]) (.branch 12 (.leaf [(12, 18, 36), (12, 21, 28), (168, 189, 1512)]) (.leaf [(27, 36, 108), (168, 189, 1512)])))) (.leaf [(12, 18, 36), (14, 18, 63), (56, 72, 252), (168, 189, 1512)])))) (.branch 168 (.branch 504 (.branch 24 (.branch 36 (.contra 24 36 72) (.branch 56 (.branch 63 (.contra 56 63 504) (.branch 252 (.contra 56 72 252) (.branch 1512 (.leaf [(12, 21, 28), (54, 56, 1512), (168, 189, 1512)]) (.branch 21 (.contra 21 24 168) (.leaf [(24, 28, 168)]))))) (.branch 21 (.contra 21 24 168) (.leaf [(24, 28, 168), (54, 63, 378), (108, 189, 252)])))) (.leaf [(12, 21, 28), (27, 36, 108), (54, 56, 1512), (63, 72, 504), (168, 252, 504)])) (.branch 24 (.branch 36 (.contra 24 36 72) (.branch 21 (.contra 21 24 168) (.leaf [(24, 28, 168), (54, 56, 1512), (108, 189, 252)]))) (.branch 54 (.leaf [(12, 21, 28), (27, 36, 108), (54, 56, 1512), (54, 63, 378)]) (.leaf [(12, 21, 28), (27, 36, 108), (56, 72, 252)])))) (.leaf [(12, 21, 28), (24, 36, 72), (54, 56, 1512), (63, 72, 504), (108, 189, 252)]))))) (.branch 84 (.branch 63 (.leaf [(12, 14, 84), (18, 27, 54), (21, 24, 168), (36, 63, 84), (56, 63, 504), (63, 84, 252), (84, 108, 378), (189, 216, 1512)]) (.branch 168 (.leaf [(12, 14, 84), (18, 27, 54), (21, 24, 168), (56, 84, 168), (84, 108, 378), (168, 189, 1512), (168, 252, 504)]) (.branch 108 (.branch 216 (.branch 1512 (.branch 12 (.leaf [(12, 14, 84), (12, 18, 36), (12, 21, 28), (24, 27, 216), (54, 56, 1512), (84, 108, 378)]) (.branch 27 (.leaf [(18, 27, 54), (21, 28, 84), (24, 27, 216), (27, 36, 108), (84, 108, 378)]) (.leaf [(21, 28, 84), (36, 54, 108), (84, 108, 378), (108, 189, 252)]))) (.leaf [(12, 14, 84), (18, 27, 54), (21, 28, 84), (84, 108, 378), (108, 189, 252)])) (.leaf [(12, 14, 84), (18, 27, 54), (21, 28, 84), (84, 108, 378), (108, 189, 252)])) (.branch 216 (.leaf [(12, 14, 84), (18, 27, 54), (21, 28, 84), (189, 216, 1512), (216, 378, 504)]) (.leaf [(12, 14, 84), (18, 27, 54), (21, 28, 84), (378, 504, 1512)]))))) (.branch 1512 (.branch 54 (.branch 168 (.branch 216 (.branch 504 (.branch 18 (.leaf [(12, 18, 36), (14, 18, 63), (18, 27, 54), (21, 24, 168), (54, 56, 1512), (108, 189, 252), (216, 378, 504)]) (.leaf [(12, 21, 28), (24, 27, 216), (36, 54, 108), (54, 56, 1512), (54, 63, 378), (168, 189, 1512)])) (.branch 18 (.leaf [(12, 18, 36), (14, 18, 63), (18, 27, 54), (21, 24, 168), (54, 56, 1512), (108, 189, 252)]) (.leaf [(12, 21, 28), (24, 27, 216), (36, 54, 108), (54, 56, 1512), (54, 63, 378)]))) (.branch 18 (.leaf [(12, 18, 36), (14, 18, 63), (18, 27, 54), (21, 24, 168), (54, 56, 1512), (108, 189, 252)]) (.leaf [(12, 21, 28), (27, 36, 108), (54, 56, 1512), (54, 63, 378), (168, 189, 1512)]))) (.branch 216 (.branch 18 (.leaf [(12, 18, 36), (14, 18, 63), (18, 27, 54), (54, 56, 1512), (108, 189, 252), (216, 378, 504)]) (.leaf [(12, 21, 28), (24, 27, 216), (36, 54, 108), (54, 56, 1512), (54, 63, 378)])) (.branch 18 (.leaf [(12, 18, 36), (14, 18, 63), (18, 27, 54), (54, 56, 1512), (108, 189, 252)]) (.leaf [(12, 21, 28), (27, 36, 108), (54, 56, 1512), (54, 63, 378)])))) (.branch 168 (.branch 216 (.branch 504 (.branch 24 (.leaf [(12, 18, 36), (21, 24, 168), (24, 27, 216), (24, 28, 168), (56, 63, 504), (108, 189, 252)]) (.branch 189 (.contra 168 189 1512) (.leaf [(12, 18, 36), (56, 63, 504), (168, 252, 504), (216, 378, 504)]))) (.branch 24 (.leaf [(12, 18, 36), (21, 24, 168), (24, 27, 216), (24, 28, 168), (108, 189, 252)]) (.branch 189 (.contra 168 189 1512) (.branch 12 (.leaf [(12, 18, 36), (12, 21, 28), (216, 252, 1512)]) (.leaf [(14, 18, 63), (27, 36, 108)]))))) (.branch 504 (.leaf [(12, 18, 36), (21, 24, 168), (56, 63, 504), (108, 189, 252), (378, 504, 1512)]) (.branch 12 (.branch 18 (.leaf [(12, 18, 36), (12, 21, 28), (14, 18, 63), (108, 189, 252)]) (.leaf [(12, 21, 28), (27, 36, 108), (168, 189, 1512)])) (.leaf [(14, 18, 63), (21, 24, 168), (27, 36, 108)])))) (.branch 216 (.branch 504 (.leaf [(12, 18, 36), (24, 27, 216), (56, 63, 504), (108, 189, 252), (216, 378, 504)]) (.branch 12 (.leaf [(12, 18, 36), (12, 21, 28), (24, 27, 216), (108, 189, 252)]) (.leaf [(14, 18, 63), (24, 27, 216), (108, 189, 252)]))) (.branch 12 (.leaf [(12, 18, 36), (12, 21, 28), (56, 63, 504), (108, 189, 252)]) (.leaf [(14, 18, 63), (27, 36, 108), (378, 504, 1512)]))))) (.branch 18 (.leaf [(12, 18, 36), (14, 18, 63), (18, 27, 54), (21, 24, 168), (108, 189, 252), (216, 378, 504)]) (.branch 24 (.branch 108 (.leaf [(12, 21, 28), (24, 27, 216), (36, 54, 108), (56, 63, 504), (108, 189, 252)]) (.leaf [(12, 21, 28), (24, 27, 216), (54, 63, 378), (168, 252, 504)])) (.leaf [(12, 21, 28), (27, 36, 108), (54, 63, 378), (168, 252, 504)]))))))
theorem g37_drop_ge_9 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    9 ≤ dropList S (g37_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g37_nodes 9 (is302Free_fiber hS hm) g37_cert (by decide)
#print axioms g37_drop_ge_9

def g39_nodes : List Nat := [7, 8, 9, 12, 14, 18, 21, 24, 28, 36, 42, 56, 63, 72, 84, 126, 168, 252, 504]
def g39_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 84 (.branch 72 (.branch 168 (.branch 24 (.branch 36 (.contra 24 36 72) (.branch 56 (.contra 56 84 168) (.branch 21 (.contra 21 24 168) (.leaf [(8, 9, 72), (12, 14, 84), (18, 24, 72), (24, 28, 168), (42, 63, 126)])))) (.branch 63 (.leaf [(7, 8, 56), (9, 12, 36), (14, 18, 63), (21, 28, 84), (42, 63, 126), (63, 72, 504), (63, 84, 252)]) (.branch 126 (.contra 72 126 168) (.branch 12 (.leaf [(7, 8, 56), (9, 12, 36), (12, 14, 84), (12, 21, 28), (72, 84, 504)]) (.branch 42 (.leaf [(7, 8, 56), (14, 21, 42), (28, 42, 84), (36, 42, 252)]) (.leaf [(7, 8, 56), (21, 28, 84), (72, 84, 504)])))))) (.branch 36 (.leaf [(7, 8, 56), (9, 12, 36), (14, 18, 63), (21, 28, 84), (24, 36, 72), (36, 42, 252), (72, 84, 504)]) (.branch 63 (.leaf [(7, 8, 56), (12, 14, 84), (18, 21, 126), (28, 42, 84), (63, 72, 504), (63, 84, 252)]) (.leaf [(7, 8, 56), (12, 14, 84), (18, 21, 126), (28, 42, 84), (72, 84, 504)])))) (.branch 42 (.branch 168 (.branch 12 (.branch 21 (.leaf [(7, 8, 56), (9, 12, 36), (12, 14, 84), (12, 21, 28), (18, 21, 126), (21, 24, 168), (63, 84, 252)]) (.leaf [(7, 8, 56), (9, 12, 36), (12, 14, 84), (24, 28, 168), (42, 63, 126), (168, 252, 504)])) (.branch 56 (.contra 42 56 168) (.branch 126 (.leaf [(14, 18, 63), (21, 24, 168), (28, 36, 126), (84, 126, 252), (126, 168, 504)]) (.leaf [(14, 18, 63), (21, 24, 168), (28, 42, 84), (36, 42, 252)])))) (.branch 12 (.branch 36 (.leaf [(7, 8, 56), (9, 12, 36), (12, 14, 84), (12, 18, 36), (12, 21, 28), (36, 42, 252)]) (.branch 21 (.leaf [(7, 8, 56), (12, 14, 84), (12, 21, 28), (18, 21, 126), (63, 84, 252)]) (.leaf [(7, 8, 56), (12, 14, 84), (28, 42, 84), (42, 63, 126)]))) (.branch 63 (.leaf [(7, 8, 56), (14, 18, 63), (21, 28, 84), (36, 42, 252), (42, 63, 126)]) (.branch 21 (.leaf [(7, 8, 56), (14, 21, 42), (18, 21, 126), (21, 28, 84)]) (.branch 28 (.contra 28 42 84) (.leaf [(7, 8, 56), (36, 42, 252)])))))) (.branch 12 (.leaf [(7, 8, 56), (9, 12, 36), (12, 14, 84), (12, 21, 28), (63, 84, 252), (126, 168, 504)]) (.branch 168 (.leaf [(7, 8, 56), (14, 18, 63), (21, 24, 168), (28, 36, 126), (168, 252, 504)]) (.leaf [(7, 8, 56), (14, 18, 63), (21, 28, 84), (84, 126, 252)]))))) (.branch 24 (.branch 72 (.branch 168 (.leaf [(7, 8, 56), (9, 12, 36), (14, 18, 63), (21, 24, 168), (24, 28, 168), (72, 126, 168), (168, 252, 504)]) (.branch 36 (.contra 24 36 72) (.branch 56 (.leaf [(7, 8, 56), (12, 21, 28), (14, 18, 63), (24, 42, 56), (56, 72, 252)]) (.branch 18 (.contra 18 24 72) (.leaf [(8, 9, 72), (12, 21, 28), (42, 63, 126)]))))) (.branch 42 (.branch 168 (.leaf [(7, 8, 56), (9, 12, 36), (14, 18, 63), (21, 24, 168), (24, 28, 168), (126, 168, 504)]) (.branch 12 (.branch 36 (.leaf [(7, 8, 56), (9, 12, 36), (12, 18, 36), (12, 21, 28), (36, 42, 252)]) (.branch 21 (.branch 56 (.contra 24 42 56) (.leaf [(8, 12, 24), (12, 21, 28), (14, 18, 63)])) (.branch 56 (.contra 24 42 56) (.leaf [(8, 12, 24), (14, 18, 63)])))) (.branch 56 (.contra 24 42 56) (.branch 126 (.branch 14 (.leaf [(14, 18, 63), (14, 21, 42), (28, 36, 126)]) (.leaf [(18, 21, 126), (28, 36, 126)])) (.leaf [(14, 18, 63), (36, 42, 252)]))))) (.branch 12 (.leaf [(7, 8, 56), (9, 12, 36), (12, 21, 28), (14, 18, 63), (126, 168, 504)]) (.leaf [(7, 8, 56), (14, 18, 63), (21, 24, 168), (28, 36, 126)])))) (.branch 126 (.branch 36 (.leaf [(7, 8, 56), (9, 12, 36), (14, 18, 63), (28, 36, 126), (36, 42, 252), (72, 126, 168)]) (.branch 56 (.leaf [(7, 8, 56), (12, 21, 28), (14, 18, 63), (42, 56, 168), (56, 72, 252)]) (.leaf [(8, 9, 72), (12, 21, 28), (14, 18, 63), (126, 168, 504)]))) (.branch 56 (.leaf [(7, 8, 56), (9, 12, 36), (14, 18, 63), (42, 56, 168), (56, 72, 252)]) (.leaf [(8, 9, 72), (12, 18, 36), (14, 21, 42), (168, 252, 504)])))))
theorem g39_drop_ge_8 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    8 ≤ dropList S (g39_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g39_nodes 8 (is302Free_fiber hS hm) g39_cert (by decide)
#print axioms g39_drop_ge_8

def g42_nodes : List Nat := [21, 30, 35, 40, 56, 70, 80, 84, 105, 112, 120, 140, 168, 210, 280, 336, 560, 840, 1680]
def g42_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 120 (.branch 280 (.branch 210 (.contra 120 210 280) (.branch 112 (.branch 105 (.leaf [(21, 30, 70), (35, 40, 280), (56, 84, 168), (80, 105, 336), (105, 112, 1680), (105, 120, 840), (112, 140, 560)]) (.leaf [(21, 30, 70), (35, 40, 280), (56, 84, 168), (80, 112, 280), (112, 120, 1680), (112, 140, 560)])) (.branch 840 (.leaf [(21, 30, 70), (35, 40, 280), (56, 84, 168), (80, 105, 336), (120, 140, 840), (560, 840, 1680)]) (.branch 56 (.leaf [(21, 30, 70), (35, 40, 280), (56, 84, 168), (56, 105, 120), (280, 336, 1680)]) (.leaf [(21, 30, 70), (35, 40, 280), (80, 84, 1680), (105, 168, 280)]))))) (.branch 840 (.branch 105 (.contra 105 120 840) (.branch 140 (.contra 120 140 840) (.branch 168 (.leaf [(21, 30, 70), (56, 84, 168), (112, 120, 1680), (168, 210, 840), (336, 560, 840)]) (.branch 560 (.branch 30 (.leaf [(21, 30, 70), (30, 35, 210), (30, 40, 120), (80, 84, 1680)]) (.leaf [(70, 80, 560), (84, 112, 336), (560, 840, 1680)])) (.branch 30 (.leaf [(21, 30, 70), (30, 35, 210), (30, 40, 120)]) (.branch 84 (.leaf [(80, 84, 1680), (84, 112, 336)]) (.leaf [(112, 120, 1680)]))))))) (.branch 112 (.branch 70 (.leaf [(21, 30, 70), (40, 56, 140), (70, 80, 560), (70, 105, 210), (70, 120, 168), (84, 112, 336)]) (.branch 84 (.branch 336 (.contra 84 112 336) (.branch 56 (.leaf [(30, 35, 210), (40, 56, 140), (56, 84, 168), (56, 105, 120)]) (.leaf [(30, 35, 210), (80, 84, 1680), (112, 140, 560)]))) (.leaf [(30, 35, 210), (40, 56, 140), (80, 105, 336), (112, 120, 1680)]))) (.branch 70 (.leaf [(21, 30, 70), (40, 56, 140), (70, 80, 560), (70, 105, 210), (70, 120, 168)]) (.branch 56 (.leaf [(30, 35, 210), (40, 56, 140), (56, 84, 168), (56, 105, 120)]) (.branch 210 (.leaf [(30, 35, 210), (80, 84, 1680), (210, 336, 560)]) (.leaf [(30, 40, 120), (80, 84, 1680)]))))))) (.branch 210 (.branch 280 (.branch 336 (.leaf [(21, 30, 70), (35, 40, 280), (56, 84, 168), (80, 105, 336), (112, 140, 560), (210, 280, 840), (280, 336, 1680)]) (.branch 70 (.leaf [(21, 30, 70), (35, 40, 280), (56, 70, 280), (70, 80, 560), (70, 105, 210), (84, 140, 210)]) (.leaf [(30, 35, 210), (40, 56, 140), (80, 84, 1680), (105, 168, 280), (210, 280, 840)]))) (.branch 336 (.branch 560 (.contra 210 336 560) (.branch 84 (.leaf [(21, 30, 70), (40, 56, 140), (80, 84, 1680), (84, 112, 336), (168, 210, 840)]) (.leaf [(21, 30, 70), (40, 56, 140), (80, 105, 336), (112, 168, 336)]))) (.branch 140 (.leaf [(21, 30, 70), (40, 56, 140), (80, 84, 1680), (112, 140, 560), (140, 168, 840)]) (.branch 70 (.leaf [(21, 30, 70), (56, 84, 168), (70, 80, 560), (70, 105, 210)]) (.leaf [(30, 35, 210), (56, 84, 168), (105, 112, 1680)]))))) (.branch 112 (.branch 280 (.branch 336 (.leaf [(21, 30, 70), (35, 40, 280), (56, 84, 168), (80, 105, 336), (112, 140, 560), (280, 336, 1680)]) (.leaf [(21, 30, 70), (35, 40, 280), (56, 84, 168), (80, 112, 280), (105, 112, 1680)])) (.branch 336 (.leaf [(21, 30, 70), (40, 56, 140), (80, 84, 1680), (112, 168, 336), (336, 560, 840)]) (.branch 140 (.leaf [(21, 30, 70), (40, 56, 140), (80, 84, 1680), (112, 140, 560)]) (.leaf [(21, 30, 70), (56, 84, 168), (105, 112, 1680)])))) (.leaf [(21, 30, 70), (35, 40, 280), (56, 84, 168), (80, 105, 336), (560, 840, 1680)]))))
theorem g42_drop_ge_8 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    8 ≤ dropList S (g42_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g42_nodes 8 (is302Free_fiber hS hm) g42_cert (by decide)
#print axioms g42_drop_ge_8

def g45_nodes : List Nat := [104, 112, 156, 168, 208, 224, 273, 312, 336, 364, 416, 546, 624, 672, 728, 1248, 1456, 2184, 2912]
def g45_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 312 (.branch 168 (.branch 273 (.branch 336 (.branch 1248 (.branch 2184 (.contra 273 312 2184) (.branch 208 (.branch 224 (.contra 224 273 1248) (.branch 624 (.contra 208 312 624) (.branch 104 (.contra 104 168 273) (.leaf [(112, 168, 336), (156, 273, 364), (208, 336, 546), (273, 336, 1456)])))) (.branch 672 (.branch 104 (.contra 104 168 273) (.leaf [(112, 168, 336), (156, 273, 364), (168, 224, 672), (273, 336, 1456), (312, 416, 1248)])) (.leaf [(104, 112, 1456), (156, 273, 364), (224, 273, 1248), (312, 416, 1248), (312, 546, 728)])))) (.branch 156 (.branch 208 (.branch 364 (.contra 156 273 364) (.branch 546 (.contra 208 336 546) (.branch 104 (.contra 104 156 312) (.leaf [(112, 168, 336), (156, 168, 2184), (156, 208, 624), (168, 224, 672)])))) (.branch 364 (.contra 156 273 364) (.branch 104 (.contra 104 156 312) (.leaf [(112, 168, 336), (156, 168, 2184), (168, 224, 672), (273, 336, 1456)])))) (.leaf [(104, 112, 1456), (168, 224, 672), (168, 312, 364), (208, 312, 624), (273, 312, 2184), (312, 546, 728)]))) (.leaf [(104, 112, 1456), (156, 168, 2184), (168, 224, 672), (168, 312, 364), (208, 312, 624), (312, 416, 1248), (312, 546, 728)])) (.leaf [(104, 112, 1456), (156, 168, 2184), (168, 224, 672), (168, 312, 364), (208, 312, 624), (312, 416, 1248), (312, 546, 728)])) (.branch 1248 (.branch 208 (.branch 273 (.branch 336 (.branch 546 (.contra 208 336 546) (.branch 624 (.contra 208 312 624) (.leaf [(104, 112, 1456), (156, 273, 364), (208, 224, 2912), (273, 312, 2184), (312, 416, 1248)]))) (.leaf [(104, 112, 1456), (156, 208, 624), (208, 224, 2912), (273, 312, 2184), (312, 416, 1248), (312, 546, 728)])) (.leaf [(104, 112, 1456), (156, 208, 624), (208, 224, 2912), (208, 336, 546), (312, 364, 2184), (312, 416, 1248)])) (.leaf [(104, 112, 1456), (156, 273, 364), (224, 336, 672), (312, 416, 1248), (312, 546, 728), (1248, 2184, 2912)])) (.leaf [(104, 112, 1456), (156, 208, 624), (224, 336, 672), (273, 312, 2184), (312, 546, 728), (364, 416, 2912)]))) (.branch 336 (.branch 168 (.branch 224 (.branch 273 (.branch 672 (.contra 168 224 672) (.branch 156 (.branch 208 (.leaf [(104, 112, 1456), (156, 168, 2184), (156, 208, 624), (156, 273, 364), (208, 224, 2912), (208, 336, 546)]) (.leaf [(104, 112, 1456), (156, 168, 2184), (156, 273, 364), (224, 273, 1248), (336, 624, 728)])) (.branch 1248 (.contra 224 273 1248) (.branch 104 (.contra 104 168 273) (.leaf [(112, 168, 336), (208, 224, 2912), (273, 336, 1456)]))))) (.branch 672 (.contra 168 224 672) (.branch 208 (.leaf [(104, 112, 1456), (156, 168, 2184), (208, 224, 2912), (208, 336, 546), (336, 624, 728)]) (.leaf [(104, 112, 1456), (156, 168, 2184), (336, 624, 728), (364, 416, 2912)])))) (.branch 156 (.branch 273 (.branch 546 (.branch 624 (.leaf [(104, 112, 1456), (156, 168, 2184), (156, 208, 624), (156, 273, 364), (336, 624, 728), (416, 624, 1248)]) (.leaf [(104, 112, 1456), (156, 168, 2184), (156, 273, 364), (208, 336, 546), (546, 672, 2912)])) (.branch 624 (.leaf [(104, 112, 1456), (156, 168, 2184), (156, 208, 624), (156, 273, 364), (336, 624, 728)]) (.branch 1456 (.contra 273 336 1456) (.leaf [(104, 168, 273), (112, 168, 336), (156, 168, 2184)])))) (.branch 546 (.branch 624 (.leaf [(104, 112, 1456), (156, 168, 2184), (156, 208, 624), (336, 624, 728), (364, 416, 2912)]) (.leaf [(104, 112, 1456), (156, 168, 2184), (208, 336, 546), (364, 416, 2912)])) (.leaf [(104, 112, 1456), (156, 168, 2184), (156, 208, 624), (364, 416, 2912)]))) (.branch 546 (.branch 1248 (.branch 1456 (.leaf [(104, 112, 1456), (208, 336, 546), (273, 336, 1456), (336, 624, 728), (364, 416, 2912)]) (.leaf [(104, 168, 273), (112, 168, 336), (208, 336, 546), (336, 624, 728)])) (.leaf [(104, 112, 1456), (208, 336, 546), (336, 624, 728), (364, 416, 2912)])) (.branch 1248 (.branch 1456 (.leaf [(104, 112, 1456), (273, 336, 1456), (336, 624, 728), (364, 416, 2912)]) (.leaf [(104, 168, 273), (112, 168, 336), (336, 624, 728)])) (.leaf [(104, 112, 1456), (336, 624, 728), (364, 416, 2912)]))))) (.branch 1248 (.branch 2912 (.leaf [(104, 112, 1456), (156, 208, 624), (224, 273, 1248), (364, 416, 2912), (546, 672, 2912), (1248, 2184, 2912)]) (.branch 273 (.branch 624 (.leaf [(104, 112, 1456), (156, 208, 624), (224, 273, 1248), (336, 624, 728), (416, 624, 1248)]) (.leaf [(104, 112, 1456), (156, 273, 364), (208, 336, 546), (224, 273, 1248)])) (.leaf [(104, 112, 1456), (156, 208, 624), (224, 336, 672), (546, 728, 2184)]))) (.leaf [(104, 112, 1456), (156, 208, 624), (224, 336, 672), (364, 416, 2912), (546, 728, 2184)]))) (.branch 1248 (.branch 2912 (.branch 156 (.branch 168 (.branch 224 (.branch 273 (.contra 224 273 1248) (.leaf [(104, 112, 1456), (156, 168, 2184), (156, 208, 624), (168, 224, 672), (364, 416, 2912)])) (.leaf [(104, 112, 1456), (156, 168, 2184), (156, 208, 624), (156, 273, 364), (546, 672, 2912)])) (.leaf [(104, 112, 1456), (156, 208, 624), (156, 273, 364), (546, 672, 2912), (1248, 2184, 2912)])) (.branch 224 (.leaf [(104, 112, 1456), (168, 224, 672), (208, 224, 2912), (224, 273, 1248), (364, 416, 2912)]) (.leaf [(104, 112, 1456), (364, 416, 2912), (546, 672, 2912), (1248, 2184, 2912)]))) (.branch 156 (.branch 168 (.leaf [(104, 112, 1456), (156, 168, 2184), (156, 208, 624), (156, 273, 364), (168, 224, 672)]) (.leaf [(104, 112, 1456), (156, 208, 624), (156, 273, 364), (546, 728, 2184)])) (.leaf [(104, 112, 1456), (168, 224, 672), (416, 624, 1248), (546, 728, 2184)]))) (.branch 156 (.leaf [(104, 112, 1456), (156, 168, 2184), (156, 208, 624), (156, 273, 364), (546, 672, 2912)]) (.leaf [(104, 112, 1456), (168, 224, 672), (364, 416, 2912), (546, 728, 2184)])))))
theorem g45_drop_ge_8 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    8 ≤ dropList S (g45_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g45_nodes 8 (is302Free_fiber hS hm) g45_cert (by decide)
#print axioms g45_drop_ge_8

def g47_nodes : List Nat := [6, 9, 12, 18, 21, 28, 36, 42, 63, 84, 126, 252]
def g47_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 36 (.branch 84 (.branch 28 (.leaf [(6, 9, 18), (12, 21, 28), (28, 36, 126), (28, 42, 84), (36, 63, 84)]) (.branch 18 (.leaf [(6, 9, 18), (12, 18, 36), (18, 21, 126), (36, 42, 252)]) (.leaf [(9, 12, 36), (36, 42, 252), (36, 63, 84)]))) (.branch 12 (.branch 18 (.contra 12 18 36) (.leaf [(9, 12, 36), (12, 21, 28), (36, 42, 252)])) (.leaf [(6, 9, 18), (28, 36, 126), (36, 42, 252)]))) (.branch 84 (.branch 21 (.branch 28 (.contra 21 28 84) (.branch 126 (.leaf [(6, 9, 18), (42, 63, 126), (84, 126, 252)]) (.leaf [(6, 9, 18), (63, 84, 252)]))) (.leaf [(6, 9, 18), (28, 42, 84), (63, 84, 252)])) (.leaf [(6, 9, 18), (12, 21, 28), (42, 63, 126)])))
theorem g47_drop_ge_5 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    5 ≤ dropList S (g47_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g47_nodes 5 (is302Free_fiber hS hm) g47_cert (by decide)
#print axioms g47_drop_ge_5

def g48_nodes : List Nat := [36, 45, 50, 60, 75, 90, 100, 150, 180, 225, 300, 450]
def g48_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 60 (.branch 150 (.branch 180 (.leaf [(36, 45, 180), (50, 60, 300), (60, 90, 180), (60, 100, 150), (150, 225, 450)]) (.leaf [(36, 60, 90), (45, 50, 450), (60, 75, 300), (60, 100, 150)])) (.branch 180 (.leaf [(36, 45, 180), (50, 60, 300), (60, 90, 180), (100, 180, 225)]) (.leaf [(36, 60, 90), (45, 50, 450), (60, 75, 300)]))) (.branch 150 (.leaf [(36, 45, 180), (50, 75, 150), (90, 150, 225), (100, 150, 300)]) (.branch 180 (.leaf [(36, 45, 180), (75, 90, 450), (100, 180, 225)]) (.leaf [(45, 50, 450), (75, 100, 300)]))))
theorem g48_drop_ge_5 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    5 ≤ dropList S (g48_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g48_nodes 5 (is302Free_fiber hS hm) g48_cert (by decide)
#print axioms g48_drop_ge_5

def g50_nodes : List Nat := [77, 84, 88, 132, 154, 231, 264, 308, 462, 616, 924, 1848]
def g50_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 231 (.branch 924 (.leaf [(77, 84, 924), (88, 132, 264), (154, 231, 462), (231, 308, 924), (616, 924, 1848)]) (.leaf [(77, 88, 616), (84, 132, 231), (154, 231, 462), (231, 264, 1848)])) (.branch 616 (.branch 924 (.leaf [(77, 84, 924), (88, 132, 264), (308, 462, 924), (616, 924, 1848)]) (.branch 88 (.leaf [(77, 88, 616), (84, 88, 1848), (88, 132, 264)]) (.branch 264 (.leaf [(264, 308, 1848), (264, 462, 616)]) (.leaf [(462, 616, 1848)])))) (.branch 924 (.leaf [(77, 84, 924), (88, 132, 264), (308, 462, 924)]) (.branch 88 (.leaf [(84, 88, 1848), (88, 132, 264)]) (.leaf [(264, 308, 1848)])))))
theorem g50_drop_ge_5 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    5 ≤ dropList S (g50_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g50_nodes 5 (is302Free_fiber hS hm) g50_cert (by decide)
#print axioms g50_drop_ge_5

def g52_nodes : List Nat := [132, 140, 154, 165, 308, 385, 420, 660, 924, 1155, 1540, 2310]
def g52_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 660 (.branch 924 (.branch 1540 (.branch 2310 (.contra 660 924 2310) (.leaf [(132, 154, 924), (140, 165, 924), (308, 385, 1540), (420, 660, 1155)])) (.branch 132 (.leaf [(132, 140, 2310), (132, 154, 924), (132, 165, 660), (308, 420, 1155)]) (.leaf [(140, 165, 924), (308, 420, 1155), (385, 660, 924)]))) (.branch 1155 (.branch 1540 (.contra 660 1155 1540) (.branch 132 (.leaf [(132, 140, 2310), (132, 165, 660), (308, 420, 1155)]) (.leaf [(154, 165, 2310), (308, 420, 1155)]))) (.branch 132 (.leaf [(132, 140, 2310), (132, 165, 660), (308, 385, 1540)]) (.branch 154 (.leaf [(140, 154, 1540), (154, 165, 2310)]) (.leaf [(308, 385, 1540)]))))) (.branch 140 (.leaf [(132, 140, 2310), (140, 154, 1540), (140, 165, 924), (308, 420, 1155)]) (.branch 154 (.leaf [(132, 154, 924), (154, 165, 2310), (308, 385, 1540)]) (.branch 308 (.leaf [(308, 385, 1540), (308, 420, 1155)]) (.leaf [(924, 1540, 2310)])))))
theorem g52_drop_ge_5 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    5 ≤ dropList S (g52_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g52_nodes 5 (is302Free_fiber hS hm) g52_cert (by decide)
#print axioms g52_drop_ge_5

def g53_nodes : List Nat := [2, 3, 4, 6, 12, 15, 18, 30, 36, 45, 55, 60, 90, 110, 132, 180, 660]
def g53_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 60 (.branch 12 (.branch 36 (.leaf [(2, 3, 6), (12, 15, 60), (12, 18, 36), (30, 36, 180), (36, 60, 90), (55, 60, 660), (60, 110, 132)]) (.leaf [(2, 3, 6), (12, 15, 60), (18, 30, 45), (55, 60, 660), (60, 90, 180), (60, 110, 132)])) (.branch 45 (.branch 90 (.branch 180 (.contra 45 60 180) (.leaf [(2, 3, 6), (15, 18, 90), (30, 45, 90), (36, 60, 90), (55, 60, 660)])) (.leaf [(2, 3, 6), (18, 30, 45), (36, 45, 180), (55, 60, 660), (60, 110, 132)])) (.leaf [(2, 3, 6), (15, 18, 90), (30, 36, 180), (55, 60, 660), (60, 110, 132)]))) (.branch 12 (.branch 18 (.branch 30 (.branch 36 (.contra 12 18 36) (.branch 3 (.leaf [(2, 3, 6), (3, 4, 12), (15, 18, 90), (18, 30, 45), (110, 132, 660)]) (.leaf [(4, 6, 12), (15, 18, 90), (18, 30, 45), (110, 132, 660)]))) (.branch 3 (.leaf [(2, 3, 6), (3, 4, 12), (12, 18, 36), (15, 18, 90), (110, 132, 660)]) (.leaf [(4, 6, 12), (12, 18, 36), (15, 18, 90), (110, 132, 660)]))) (.branch 3 (.branch 4 (.contra 3 4 12) (.branch 30 (.leaf [(2, 3, 6), (30, 36, 180), (30, 45, 90), (110, 132, 660)]) (.leaf [(2, 3, 6), (36, 45, 180), (110, 132, 660)]))) (.branch 30 (.leaf [(4, 6, 12), (30, 36, 180), (30, 45, 90), (110, 132, 660)]) (.leaf [(4, 6, 12), (36, 45, 180), (110, 132, 660)])))) (.branch 30 (.branch 45 (.branch 18 (.contra 18 30 45) (.leaf [(2, 3, 6), (30, 36, 180), (30, 45, 90), (110, 132, 660)])) (.leaf [(2, 3, 6), (15, 18, 90), (30, 36, 180), (110, 132, 660)])) (.leaf [(2, 3, 6), (15, 18, 90), (36, 45, 180), (110, 132, 660)]))))
theorem g53_drop_ge_7 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    7 ≤ dropList S (g53_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g53_nodes 7 (is302Free_fiber hS hm) g53_cert (by decide)
#print axioms g53_drop_ge_7

def g54_nodes : List Nat := [42, 45, 54, 63, 70, 90, 105, 126, 135, 162, 189, 210, 270, 315, 405, 630, 810]
def g54_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 90 (.branch 630 (.branch 70 (.branch 126 (.branch 270 (.leaf [(42, 45, 630), (54, 90, 135), (63, 70, 630), (70, 90, 315), (70, 105, 210), (162, 270, 405), (189, 270, 630)]) (.branch 42 (.leaf [(42, 45, 630), (42, 54, 189), (42, 63, 126), (42, 70, 105), (70, 90, 315), (135, 162, 810)]) (.leaf [(45, 70, 126), (54, 90, 135), (63, 70, 630), (70, 90, 315), (70, 105, 210)]))) (.leaf [(42, 45, 630), (54, 90, 135), (63, 70, 630), (70, 90, 315), (70, 105, 210), (162, 270, 405)])) (.leaf [(42, 45, 630), (54, 90, 135), (63, 90, 210), (90, 105, 630), (90, 126, 315), (162, 270, 405)])) (.branch 70 (.branch 126 (.branch 270 (.leaf [(42, 54, 189), (45, 70, 126), (63, 90, 210), (70, 90, 315), (90, 135, 270), (162, 270, 405)]) (.leaf [(42, 54, 189), (45, 70, 126), (63, 90, 210), (70, 90, 315), (135, 162, 810)])) (.branch 270 (.leaf [(42, 54, 189), (63, 90, 210), (70, 90, 315), (90, 135, 270), (162, 270, 405)]) (.leaf [(42, 54, 189), (63, 90, 210), (70, 90, 315), (135, 162, 810)]))) (.branch 270 (.leaf [(42, 54, 189), (63, 90, 210), (90, 126, 315), (90, 135, 270), (162, 270, 405)]) (.leaf [(42, 54, 189), (63, 90, 210), (90, 126, 315), (135, 162, 810)])))) (.branch 630 (.leaf [(42, 45, 630), (63, 70, 630), (105, 126, 630), (135, 162, 810), (189, 270, 630), (210, 315, 630)]) (.branch 42 (.branch 70 (.branch 126 (.leaf [(42, 54, 189), (42, 63, 126), (42, 70, 105), (45, 70, 126), (126, 210, 315)]) (.branch 270 (.branch 54 (.leaf [(42, 54, 189), (42, 70, 105), (45, 54, 270), (135, 162, 810)]) (.branch 105 (.contra 42 70 105) (.branch 162 (.leaf [(135, 162, 810), (162, 270, 405)]) (.leaf [(270, 405, 810)])))) (.leaf [(42, 54, 189), (42, 70, 105), (135, 162, 810)]))) (.branch 270 (.branch 54 (.leaf [(42, 54, 189), (42, 63, 126), (45, 54, 270), (135, 162, 810)]) (.branch 126 (.leaf [(42, 63, 126), (126, 210, 315), (135, 162, 810)]) (.branch 162 (.leaf [(135, 162, 810), (162, 270, 405)]) (.leaf [(270, 405, 810)])))) (.leaf [(42, 54, 189), (42, 63, 126), (135, 162, 810)]))) (.branch 270 (.branch 45 (.branch 70 (.leaf [(45, 54, 270), (45, 70, 126), (70, 105, 210), (135, 162, 810)]) (.leaf [(45, 54, 270), (126, 210, 315), (135, 162, 810)])) (.branch 162 (.leaf [(70, 105, 210), (135, 162, 810), (162, 270, 405)]) (.leaf [(70, 105, 210), (270, 405, 810)]))) (.branch 70 (.leaf [(45, 70, 126), (70, 105, 210), (135, 162, 810)]) (.leaf [(126, 210, 315), (135, 162, 810)]))))))
theorem g54_drop_ge_7 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    7 ≤ dropList S (g54_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g54_nodes 7 (is302Free_fiber hS hm) g54_cert (by decide)
#print axioms g54_drop_ge_7

def g59_nodes : List Nat := [7, 8, 9, 12, 14, 18, 21, 24, 28, 36, 42, 56, 63, 72, 84, 126, 168, 204, 252, 504, 952, 1071]
def g59_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 84 (.branch 168 (.branch 72 (.branch 24 (.branch 36 (.contra 24 36 72) (.branch 56 (.contra 56 84 168) (.branch 21 (.contra 21 24 168) (.leaf [(8, 9, 72), (12, 14, 84), (18, 24, 72), (24, 28, 168), (42, 63, 126), (72, 84, 504)])))) (.branch 63 (.leaf [(7, 8, 56), (9, 12, 36), (14, 18, 63), (21, 28, 84), (42, 63, 126), (63, 72, 504), (63, 84, 252), (168, 204, 952)]) (.branch 126 (.contra 72 126 168) (.branch 12 (.leaf [(7, 8, 56), (9, 12, 36), (12, 14, 84), (12, 21, 28), (72, 84, 504), (168, 204, 952)]) (.branch 42 (.leaf [(7, 8, 56), (14, 21, 42), (28, 42, 84), (36, 42, 252), (72, 84, 504)]) (.leaf [(7, 8, 56), (21, 28, 84), (72, 84, 504), (168, 204, 952)])))))) (.branch 42 (.branch 12 (.branch 21 (.leaf [(7, 8, 56), (9, 12, 36), (12, 14, 84), (12, 21, 28), (18, 21, 126), (21, 24, 168), (63, 84, 252), (168, 204, 952)]) (.leaf [(7, 8, 56), (9, 12, 36), (12, 14, 84), (24, 28, 168), (42, 63, 126), (168, 204, 952), (168, 252, 504)])) (.branch 56 (.contra 42 56 168) (.branch 126 (.leaf [(14, 18, 63), (21, 24, 168), (28, 36, 126), (84, 126, 252), (126, 168, 504), (168, 204, 952)]) (.leaf [(14, 18, 63), (21, 24, 168), (28, 42, 84), (36, 42, 252), (168, 204, 952)])))) (.branch 12 (.leaf [(7, 8, 56), (9, 12, 36), (12, 14, 84), (12, 21, 28), (63, 84, 252), (126, 168, 504), (168, 204, 952)]) (.leaf [(7, 8, 56), (14, 18, 63), (21, 24, 168), (28, 36, 126), (168, 204, 952), (168, 252, 504)])))) (.branch 36 (.branch 63 (.contra 36 63 84) (.branch 12 (.leaf [(7, 8, 56), (9, 12, 36), (12, 14, 84), (12, 18, 36), (12, 21, 28), (24, 36, 72), (36, 42, 252)]) (.branch 72 (.leaf [(7, 8, 56), (14, 21, 42), (18, 24, 72), (28, 36, 126), (72, 84, 504), (204, 252, 1071)]) (.branch 42 (.leaf [(7, 8, 56), (14, 21, 42), (28, 36, 126), (36, 42, 252), (504, 952, 1071)]) (.branch 126 (.leaf [(7, 8, 56), (18, 21, 126), (28, 36, 126), (84, 126, 252)]) (.leaf [(7, 8, 56), (21, 28, 84), (204, 252, 1071)])))))) (.branch 63 (.branch 72 (.branch 21 (.branch 42 (.branch 56 (.leaf [(7, 8, 56), (12, 14, 84), (18, 21, 126), (21, 28, 84), (24, 42, 56), (56, 63, 504), (56, 72, 252)]) (.leaf [(8, 9, 72), (12, 14, 84), (18, 21, 126), (21, 28, 84), (63, 72, 504), (63, 84, 252)])) (.leaf [(7, 8, 56), (12, 14, 84), (18, 21, 126), (21, 28, 84), (63, 72, 504), (63, 84, 252)])) (.leaf [(7, 8, 56), (12, 14, 84), (18, 24, 72), (28, 42, 84), (63, 72, 504), (63, 84, 252)])) (.leaf [(7, 8, 56), (12, 14, 84), (18, 21, 126), (28, 42, 84), (63, 84, 252), (504, 952, 1071)])) (.leaf [(7, 8, 56), (12, 14, 84), (18, 21, 126), (28, 42, 84), (72, 84, 504), (204, 252, 1071)])))) (.branch 168 (.branch 24 (.leaf [(7, 8, 56), (9, 12, 36), (14, 18, 63), (21, 24, 168), (24, 28, 168), (72, 126, 168), (168, 204, 952), (168, 252, 504)]) (.branch 126 (.branch 504 (.contra 126 168 504) (.branch 36 (.leaf [(7, 8, 56), (9, 12, 36), (14, 18, 63), (28, 36, 126), (36, 42, 252), (72, 126, 168)]) (.leaf [(7, 8, 56), (12, 21, 28), (14, 18, 63), (72, 126, 168), (168, 204, 952)]))) (.branch 56 (.leaf [(7, 8, 56), (9, 12, 36), (14, 18, 63), (42, 56, 168), (56, 72, 252), (168, 204, 952)]) (.leaf [(8, 9, 72), (12, 18, 36), (14, 21, 42), (168, 204, 952), (168, 252, 504)])))) (.branch 36 (.leaf [(7, 8, 56), (9, 12, 36), (14, 18, 63), (24, 36, 72), (28, 36, 126), (36, 42, 252), (504, 952, 1071)]) (.branch 56 (.leaf [(7, 8, 56), (12, 21, 28), (14, 18, 63), (24, 42, 56), (56, 72, 252), (504, 952, 1071)]) (.branch 18 (.branch 21 (.leaf [(8, 9, 72), (12, 21, 28), (14, 18, 63), (18, 21, 126), (204, 252, 1071)]) (.branch 63 (.leaf [(8, 9, 72), (14, 18, 63), (42, 63, 126), (204, 252, 1071)]) (.branch 8 (.leaf [(8, 9, 72), (8, 12, 24), (204, 252, 1071)]) (.leaf [(18, 24, 72), (204, 252, 1071)])))) (.leaf [(8, 9, 72), (12, 21, 28), (42, 63, 126), (204, 252, 1071)]))))))
theorem g59_drop_ge_9 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    9 ≤ dropList S (g59_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g59_nodes 9 (is302Free_fiber hS hm) g59_cert (by decide)
#print axioms g59_drop_ge_9

def g60_nodes : List Nat := [14, 15, 18, 21, 27, 30, 42, 45, 54, 63, 70, 90, 105, 126, 135, 210, 270, 315, 378, 630, 945, 1890]
def g60_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 90 (.branch 126 (.branch 210 (.branch 630 (.branch 70 (.branch 270 (.leaf [(14, 15, 210), (18, 21, 126), (27, 30, 270), (42, 45, 630), (54, 63, 378), (70, 90, 315), (70, 105, 210), (90, 135, 270), (210, 270, 945)]) (.branch 18 (.leaf [(14, 15, 210), (18, 21, 126), (18, 27, 54), (18, 30, 45), (42, 63, 126), (70, 90, 315), (70, 105, 210), (126, 135, 1890)]) (.leaf [(14, 15, 210), (21, 30, 70), (42, 45, 630), (54, 63, 378), (70, 90, 315), (70, 105, 210), (126, 135, 1890)]))) (.leaf [(14, 15, 210), (18, 21, 126), (27, 30, 270), (42, 45, 630), (54, 63, 378), (90, 105, 630), (90, 126, 315), (126, 135, 1890)])) (.branch 270 (.leaf [(14, 15, 210), (18, 21, 126), (27, 30, 270), (42, 63, 126), (45, 54, 270), (70, 90, 315), (90, 135, 270), (210, 270, 945)]) (.leaf [(14, 15, 210), (18, 21, 126), (30, 42, 105), (45, 70, 126), (54, 63, 378), (90, 126, 315), (126, 135, 1890)]))) (.branch 630 (.branch 18 (.leaf [(14, 18, 63), (15, 18, 90), (18, 21, 126), (18, 27, 54), (18, 30, 45), (42, 70, 105), (90, 126, 315), (90, 135, 270)]) (.leaf [(14, 21, 42), (27, 30, 270), (45, 70, 126), (54, 63, 378), (90, 105, 630), (90, 126, 315), (126, 135, 1890)])) (.branch 18 (.leaf [(14, 18, 63), (15, 18, 90), (18, 21, 126), (18, 27, 54), (18, 30, 45), (42, 70, 105), (90, 126, 315)]) (.leaf [(14, 21, 42), (27, 30, 270), (45, 70, 126), (54, 63, 378), (90, 126, 315), (126, 135, 1890)])))) (.branch 210 (.branch 270 (.leaf [(14, 15, 210), (18, 27, 54), (21, 30, 70), (42, 45, 630), (63, 90, 210), (90, 135, 270), (210, 270, 945), (270, 315, 1890)]) (.branch 630 (.leaf [(14, 15, 210), (18, 27, 54), (21, 30, 70), (42, 45, 630), (63, 90, 210), (90, 105, 630), (135, 210, 378)]) (.branch 18 (.leaf [(14, 15, 210), (18, 27, 54), (18, 30, 45), (42, 70, 105), (63, 90, 210), (135, 210, 378)]) (.branch 70 (.leaf [(14, 15, 210), (21, 30, 70), (42, 70, 105), (54, 63, 378), (70, 90, 315)]) (.branch 378 (.leaf [(14, 15, 210), (30, 42, 105), (54, 63, 378), (135, 210, 378)]) (.leaf [(14, 15, 210), (30, 42, 105), (54, 90, 135)])))))) (.branch 30 (.leaf [(14, 18, 63), (21, 30, 70), (27, 30, 270), (30, 42, 105), (30, 45, 90), (54, 90, 135), (315, 378, 1890)]) (.branch 630 (.leaf [(14, 18, 63), (42, 45, 630), (54, 90, 135), (70, 90, 315), (90, 105, 630), (270, 378, 945)]) (.branch 54 (.leaf [(14, 18, 63), (42, 70, 105), (45, 54, 270), (54, 90, 135), (315, 378, 1890)]) (.leaf [(14, 18, 63), (42, 70, 105), (90, 135, 270), (315, 378, 1890)])))))) (.branch 126 (.branch 210 (.leaf [(14, 15, 210), (18, 21, 126), (27, 30, 270), (42, 45, 630), (54, 63, 378), (70, 105, 210), (126, 135, 1890), (126, 210, 315)]) (.branch 42 (.branch 630 (.branch 18 (.leaf [(14, 18, 63), (18, 21, 126), (18, 27, 54), (18, 30, 45), (42, 70, 105), (126, 135, 1890), (270, 378, 945)]) (.leaf [(14, 21, 42), (27, 30, 270), (42, 45, 630), (42, 63, 126), (42, 70, 105), (126, 135, 1890)])) (.branch 18 (.leaf [(14, 18, 63), (18, 21, 126), (18, 27, 54), (18, 30, 45), (42, 70, 105), (126, 135, 1890)]) (.leaf [(14, 21, 42), (27, 30, 270), (42, 63, 126), (42, 70, 105), (126, 135, 1890)]))) (.branch 18 (.leaf [(14, 18, 63), (18, 21, 126), (18, 27, 54), (18, 30, 45), (105, 126, 630), (126, 135, 1890)]) (.branch 270 (.leaf [(21, 30, 70), (45, 54, 270), (105, 126, 630), (126, 135, 1890), (270, 378, 945)]) (.leaf [(21, 30, 70), (54, 63, 378), (105, 126, 630), (126, 135, 1890)]))))) (.branch 210 (.branch 270 (.leaf [(14, 15, 210), (18, 27, 54), (21, 30, 70), (42, 45, 630), (135, 210, 378), (210, 270, 945), (270, 315, 1890)]) (.branch 630 (.leaf [(14, 15, 210), (18, 27, 54), (21, 30, 70), (42, 45, 630), (135, 210, 378), (210, 315, 630)]) (.branch 14 (.leaf [(14, 15, 210), (14, 18, 63), (14, 21, 42), (70, 105, 210), (135, 210, 378)]) (.branch 30 (.leaf [(18, 27, 54), (21, 30, 70), (30, 42, 105), (135, 210, 378)]) (.leaf [(18, 27, 54), (42, 70, 105), (135, 210, 378)]))))) (.branch 30 (.branch 42 (.leaf [(14, 18, 63), (21, 30, 70), (27, 30, 270), (30, 42, 105), (42, 45, 630), (315, 378, 1890)]) (.branch 270 (.leaf [(14, 18, 63), (21, 30, 70), (27, 30, 270), (45, 54, 270), (270, 315, 1890)]) (.branch 18 (.leaf [(14, 18, 63), (18, 27, 54), (18, 30, 45), (21, 30, 70)]) (.leaf [(21, 30, 70), (54, 63, 378), (630, 945, 1890)])))) (.branch 378 (.branch 630 (.branch 42 (.leaf [(14, 18, 63), (42, 45, 630), (42, 70, 105), (270, 315, 1890), (378, 630, 945)]) (.leaf [(14, 18, 63), (45, 54, 270), (315, 378, 1890), (378, 630, 945)])) (.leaf [(14, 18, 63), (42, 70, 105), (45, 54, 270), (315, 378, 1890)])) (.branch 42 (.leaf [(14, 18, 63), (42, 45, 630), (42, 70, 105), (270, 315, 1890)]) (.leaf [(14, 18, 63), (45, 54, 270), (630, 945, 1890)])))))))
theorem g60_drop_ge_9 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    9 ≤ dropList S (g60_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g60_nodes 9 (is302Free_fiber hS hm) g60_cert (by decide)
#print axioms g60_drop_ge_9

def g61_nodes : List Nat := [42, 45, 63, 70, 75, 90, 105, 126, 150, 210, 225, 250, 315, 350, 375, 450, 525, 630, 1050, 1575, 2250, 3150]
def g61_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 630 (.branch 210 (.branch 450 (.leaf [(42, 45, 630), (63, 70, 630), (75, 90, 450), (105, 126, 630), (150, 210, 525), (210, 225, 3150), (210, 315, 630), (350, 450, 1575), (375, 450, 2250)]) (.branch 70 (.branch 90 (.branch 105 (.contra 70 105 210) (.branch 315 (.contra 70 90 315) (.branch 225 (.leaf [(42, 45, 630), (63, 70, 630), (70, 75, 1050), (90, 150, 225), (210, 225, 3150), (210, 350, 525)]) (.branch 525 (.leaf [(42, 45, 630), (63, 70, 630), (70, 75, 1050), (150, 210, 525), (210, 350, 525)]) (.leaf [(42, 45, 630), (63, 70, 630), (70, 75, 1050), (150, 250, 375)]))))) (.leaf [(42, 45, 630), (63, 70, 630), (70, 75, 1050), (70, 105, 210), (126, 210, 315), (150, 210, 525), (210, 225, 3150)])) (.leaf [(42, 45, 630), (63, 90, 210), (105, 126, 630), (150, 210, 525), (210, 225, 3150), (210, 315, 630), (630, 1050, 1575)]))) (.leaf [(42, 45, 630), (63, 70, 630), (75, 90, 450), (105, 126, 630), (150, 250, 375), (225, 350, 630), (525, 630, 3150), (630, 1050, 1575)])) (.branch 210 (.branch 450 (.branch 70 (.leaf [(42, 63, 126), (70, 75, 1050), (70, 90, 315), (70, 105, 210), (150, 210, 525), (210, 225, 3150), (350, 450, 1575), (375, 450, 2250)]) (.branch 150 (.leaf [(42, 63, 126), (75, 90, 450), (105, 150, 350), (150, 210, 525), (150, 225, 450), (150, 250, 375), (315, 450, 1050)]) (.leaf [(42, 63, 126), (75, 90, 450), (210, 225, 3150), (210, 350, 525), (315, 450, 1050), (375, 450, 2250)]))) (.branch 70 (.branch 90 (.branch 126 (.leaf [(42, 63, 126), (45, 70, 126), (70, 75, 1050), (70, 90, 315), (70, 105, 210), (90, 150, 225), (210, 350, 525)]) (.leaf [(42, 70, 105), (63, 90, 210), (70, 75, 1050), (70, 90, 315), (90, 150, 225), (210, 350, 525)])) (.branch 350 (.branch 105 (.contra 70 105 210) (.branch 126 (.leaf [(42, 63, 126), (45, 70, 126), (70, 75, 1050), (126, 210, 315), (150, 210, 525)]) (.branch 525 (.contra 210 350 525) (.leaf [(70, 75, 1050), (150, 250, 375), (210, 225, 3150)])))) (.leaf [(42, 63, 126), (70, 75, 1050), (70, 105, 210), (150, 210, 525), (210, 225, 3150)]))) (.branch 150 (.leaf [(42, 63, 126), (90, 150, 225), (105, 150, 350), (150, 210, 525), (150, 250, 375), (1050, 1575, 3150)]) (.branch 126 (.branch 315 (.contra 126 210 315) (.branch 63 (.leaf [(42, 63, 126), (63, 90, 210), (210, 225, 3150), (210, 350, 525)]) (.branch 225 (.leaf [(210, 225, 3150), (210, 350, 525), (225, 250, 2250)]) (.leaf [(210, 350, 525), (1050, 1575, 3150)])))) (.branch 350 (.branch 3150 (.leaf [(63, 90, 210), (210, 225, 3150), (210, 350, 525), (315, 350, 3150)]) (.leaf [(63, 90, 210), (210, 350, 525), (225, 250, 2250)])) (.branch 225 (.leaf [(63, 90, 210), (210, 225, 3150), (225, 250, 2250)]) (.leaf [(63, 90, 210), (1050, 1575, 3150)]))))))) (.branch 450 (.branch 70 (.branch 90 (.leaf [(42, 63, 126), (70, 75, 1050), (70, 90, 315), (90, 150, 225), (350, 450, 1575), (375, 450, 2250), (450, 525, 3150)]) (.branch 350 (.leaf [(42, 63, 126), (70, 75, 1050), (105, 150, 350), (225, 250, 2250), (315, 350, 3150), (350, 450, 1575)]) (.leaf [(42, 63, 126), (70, 75, 1050), (150, 225, 450), (375, 450, 2250), (450, 525, 3150)]))) (.leaf [(42, 63, 126), (75, 90, 450), (105, 150, 350), (225, 250, 2250), (315, 450, 1050), (450, 525, 3150)])) (.branch 70 (.branch 90 (.branch 126 (.branch 150 (.leaf [(42, 63, 126), (45, 70, 126), (70, 75, 1050), (70, 90, 315), (90, 150, 225), (105, 150, 350)]) (.leaf [(42, 63, 126), (45, 70, 126), (70, 75, 1050), (70, 90, 315), (225, 250, 2250)])) (.branch 150 (.leaf [(42, 70, 105), (70, 75, 1050), (70, 90, 315), (90, 150, 225), (150, 250, 375)]) (.leaf [(42, 70, 105), (70, 75, 1050), (70, 90, 315), (225, 250, 2250)]))) (.branch 350 (.leaf [(42, 63, 126), (70, 75, 1050), (105, 150, 350), (225, 250, 2250), (315, 350, 3150)]) (.branch 42 (.leaf [(42, 63, 126), (42, 70, 105), (70, 75, 1050), (150, 250, 375)]) (.leaf [(45, 70, 126), (70, 75, 1050), (150, 250, 375)])))) (.branch 150 (.leaf [(42, 63, 126), (90, 150, 225), (105, 150, 350), (150, 250, 375), (1050, 1575, 3150)]) (.branch 126 (.leaf [(42, 63, 126), (90, 126, 315), (225, 250, 2250), (350, 525, 1050)]) (.branch 350 (.leaf [(225, 250, 2250), (315, 350, 3150), (350, 525, 1050)]) (.leaf [(225, 250, 2250), (1050, 1575, 3150)]))))))))
theorem g61_drop_ge_9 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    9 ≤ dropList S (g61_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g61_nodes 9 (is302Free_fiber hS hm) g61_cert (by decide)
#print axioms g61_drop_ge_9

def g63_nodes : List Nat := [44, 55, 60, 70, 105, 110, 132, 140, 154, 165, 210, 220, 231, 308, 385, 420, 660, 924, 1155, 1540, 2310, 4620]
def g63_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 660 (.branch 140 (.branch 924 (.branch 2310 (.contra 660 924 2310) (.leaf [(44, 55, 220), (60, 70, 420), (110, 132, 660), (140, 154, 1540), (140, 165, 924), (210, 308, 660), (385, 660, 924), (924, 1155, 4620)])) (.branch 210 (.branch 420 (.contra 140 210 420) (.branch 110 (.leaf [(44, 55, 220), (60, 105, 140), (110, 132, 660), (110, 154, 385), (110, 210, 231), (210, 308, 660), (660, 1155, 1540)]) (.branch 220 (.leaf [(44, 55, 220), (60, 105, 140), (132, 140, 2310), (140, 154, 1540), (140, 220, 385), (165, 220, 660)]) (.leaf [(44, 60, 165), (70, 105, 210), (132, 140, 2310), (140, 154, 1540), (210, 308, 660)])))) (.branch 60 (.branch 132 (.leaf [(44, 55, 220), (60, 70, 420), (60, 105, 140), (60, 110, 132), (132, 140, 2310), (132, 165, 660), (132, 231, 308)]) (.branch 420 (.leaf [(44, 55, 220), (60, 70, 420), (60, 105, 140), (110, 154, 385), (308, 420, 1155), (1540, 2310, 4620)]) (.branch 1540 (.leaf [(44, 55, 220), (60, 105, 140), (110, 154, 385), (660, 1155, 1540), (1540, 2310, 4620)]) (.branch 220 (.leaf [(44, 55, 220), (60, 105, 140), (110, 154, 385), (165, 220, 660)]) (.leaf [(44, 60, 165), (55, 60, 660), (60, 105, 140)]))))) (.branch 1540 (.leaf [(44, 55, 220), (105, 110, 2310), (132, 165, 660), (140, 154, 1540), (308, 385, 1540), (420, 660, 1155)]) (.branch 132 (.leaf [(44, 55, 220), (105, 110, 2310), (132, 165, 660), (132, 231, 308), (385, 420, 4620)]) (.branch 220 (.leaf [(44, 55, 220), (105, 110, 2310), (140, 220, 385), (165, 220, 660)]) (.branch 420 (.leaf [(105, 110, 2310), (308, 420, 1155), (385, 420, 4620)]) (.branch 110 (.leaf [(105, 110, 2310), (110, 154, 385)]) (.leaf [(154, 165, 2310)]))))))))) (.branch 924 (.branch 2310 (.contra 660 924 2310) (.branch 132 (.leaf [(44, 55, 220), (60, 70, 420), (110, 132, 660), (132, 154, 924), (132, 165, 660), (132, 231, 308), (385, 660, 924)]) (.branch 1155 (.leaf [(44, 55, 220), (60, 70, 420), (110, 154, 385), (210, 308, 660), (660, 1155, 1540), (924, 1155, 4620)]) (.branch 210 (.branch 220 (.leaf [(44, 55, 220), (60, 70, 420), (110, 154, 385), (165, 220, 660), (210, 220, 4620)]) (.leaf [(44, 60, 165), (70, 105, 210), (110, 154, 385), (210, 308, 660)])) (.leaf [(44, 55, 220), (60, 70, 420), (110, 154, 385), (231, 308, 924)]))))) (.branch 110 (.leaf [(44, 55, 220), (60, 70, 420), (105, 110, 2310), (110, 132, 660), (110, 154, 385), (110, 210, 231), (660, 1155, 1540)]) (.branch 4620 (.branch 165 (.leaf [(44, 55, 220), (60, 70, 420), (132, 165, 660), (154, 165, 2310), (210, 308, 660), (660, 1155, 1540)]) (.branch 210 (.branch 308 (.contra 210 308 660) (.leaf [(44, 55, 220), (60, 70, 420), (210, 231, 2310), (660, 1155, 1540)])) (.leaf [(44, 55, 220), (60, 70, 420), (132, 231, 308), (660, 1155, 1540)]))) (.leaf [(44, 55, 220), (60, 70, 420), (132, 165, 660), (210, 231, 2310), (308, 385, 1540)]))))) (.branch 140 (.branch 2310 (.branch 4620 (.branch 210 (.branch 231 (.contra 210 231 2310) (.branch 420 (.contra 140 210 420) (.leaf [(44, 55, 220), (60, 105, 140), (110, 154, 385), (132, 140, 2310), (140, 165, 924), (1155, 1540, 4620)]))) (.branch 924 (.leaf [(44, 55, 220), (60, 70, 420), (105, 110, 2310), (132, 140, 2310), (140, 154, 1540), (140, 165, 924), (231, 308, 924)]) (.branch 60 (.branch 385 (.branch 420 (.contra 385 420 4620) (.branch 1540 (.contra 1540 2310 4620) (.leaf [(44, 55, 220), (60, 105, 140), (60, 110, 132), (154, 165, 2310)]))) (.leaf [(44, 55, 220), (60, 70, 420), (60, 105, 140), (60, 110, 132), (140, 154, 1540)])) (.leaf [(44, 55, 220), (105, 110, 2310), (132, 140, 2310), (140, 154, 1540), (308, 420, 1155)])))) (.leaf [(44, 55, 220), (60, 70, 420), (105, 110, 2310), (132, 140, 2310), (140, 154, 1540), (140, 165, 924), (210, 231, 2310)])) (.branch 420 (.leaf [(44, 55, 220), (60, 70, 420), (105, 140, 420), (110, 154, 385), (132, 231, 308), (140, 165, 924), (140, 210, 420)]) (.leaf [(44, 55, 220), (60, 105, 140), (110, 154, 385), (132, 231, 308), (140, 165, 924), (1155, 1540, 4620)]))) (.branch 4620 (.branch 231 (.branch 2310 (.branch 110 (.leaf [(44, 55, 220), (60, 70, 420), (105, 110, 2310), (110, 154, 385), (110, 210, 231), (132, 231, 308), (924, 1155, 4620)]) (.branch 308 (.branch 924 (.contra 231 308 924) (.leaf [(44, 55, 220), (60, 70, 420), (132, 231, 308), (154, 165, 2310), (210, 231, 2310)])) (.leaf [(44, 55, 220), (60, 70, 420), (132, 154, 924), (210, 231, 2310), (1155, 1540, 4620)]))) (.branch 308 (.leaf [(44, 55, 220), (60, 70, 420), (110, 154, 385), (132, 231, 308), (231, 308, 924), (1155, 1540, 4620)]) (.branch 60 (.branch 110 (.leaf [(44, 55, 220), (60, 70, 420), (60, 110, 132), (110, 154, 385), (110, 210, 231)]) (.leaf [(44, 55, 220), (60, 70, 420), (132, 154, 924), (1155, 1540, 4620)])) (.leaf [(44, 55, 220), (70, 105, 210), (110, 154, 385), (924, 1155, 4620)])))) (.branch 1540 (.leaf [(44, 55, 220), (60, 70, 420), (105, 110, 2310), (132, 154, 924), (308, 385, 1540), (1155, 1540, 4620)]) (.branch 60 (.leaf [(44, 55, 220), (60, 70, 420), (60, 110, 132), (154, 165, 2310), (924, 1155, 4620)]) (.leaf [(44, 55, 220), (70, 105, 210), (110, 154, 385), (308, 420, 1155)])))) (.branch 110 (.branch 231 (.leaf [(44, 55, 220), (60, 70, 420), (105, 110, 2310), (110, 154, 385), (110, 210, 231), (132, 231, 308)]) (.branch 60 (.leaf [(44, 55, 220), (60, 70, 420), (60, 110, 132), (105, 110, 2310), (110, 154, 385)]) (.leaf [(44, 55, 220), (70, 105, 210), (110, 154, 385), (308, 420, 1155)]))) (.leaf [(44, 55, 220), (60, 70, 420), (132, 154, 924), (210, 231, 2310), (308, 385, 1540)])))))
theorem g63_drop_ge_9 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    9 ≤ dropList S (g63_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g63_nodes 9 (is302Free_fiber hS hm) g63_cert (by decide)
#print axioms g63_drop_ge_9

def g64_nodes : List Nat := [2, 3, 4, 6, 12]
def g64_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 3 (.leaf [(2, 3, 6), (3, 4, 12)]) (.leaf [(4, 6, 12)]))
theorem g64_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g64_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g64_nodes 2 (is302Free_fiber hS hm) g64_cert (by decide)
#print axioms g64_drop_ge_2

def g65_nodes : List Nat := [5, 6, 10, 15, 30]
def g65_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 6 (.leaf [(5, 6, 30), (6, 10, 15)]) (.leaf [(10, 15, 30)]))
theorem g65_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g65_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g65_nodes 2 (is302Free_fiber hS hm) g65_cert (by decide)
#print axioms g65_drop_ge_2

def g66_nodes : List Nat := [12, 15, 20, 30, 60]
def g66_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 20 (.branch 60 (.leaf [(12, 15, 60), (20, 30, 60)]) (.leaf [(12, 20, 30)])) (.leaf [(12, 15, 60)]))
theorem g66_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g66_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g66_nodes 2 (is302Free_fiber hS hm) g66_cert (by decide)
#print axioms g66_drop_ge_2

def g67_nodes : List Nat := [12, 15, 24, 40, 60]
def g67_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 15 (.leaf [(12, 15, 60), (15, 24, 40)]) (.leaf [(24, 40, 60)]))
theorem g67_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g67_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g67_nodes 2 (is302Free_fiber hS hm) g67_cert (by decide)
#print axioms g67_drop_ge_2

def g68_nodes : List Nat := [15, 20, 24, 40, 60]
def g68_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 15 (.leaf [(15, 20, 60), (15, 24, 40)]) (.leaf [(24, 40, 60)]))
theorem g68_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g68_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g68_nodes 2 (is302Free_fiber hS hm) g68_cert (by decide)
#print axioms g68_drop_ge_2

def g69_nodes : List Nat := [10, 12, 15, 30, 60]
def g69_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 10 (.leaf [(10, 12, 60), (10, 15, 30)]) (.leaf [(12, 15, 60)]))
theorem g69_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g69_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g69_nodes 2 (is302Free_fiber hS hm) g69_cert (by decide)
#print axioms g69_drop_ge_2

def g70_nodes : List Nat := [6, 10, 12, 15, 60]
def g70_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 10 (.leaf [(6, 10, 15), (10, 12, 60)]) (.leaf [(12, 15, 60)]))
theorem g70_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g70_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g70_nodes 2 (is302Free_fiber hS hm) g70_cert (by decide)
#print axioms g70_drop_ge_2

def g71_nodes : List Nat := [12, 14, 21, 28, 84]
def g71_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 12 (.leaf [(12, 14, 84), (12, 21, 28)]) (.leaf [(21, 28, 84)]))
theorem g71_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g71_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g71_nodes 2 (is302Free_fiber hS hm) g71_cert (by decide)
#print axioms g71_drop_ge_2

def g72_nodes : List Nat := [21, 30, 42, 70, 105]
def g72_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 30 (.leaf [(21, 30, 70), (30, 42, 105)]) (.leaf [(42, 70, 105)]))
theorem g72_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g72_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g72_nodes 2 (is302Free_fiber hS hm) g72_cert (by decide)
#print axioms g72_drop_ge_2

def g73_nodes : List Nat := [42, 60, 70, 105, 140]
def g73_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 42 (.leaf [(42, 60, 140), (42, 70, 105)]) (.leaf [(60, 105, 140)]))
theorem g73_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g73_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g73_nodes 2 (is302Free_fiber hS hm) g73_cert (by decide)
#print axioms g73_drop_ge_2

def g74_nodes : List Nat := [21, 24, 28, 84, 168]
def g74_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 21 (.leaf [(21, 24, 168), (21, 28, 84)]) (.leaf [(24, 28, 168)]))
theorem g74_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g74_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g74_nodes 2 (is302Free_fiber hS hm) g74_cert (by decide)
#print axioms g74_drop_ge_2

def g75_nodes : List Nat := [12, 21, 24, 28, 168]
def g75_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 21 (.leaf [(12, 21, 28), (21, 24, 168)]) (.leaf [(24, 28, 168)]))
theorem g75_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g75_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g75_nodes 2 (is302Free_fiber hS hm) g75_cert (by decide)
#print axioms g75_drop_ge_2

def g76_nodes : List Nat := [18, 20, 36, 45, 180]
def g76_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 20 (.leaf [(18, 20, 180), (20, 36, 45)]) (.leaf [(36, 45, 180)]))
theorem g76_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g76_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g76_nodes 2 (is302Free_fiber hS hm) g76_cert (by decide)
#print axioms g76_drop_ge_2

def g77_nodes : List Nat := [30, 35, 42, 105, 210]
def g77_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 30 (.leaf [(30, 35, 210), (30, 42, 105)]) (.leaf [(35, 42, 210)]))
theorem g77_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g77_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g77_nodes 2 (is302Free_fiber hS hm) g77_cert (by decide)
#print axioms g77_drop_ge_2

def g79_nodes : List Nat := [66, 84, 132, 231, 308]
def g79_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 84 (.leaf [(66, 84, 308), (84, 132, 231)]) (.leaf [(132, 231, 308)]))
theorem g79_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g79_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g79_nodes 2 (is302Free_fiber hS hm) g79_cert (by decide)
#print axioms g79_drop_ge_2

def g80_nodes : List Nat := [45, 70, 90, 126, 315]
def g80_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 70 (.leaf [(45, 70, 126), (70, 90, 315)]) (.leaf [(90, 126, 315)]))
theorem g80_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g80_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g80_nodes 2 (is302Free_fiber hS hm) g80_cert (by decide)
#print axioms g80_drop_ge_2

def g81_nodes : List Nat := [70, 90, 140, 252, 315]
def g81_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 90 (.leaf [(70, 90, 315), (90, 140, 252)]) (.leaf [(140, 252, 315)]))
theorem g81_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g81_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g81_nodes 2 (is302Free_fiber hS hm) g81_cert (by decide)
#print axioms g81_drop_ge_2

def g82_nodes : List Nat := [30, 33, 55, 66, 330]
def g82_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 30 (.leaf [(30, 33, 330), (30, 55, 66)]) (.leaf [(55, 66, 330)]))
theorem g82_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g82_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g82_nodes 2 (is302Free_fiber hS hm) g82_cert (by decide)
#print axioms g82_drop_ge_2

def g83_nodes : List Nat := [40, 45, 72, 90, 360]
def g83_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 40 (.leaf [(40, 45, 360), (40, 72, 90)]) (.leaf [(72, 90, 360)]))
theorem g83_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g83_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g83_nodes 2 (is302Free_fiber hS hm) g83_cert (by decide)
#print axioms g83_drop_ge_2

def g84_nodes : List Nat := [36, 40, 45, 180, 360]
def g84_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 36 (.leaf [(36, 40, 360), (36, 45, 180)]) (.leaf [(40, 45, 360)]))
theorem g84_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g84_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g84_nodes 2 (is302Free_fiber hS hm) g84_cert (by decide)
#print axioms g84_drop_ge_2

def g85_nodes : List Nat := [20, 36, 40, 45, 360]
def g85_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 36 (.leaf [(20, 36, 45), (36, 40, 360)]) (.leaf [(40, 45, 360)]))
theorem g85_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g85_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g85_nodes 2 (is302Free_fiber hS hm) g85_cert (by decide)
#print axioms g85_drop_ge_2

def g86_nodes : List Nat := [120, 165, 220, 264, 440]
def g86_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 120 (.leaf [(120, 165, 440), (120, 220, 264)]) (.leaf [(165, 264, 440)]))
theorem g86_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g86_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g86_nodes 2 (is302Free_fiber hS hm) g86_cert (by decide)
#print axioms g86_drop_ge_2

def g87_nodes : List Nat := [63, 72, 112, 144, 504]
def g87_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 63 (.leaf [(63, 72, 504), (63, 112, 144)]) (.leaf [(112, 144, 504)]))
theorem g87_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g87_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g87_nodes 2 (is302Free_fiber hS hm) g87_cert (by decide)
#print axioms g87_drop_ge_2

def g88_nodes : List Nat := [56, 63, 72, 252, 504]
def g88_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 56 (.leaf [(56, 63, 504), (56, 72, 252)]) (.leaf [(63, 72, 504)]))
theorem g88_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g88_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g88_nodes 2 (is302Free_fiber hS hm) g88_cert (by decide)
#print axioms g88_drop_ge_2

def g89_nodes : List Nat := [56, 63, 112, 144, 504]
def g89_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 63 (.leaf [(56, 63, 504), (63, 112, 144)]) (.leaf [(112, 144, 504)]))
theorem g89_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g89_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g89_nodes 2 (is302Free_fiber hS hm) g89_cert (by decide)
#print axioms g89_drop_ge_2

def g90_nodes : List Nat := [120, 156, 195, 312, 520]
def g90_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 120 (.leaf [(120, 156, 520), (120, 195, 312)]) (.leaf [(195, 312, 520)]))
theorem g90_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g90_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g90_nodes 2 (is302Free_fiber hS hm) g90_cert (by decide)
#print axioms g90_drop_ge_2

def g91_nodes : List Nat := [120, 165, 240, 440, 528]
def g91_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 165 (.leaf [(120, 165, 440), (165, 240, 528)]) (.leaf [(240, 440, 528)]))
theorem g91_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g91_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g91_nodes 2 (is302Free_fiber hS hm) g91_cert (by decide)
#print axioms g91_drop_ge_2

def g92_nodes : List Nat := [165, 240, 264, 440, 528]
def g92_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 165 (.leaf [(165, 240, 528), (165, 264, 440)]) (.leaf [(240, 440, 528)]))
theorem g92_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g92_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g92_nodes 2 (is302Free_fiber hS hm) g92_cert (by decide)
#print axioms g92_drop_ge_2

def g93_nodes : List Nat := [39, 42, 78, 91, 546]
def g93_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 42 (.leaf [(39, 42, 546), (42, 78, 91)]) (.leaf [(78, 91, 546)]))
theorem g93_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g93_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g93_nodes 2 (is302Free_fiber hS hm) g93_cert (by decide)
#print axioms g93_drop_ge_2

def g94_nodes : List Nat := [130, 180, 260, 468, 585]
def g94_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 180 (.leaf [(130, 180, 468), (180, 260, 585)]) (.leaf [(260, 468, 585)]))
theorem g94_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g94_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g94_nodes 2 (is302Free_fiber hS hm) g94_cert (by decide)
#print axioms g94_drop_ge_2

def g95_nodes : List Nat := [84, 132, 168, 231, 616]
def g95_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 132 (.leaf [(84, 132, 231), (132, 168, 616)]) (.leaf [(168, 231, 616)]))
theorem g95_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g95_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g95_nodes 2 (is302Free_fiber hS hm) g95_cert (by decide)
#print axioms g95_drop_ge_2

def g96_nodes : List Nat := [30, 55, 60, 66, 660]
def g96_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 55 (.leaf [(30, 55, 66), (55, 60, 660)]) (.leaf [(60, 66, 660)]))
theorem g96_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g96_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g96_nodes 2 (is302Free_fiber hS hm) g96_cert (by decide)
#print axioms g96_drop_ge_2

def g97_nodes : List Nat := [77, 126, 154, 198, 693]
def g97_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 126 (.leaf [(77, 126, 198), (126, 154, 693)]) (.leaf [(154, 198, 693)]))
theorem g97_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g97_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g97_nodes 2 (is302Free_fiber hS hm) g97_cert (by decide)
#print axioms g97_drop_ge_2

def g98_nodes : List Nat := [210, 273, 390, 455, 910]
def g98_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 210 (.leaf [(210, 273, 910), (210, 390, 455)]) (.leaf [(273, 390, 910)]))
theorem g98_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g98_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g98_nodes 2 (is302Free_fiber hS hm) g98_cert (by decide)
#print axioms g98_drop_ge_2

def g99_nodes : List Nat := [273, 390, 420, 780, 910]
def g99_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 273 (.leaf [(273, 390, 910), (273, 420, 780)]) (.leaf [(420, 780, 910)]))
theorem g99_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g99_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g99_nodes 2 (is302Free_fiber hS hm) g99_cert (by decide)
#print axioms g99_drop_ge_2

def g100_nodes : List Nat := [180, 260, 360, 585, 936]
def g100_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 260 (.leaf [(180, 260, 585), (260, 360, 936)]) (.leaf [(360, 585, 936)]))
theorem g100_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g100_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g100_nodes 2 (is302Free_fiber hS hm) g100_cert (by decide)
#print axioms g100_drop_ge_2

def g101_nodes : List Nat := [260, 360, 468, 585, 936]
def g101_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 260 (.leaf [(260, 360, 936), (260, 468, 585)]) (.leaf [(360, 585, 936)]))
theorem g101_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g101_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g101_nodes 2 (is302Free_fiber hS hm) g101_cert (by decide)
#print axioms g101_drop_ge_2

def g102_nodes : List Nat := [90, 99, 110, 495, 990]
def g102_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 90 (.leaf [(90, 99, 990), (90, 110, 495)]) (.leaf [(99, 110, 990)]))
theorem g102_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g102_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g102_nodes 2 (is302Free_fiber hS hm) g102_cert (by decide)
#print axioms g102_drop_ge_2

def g103_nodes : List Nat := [120, 195, 240, 312, 1040]
def g103_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 195 (.leaf [(120, 195, 312), (195, 240, 1040)]) (.leaf [(240, 312, 1040)]))
theorem g103_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g103_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g103_nodes 2 (is302Free_fiber hS hm) g103_cert (by decide)
#print axioms g103_drop_ge_2

def g104_nodes : List Nat := [195, 240, 312, 520, 1040]
def g104_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 195 (.leaf [(195, 240, 1040), (195, 312, 520)]) (.leaf [(240, 312, 1040)]))
theorem g104_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g104_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g104_nodes 2 (is302Free_fiber hS hm) g104_cert (by decide)
#print axioms g104_drop_ge_2

def g105_nodes : List Nat := [42, 78, 84, 91, 1092]
def g105_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 78 (.leaf [(42, 78, 91), (78, 84, 1092)]) (.leaf [(84, 91, 1092)]))
theorem g105_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g105_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g105_nodes 2 (is302Free_fiber hS hm) g105_cert (by decide)
#print axioms g105_drop_ge_2

def g106_nodes : List Nat := [78, 84, 91, 546, 1092]
def g106_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 78 (.leaf [(78, 84, 1092), (78, 91, 546)]) (.leaf [(84, 91, 1092)]))
theorem g106_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g106_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g106_nodes 2 (is302Free_fiber hS hm) g106_cert (by decide)
#print axioms g106_drop_ge_2

def g107_nodes : List Nat := [255, 330, 510, 935, 1122]
def g107_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 330 (.leaf [(255, 330, 1122), (330, 510, 935)]) (.leaf [(510, 935, 1122)]))
theorem g107_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g107_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g107_nodes 2 (is302Free_fiber hS hm) g107_cert (by decide)
#print axioms g107_drop_ge_2

def g109_nodes : List Nat := [360, 520, 585, 936, 1170]
def g109_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 360 (.leaf [(360, 520, 1170), (360, 585, 936)]) (.leaf [(520, 936, 1170)]))
theorem g109_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g109_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g109_nodes 2 (is302Free_fiber hS hm) g109_cert (by decide)
#print axioms g109_drop_ge_2

def g110_nodes : List Nat := [68, 72, 136, 153, 1224]
def g110_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 72 (.leaf [(68, 72, 1224), (72, 136, 153)]) (.leaf [(136, 153, 1224)]))
theorem g110_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g110_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g110_nodes 2 (is302Free_fiber hS hm) g110_cert (by decide)
#print axioms g110_drop_ge_2

def g111_nodes : List Nat := [117, 198, 234, 286, 1287]
def g111_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 198 (.leaf [(117, 198, 286), (198, 234, 1287)]) (.leaf [(234, 286, 1287)]))
theorem g111_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g111_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g111_nodes 2 (is302Free_fiber hS hm) g111_cert (by decide)
#print axioms g111_drop_ge_2

def g112_nodes : List Nat := [234, 286, 396, 572, 1287]
def g112_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 234 (.leaf [(234, 286, 1287), (234, 396, 572)]) (.leaf [(396, 572, 1287)]))
theorem g112_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g112_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g112_nodes 2 (is302Free_fiber hS hm) g112_cert (by decide)
#print axioms g112_drop_ge_2

def g113_nodes : List Nat := [308, 420, 616, 1155, 1320]
def g113_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 420 (.leaf [(308, 420, 1155), (420, 616, 1320)]) (.leaf [(616, 1155, 1320)]))
theorem g113_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g113_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g113_nodes 2 (is302Free_fiber hS hm) g113_cert (by decide)
#print axioms g113_drop_ge_2

def g114_nodes : List Nat := [420, 616, 660, 1155, 1320]
def g114_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 420 (.leaf [(420, 616, 1320), (420, 660, 1155)]) (.leaf [(616, 1155, 1320)]))
theorem g114_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g114_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g114_nodes 2 (is302Free_fiber hS hm) g114_cert (by decide)
#print axioms g114_drop_ge_2

def g115_nodes : List Nat := [468, 612, 936, 1768, 1989]
def g115_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 612 (.leaf [(468, 612, 1989), (612, 936, 1768)]) (.leaf [(936, 1768, 1989)]))
theorem g115_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g115_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g115_nodes 2 (is302Free_fiber hS hm) g115_cert (by decide)
#print axioms g115_drop_ge_2

def g116_nodes : List Nat := [612, 884, 936, 1768, 1989]
def g116_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 612 (.leaf [(612, 884, 1989), (612, 936, 1768)]) (.leaf [(936, 1768, 1989)]))
theorem g116_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g116_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g116_nodes 2 (is302Free_fiber hS hm) g116_cert (by decide)
#print axioms g116_drop_ge_2

def g117_nodes : List Nat := [72, 136, 144, 153, 2448]
def g117_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 136 (.leaf [(72, 136, 153), (136, 144, 2448)]) (.leaf [(144, 153, 2448)]))
theorem g117_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g117_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g117_nodes 2 (is302Free_fiber hS hm) g117_cert (by decide)
#print axioms g117_drop_ge_2

def g118_nodes : List Nat := [462, 561, 714, 1309, 2618]
def g118_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 462 (.leaf [(462, 561, 2618), (462, 714, 1309)]) (.leaf [(561, 714, 2618)]))
theorem g118_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g118_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g118_nodes 2 (is302Free_fiber hS hm) g118_cert (by decide)
#print axioms g118_drop_ge_2

def g119_nodes : List Nat := [182, 195, 210, 1365, 2730]
def g119_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 182 (.leaf [(182, 195, 2730), (182, 210, 1365)]) (.leaf [(195, 210, 2730)]))
theorem g119_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g119_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g119_nodes 2 (is302Free_fiber hS hm) g119_cert (by decide)
#print axioms g119_drop_ge_2

def g121_nodes : List Nat := [182, 195, 364, 420, 2730]
def g121_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 195 (.leaf [(182, 195, 2730), (195, 364, 420)]) (.leaf [(364, 420, 2730)]))
theorem g121_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g121_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g121_nodes 2 (is302Free_fiber hS hm) g121_cert (by decide)
#print axioms g121_drop_ge_2

def g122_nodes : List Nat := [221, 390, 442, 510, 3315]
def g122_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 390 (.leaf [(221, 390, 510), (390, 442, 3315)]) (.leaf [(442, 510, 3315)]))
theorem g122_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g122_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g122_nodes 2 (is302Free_fiber hS hm) g122_cert (by decide)
#print axioms g122_drop_ge_2

def g123_nodes : List Nat := [264, 456, 528, 627, 3344]
def g123_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 456 (.leaf [(264, 456, 627), (456, 528, 3344)]) (.leaf [(528, 627, 3344)]))
theorem g123_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g123_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g123_nodes 2 (is302Free_fiber hS hm) g123_cert (by decide)
#print axioms g123_drop_ge_2

def g124_nodes : List Nat := [1008, 1400, 1575, 2800, 3600]
def g124_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 1008 (.leaf [(1008, 1400, 3600), (1008, 1575, 2800)]) (.leaf [(1575, 2800, 3600)]))
theorem g124_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g124_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g124_nodes 2 (is302Free_fiber hS hm) g124_cert (by decide)
#print axioms g124_drop_ge_2

def g125_nodes : List Nat := [1155, 1680, 1760, 3360, 3696]
def g125_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 1155 (.leaf [(1155, 1680, 3696), (1155, 1760, 3360)]) (.leaf [(1760, 3360, 3696)]))
theorem g125_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g125_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g125_nodes 2 (is302Free_fiber hS hm) g125_cert (by decide)
#print axioms g125_drop_ge_2

def g126_nodes : List Nat := [150, 156, 300, 325, 3900]
def g126_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 156 (.leaf [(150, 156, 3900), (156, 300, 325)]) (.leaf [(300, 325, 3900)]))
theorem g126_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g126_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g126_nodes 2 (is302Free_fiber hS hm) g126_cert (by decide)
#print axioms g126_drop_ge_2

def g127_nodes : List Nat := [741, 912, 1248, 1824, 3952]
def g127_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 741 (.leaf [(741, 912, 3952), (741, 1248, 1824)]) (.leaf [(1248, 1824, 3952)]))
theorem g127_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g127_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g127_nodes 2 (is302Free_fiber hS hm) g127_cert (by decide)
#print axioms g127_drop_ge_2

def g128_nodes : List Nat := [240, 255, 480, 544, 4080]
def g128_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 255 (.leaf [(240, 255, 4080), (255, 480, 544)]) (.leaf [(480, 544, 4080)]))
theorem g128_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g128_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g128_nodes 2 (is302Free_fiber hS hm) g128_cert (by decide)
#print axioms g128_drop_ge_2

def g129_nodes : List Nat := [759, 1122, 1518, 2346, 4301]
def g129_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 1122 (.leaf [(759, 1122, 2346), (1122, 1518, 4301)]) (.leaf [(1518, 2346, 4301)]))
theorem g129_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g129_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g129_nodes 2 (is302Free_fiber hS hm) g129_cert (by decide)
#print axioms g129_drop_ge_2

def g130_nodes : List Nat := [840, 1040, 1365, 2184, 4368]
def g130_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 840 (.leaf [(840, 1040, 4368), (840, 1365, 2184)]) (.leaf [(1040, 1365, 4368)]))
theorem g130_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g130_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g130_nodes 2 (is302Free_fiber hS hm) g130_cert (by decide)
#print axioms g130_drop_ge_2

def g131_nodes : List Nat := [1092, 1428, 1768, 2856, 4641]
def g131_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 1092 (.leaf [(1092, 1428, 4641), (1092, 1768, 2856)]) (.leaf [(1768, 2856, 4641)]))
theorem g131_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g131_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g131_nodes 2 (is302Free_fiber hS hm) g131_cert (by decide)
#print axioms g131_drop_ge_2

def g132_nodes : List Nat := [1386, 1925, 2475, 3150, 4950]
def g132_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 1386 (.leaf [(1386, 1925, 4950), (1386, 2475, 3150)]) (.leaf [(1925, 3150, 4950)]))
theorem g132_drop_ge_2 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    2 ≤ dropList S (g132_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g132_nodes 2 (is302Free_fiber hS hm) g132_cert (by decide)
#print axioms g132_drop_ge_2

def g133_nodes : List Nat := [2, 3, 4, 6, 12, 14, 21, 28, 42, 84]
def g133_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 12 (.branch 21 (.branch 28 (.contra 12 21 28) (.branch 3 (.leaf [(2, 3, 6), (3, 4, 12), (12, 14, 84)]) (.leaf [(4, 6, 12), (12, 14, 84)]))) (.branch 3 (.leaf [(2, 3, 6), (3, 4, 12), (12, 14, 84)]) (.leaf [(4, 6, 12), (12, 14, 84)]))) (.branch 21 (.leaf [(2, 3, 6), (14, 21, 42), (21, 28, 84)]) (.leaf [(2, 3, 6), (28, 42, 84)])))
theorem g133_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g133_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g133_nodes 4 (is302Free_fiber hS hm) g133_cert (by decide)
#print axioms g133_drop_ge_4

def g134_nodes : List Nat := [2, 3, 4, 6, 12, 18, 27, 36, 54, 108]
def g134_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 12 (.branch 36 (.branch 3 (.leaf [(2, 3, 6), (3, 4, 12), (12, 18, 36), (27, 36, 108)]) (.leaf [(4, 6, 12), (12, 18, 36), (27, 36, 108)])) (.branch 3 (.leaf [(2, 3, 6), (3, 4, 12), (18, 27, 54)]) (.leaf [(4, 6, 12), (18, 27, 54)]))) (.branch 27 (.leaf [(2, 3, 6), (18, 27, 54), (27, 36, 108)]) (.leaf [(2, 3, 6), (36, 54, 108)])))
theorem g134_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g134_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g134_nodes 4 (is302Free_fiber hS hm) g134_cert (by decide)
#print axioms g134_drop_ge_4

def g136_nodes : List Nat := [5, 6, 10, 14, 15, 21, 30, 35, 42, 210]
def g136_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 10 (.branch 14 (.leaf [(5, 6, 30), (10, 14, 35), (14, 15, 210), (14, 21, 42)]) (.branch 30 (.leaf [(5, 6, 30), (10, 15, 30), (30, 35, 210)]) (.leaf [(6, 10, 15), (35, 42, 210)]))) (.branch 210 (.leaf [(5, 6, 30), (14, 15, 210), (35, 42, 210)]) (.leaf [(5, 6, 30), (14, 21, 42)])))
theorem g136_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g136_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g136_nodes 4 (is302Free_fiber hS hm) g136_cert (by decide)
#print axioms g136_drop_ge_4

def g137_nodes : List Nat := [10, 14, 15, 21, 30, 35, 42, 70, 105, 210]
def g137_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 30 (.branch 42 (.branch 210 (.branch 14 (.leaf [(10, 14, 35), (14, 15, 210), (14, 21, 42), (30, 42, 105)]) (.leaf [(10, 15, 30), (21, 30, 70), (30, 35, 210)])) (.leaf [(10, 14, 35), (21, 30, 70), (30, 42, 105)])) (.branch 210 (.branch 10 (.leaf [(10, 14, 35), (10, 15, 30), (21, 30, 70)]) (.leaf [(14, 15, 210), (21, 30, 70)])) (.leaf [(10, 14, 35), (21, 30, 70)]))) (.branch 14 (.leaf [(10, 14, 35), (14, 15, 210), (14, 21, 42)]) (.branch 42 (.leaf [(35, 42, 210), (42, 70, 105)]) (.leaf [(70, 105, 210)]))))
theorem g137_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g137_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g137_nodes 4 (is302Free_fiber hS hm) g137_cert (by decide)
#print axioms g137_drop_ge_4

def g138_nodes : List Nat := [8, 12, 18, 24, 27, 36, 54, 72, 108, 216]
def g138_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 24 (.leaf [(8, 12, 24), (18, 24, 72), (24, 27, 216), (36, 54, 108)]) (.branch 36 (.leaf [(12, 18, 36), (27, 36, 108), (54, 72, 216)]) (.leaf [(18, 27, 54), (72, 108, 216)])))
theorem g138_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g138_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g138_nodes 4 (is302Free_fiber hS hm) g138_cert (by decide)
#print axioms g138_drop_ge_4

def g141_nodes : List Nat := [15, 18, 30, 45, 50, 75, 90, 150, 225, 450]
def g141_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 90 (.branch 30 (.leaf [(15, 18, 90), (30, 45, 90), (30, 50, 75), (90, 150, 225)]) (.leaf [(15, 18, 90), (45, 50, 450), (90, 150, 225)])) (.branch 50 (.branch 30 (.leaf [(18, 30, 45), (30, 50, 75), (150, 225, 450)]) (.leaf [(45, 50, 450), (50, 75, 150)])) (.leaf [(18, 30, 45), (150, 225, 450)])))
theorem g141_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g141_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g141_nodes 4 (is302Free_fiber hS hm) g141_cert (by decide)
#print axioms g141_drop_ge_4

def g142_nodes : List Nat := [18, 21, 24, 42, 56, 63, 72, 126, 168, 504]
def g142_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 126 (.branch 168 (.branch 24 (.branch 42 (.leaf [(18, 21, 126), (24, 42, 56), (42, 63, 126), (72, 126, 168)]) (.leaf [(18, 21, 126), (56, 63, 504), (72, 126, 168)])) (.leaf [(18, 21, 126), (42, 56, 168), (63, 72, 504)])) (.leaf [(18, 21, 126), (24, 42, 56), (63, 72, 504)])) (.branch 24 (.leaf [(18, 24, 72), (21, 24, 168), (24, 42, 56)]) (.leaf [(42, 56, 168), (63, 72, 504)])))
theorem g142_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g142_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g142_nodes 4 (is302Free_fiber hS hm) g142_cert (by decide)
#print axioms g142_drop_ge_4

def g144_nodes : List Nat := [24, 25, 30, 48, 80, 120, 150, 240, 400, 600]
def g144_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 120 (.branch 30 (.branch 80 (.branch 150 (.branch 240 (.contra 80 120 240) (.branch 24 (.contra 24 30 120) (.leaf [(25, 30, 150), (30, 48, 80)]))) (.leaf [(24, 25, 600), (30, 48, 80), (80, 120, 240)])) (.branch 150 (.branch 600 (.contra 120 150 600) (.leaf [(24, 30, 120), (25, 30, 150)])) (.branch 24 (.contra 24 30 120) (.leaf [(240, 400, 600)])))) (.leaf [(24, 25, 600), (48, 80, 120), (150, 240, 400)])) (.leaf [(24, 25, 600), (30, 48, 80), (150, 240, 400)]))
theorem g144_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g144_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g144_nodes 4 (is302Free_fiber hS hm) g144_cert (by decide)
#print axioms g144_drop_ge_4

def g147_nodes : List Nat := [25, 30, 50, 55, 66, 75, 150, 330, 550, 825]
def g147_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 30 (.leaf [(25, 30, 150), (30, 50, 75), (30, 55, 66), (330, 550, 825)]) (.branch 550 (.leaf [(50, 55, 550), (66, 75, 550), (330, 550, 825)]) (.leaf [(50, 75, 150), (55, 66, 330)])))
theorem g147_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g147_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g147_nodes 4 (is302Free_fiber hS hm) g147_cert (by decide)
#print axioms g147_drop_ge_4

def g149_nodes : List Nat := [55, 66, 90, 99, 110, 165, 198, 330, 495, 990]
def g149_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 110 (.branch 165 (.branch 198 (.branch 330 (.contra 110 165 330) (.leaf [(66, 99, 198), (90, 110, 495), (165, 198, 990)])) (.branch 330 (.contra 110 165 330) (.leaf [(66, 110, 165), (90, 99, 990)]))) (.branch 99 (.branch 330 (.leaf [(55, 66, 330), (90, 99, 990), (198, 330, 495)]) (.leaf [(66, 99, 198), (90, 99, 990)])) (.leaf [(55, 66, 330), (90, 110, 495)]))) (.branch 198 (.branch 330 (.leaf [(55, 66, 330), (90, 99, 990), (198, 330, 495)]) (.leaf [(66, 99, 198), (90, 165, 198)])) (.leaf [(55, 66, 330), (90, 99, 990)])))
theorem g149_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g149_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g149_nodes 4 (is302Free_fiber hS hm) g149_cert (by decide)
#print axioms g149_drop_ge_4

def g154_nodes : List Nat := [105, 110, 154, 165, 210, 231, 330, 385, 462, 2310]
def g154_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 2310 (.leaf [(105, 110, 2310), (154, 165, 2310), (210, 231, 2310), (330, 385, 2310)]) (.branch 110 (.branch 154 (.leaf [(105, 154, 330), (110, 154, 385), (110, 210, 231)]) (.leaf [(110, 165, 330), (110, 210, 231)])) (.leaf [(105, 154, 330), (210, 385, 462)])))
theorem g154_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g154_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g154_nodes 4 (is302Free_fiber hS hm) g154_cert (by decide)
#print axioms g154_drop_ge_4

def g155_nodes : List Nat := [117, 130, 180, 195, 234, 260, 390, 585, 1170, 2340]
def g155_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 195 (.branch 234 (.branch 390 (.branch 585 (.contra 234 390 585) (.branch 130 (.contra 130 195 390) (.leaf [(180, 195, 2340), (195, 234, 1170)]))) (.branch 180 (.leaf [(117, 130, 1170), (180, 195, 2340), (180, 260, 585)]) (.leaf [(117, 130, 1170), (234, 260, 2340)]))) (.branch 130 (.leaf [(117, 130, 1170), (130, 195, 390), (180, 195, 2340)]) (.leaf [(180, 195, 2340), (390, 585, 1170)]))) (.branch 585 (.leaf [(117, 130, 1170), (180, 260, 585), (234, 390, 585)]) (.leaf [(117, 130, 1170), (234, 260, 2340)])))
theorem g155_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g155_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g155_nodes 4 (is302Free_fiber hS hm) g155_cert (by decide)
#print axioms g155_drop_ge_4

def g156_nodes : List Nat := [252, 280, 315, 360, 441, 840, 1260, 1470, 1960, 2520]
def g156_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 360 (.branch 2520 (.leaf [(252, 280, 2520), (315, 360, 2520), (360, 441, 1960), (840, 1260, 2520)]) (.branch 252 (.leaf [(252, 315, 1260), (252, 360, 840), (360, 441, 1960)]) (.leaf [(280, 360, 1260), (360, 441, 1960)]))) (.branch 2520 (.branch 252 (.leaf [(252, 280, 2520), (252, 315, 1260), (840, 1470, 1960)]) (.leaf [(280, 315, 2520), (840, 1260, 2520)])) (.leaf [(252, 315, 1260), (840, 1470, 1960)])))
theorem g156_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g156_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g156_nodes 4 (is302Free_fiber hS hm) g156_cert (by decide)
#print axioms g156_drop_ge_4

def g157_nodes : List Nat := [208, 240, 312, 390, 507, 624, 1040, 1560, 1690, 2704]
def g157_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 624 (.branch 390 (.branch 1040 (.contra 390 624 1040) (.branch 208 (.leaf [(208, 240, 1560), (208, 312, 624), (390, 507, 1690)]) (.leaf [(240, 390, 624), (312, 390, 1560)]))) (.branch 1040 (.branch 208 (.leaf [(208, 240, 1560), (208, 312, 624), (507, 624, 2704)]) (.leaf [(240, 312, 1040), (507, 624, 2704)])) (.leaf [(208, 240, 1560), (507, 624, 2704)]))) (.branch 240 (.leaf [(208, 240, 1560), (240, 312, 1040), (390, 507, 1690)]) (.leaf [(312, 390, 1560), (1040, 1690, 2704)])))
theorem g157_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g157_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g157_nodes 4 (is302Free_fiber hS hm) g157_cert (by decide)
#print axioms g157_drop_ge_4

def g159_nodes : List Nat := [195, 364, 420, 455, 546, 780, 910, 1365, 1820, 2730]
def g159_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 420 (.branch 546 (.leaf [(195, 364, 420), (420, 546, 1820), (420, 780, 910), (455, 546, 2730)]) (.branch 364 (.leaf [(195, 364, 420), (364, 420, 2730), (364, 455, 1820)]) (.branch 780 (.leaf [(420, 780, 910), (780, 1365, 1820)]) (.leaf [(910, 1365, 2730)])))) (.branch 546 (.branch 1365 (.branch 1820 (.leaf [(364, 455, 1820), (546, 780, 1820), (546, 910, 1365)]) (.leaf [(455, 546, 2730), (546, 910, 1365)])) (.branch 455 (.leaf [(364, 455, 1820), (455, 546, 2730)]) (.leaf [(546, 780, 1820)]))) (.leaf [(364, 455, 1820), (910, 1365, 2730)])))
theorem g159_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g159_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g159_nodes 4 (is302Free_fiber hS hm) g159_cert (by decide)
#print axioms g159_drop_ge_4

def g160_nodes : List Nat := [325, 390, 450, 585, 1170, 1280, 1950, 2304, 2880, 2925]
def g160_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 390 (.leaf [(325, 390, 1950), (390, 450, 2925), (390, 585, 1170), (1280, 2304, 2880)]) (.branch 450 (.leaf [(325, 450, 1170), (450, 585, 1950), (1280, 2304, 2880)]) (.leaf [(1170, 1950, 2925), (1280, 2304, 2880)])))
theorem g160_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g160_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g160_nodes 4 (is302Free_fiber hS hm) g160_cert (by decide)
#print axioms g160_drop_ge_4

def g161_nodes : List Nat := [280, 420, 455, 520, 728, 840, 910, 1365, 2184, 3640]
def g161_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 520 (.branch 840 (.branch 1365 (.contra 520 840 1365) (.branch 280 (.branch 420 (.contra 280 420 840) (.branch 455 (.leaf [(280, 455, 728), (455, 520, 3640)]) (.leaf [(728, 910, 3640)]))) (.leaf [(420, 520, 2184), (455, 520, 3640)]))) (.branch 3640 (.branch 455 (.contra 455 520 3640) (.leaf [(420, 520, 2184), (728, 910, 3640)])) (.leaf [(280, 455, 728), (420, 520, 2184)]))) (.branch 280 (.leaf [(280, 420, 840), (280, 455, 728), (1365, 2184, 3640)]) (.leaf [(728, 910, 3640), (840, 1365, 2184)])))
theorem g161_drop_ge_4 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    4 ≤ dropList S (g161_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g161_nodes 4 (is302Free_fiber hS hm) g161_cert (by decide)
#print axioms g161_drop_ge_4

def g163_nodes : List Nat := [8, 10, 12, 15, 16, 20, 30, 40, 60, 80, 96, 120, 168, 224, 240]
def g163_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 60 (.branch 15 (.branch 20 (.contra 15 20 60) (.branch 10 (.leaf [(8, 10, 40), (10, 12, 60), (10, 15, 30), (15, 16, 240), (96, 168, 224)]) (.leaf [(12, 15, 60), (15, 16, 240), (30, 40, 120), (96, 168, 224)]))) (.branch 20 (.branch 30 (.contra 20 30 60) (.branch 80 (.leaf [(8, 10, 40), (16, 20, 80), (60, 80, 240), (96, 168, 224)]) (.branch 10 (.leaf [(8, 10, 40), (10, 12, 60), (96, 168, 224)]) (.leaf [(40, 60, 120), (96, 168, 224)])))) (.branch 40 (.leaf [(8, 10, 40), (30, 40, 120), (60, 80, 240), (96, 168, 224)]) (.leaf [(10, 12, 60), (60, 80, 240), (96, 168, 224)])))) (.branch 30 (.branch 10 (.leaf [(8, 10, 40), (10, 15, 30), (12, 20, 30), (80, 120, 240), (96, 168, 224)]) (.leaf [(12, 20, 30), (15, 16, 240), (30, 40, 120), (96, 168, 224)])) (.branch 16 (.leaf [(8, 10, 40), (15, 16, 240), (16, 20, 80), (96, 168, 224)]) (.leaf [(8, 10, 40), (80, 120, 240), (96, 168, 224)]))))
theorem g163_drop_ge_6 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    6 ≤ dropList S (g163_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g163_nodes 6 (is302Free_fiber hS hm) g163_cert (by decide)
#print axioms g163_drop_ge_6

def g165_nodes : List Nat := [2, 3, 4, 6, 12, 18, 22, 33, 36, 44, 66, 99, 132, 198, 396]
def g165_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 132 (.branch 12 (.branch 33 (.branch 36 (.branch 44 (.contra 33 44 132) (.branch 99 (.branch 396 (.contra 33 36 396) (.branch 3 (.leaf [(2, 3, 6), (3, 4, 12), (12, 18, 36), (22, 33, 66)]) (.leaf [(4, 6, 12), (12, 18, 36), (22, 33, 66)]))) (.leaf [(2, 3, 6), (12, 18, 36), (22, 33, 66), (33, 36, 396)]))) (.branch 66 (.branch 99 (.leaf [(2, 3, 6), (18, 22, 99), (33, 44, 132), (66, 99, 198), (99, 132, 396)]) (.leaf [(2, 3, 6), (22, 33, 66), (33, 44, 132), (132, 198, 396)])) (.leaf [(2, 3, 6), (18, 22, 99), (33, 44, 132), (132, 198, 396)]))) (.branch 99 (.branch 198 (.branch 3 (.leaf [(2, 3, 6), (3, 4, 12), (12, 18, 36), (44, 66, 132), (99, 132, 396)]) (.leaf [(4, 6, 12), (12, 18, 36), (44, 66, 132), (99, 132, 396)])) (.leaf [(2, 3, 6), (12, 18, 36), (44, 66, 132), (99, 132, 396)])) (.leaf [(2, 3, 6), (12, 18, 36), (44, 66, 132), (132, 198, 396)]))) (.branch 33 (.branch 44 (.contra 33 44 132) (.branch 99 (.leaf [(2, 3, 6), (18, 22, 99), (33, 36, 396), (66, 99, 198)]) (.leaf [(2, 3, 6), (22, 33, 66), (33, 36, 396)]))) (.branch 99 (.leaf [(2, 3, 6), (18, 22, 99), (36, 44, 198), (99, 132, 396)]) (.branch 44 (.leaf [(2, 3, 6), (36, 44, 198), (44, 66, 132)]) (.leaf [(2, 3, 6), (132, 198, 396)]))))) (.branch 12 (.branch 36 (.branch 3 (.leaf [(2, 3, 6), (3, 4, 12), (12, 18, 36), (22, 33, 66), (36, 44, 198)]) (.leaf [(4, 6, 12), (12, 18, 36), (22, 33, 66), (36, 44, 198)])) (.branch 3 (.branch 4 (.contra 3 4 12) (.branch 22 (.leaf [(2, 3, 6), (18, 22, 99), (22, 33, 66)]) (.leaf [(2, 3, 6), (66, 99, 198)]))) (.branch 22 (.leaf [(4, 6, 12), (18, 22, 99), (22, 33, 66)]) (.leaf [(4, 6, 12), (66, 99, 198)])))) (.branch 22 (.leaf [(2, 3, 6), (18, 22, 99), (22, 33, 66), (36, 44, 198)]) (.leaf [(2, 3, 6), (33, 36, 396), (66, 99, 198)]))))
theorem g165_drop_ge_6 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    6 ≤ dropList S (g165_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g165_nodes 6 (is302Free_fiber hS hm) g165_cert (by decide)
#print axioms g165_drop_ge_6

def g166_nodes : List Nat := [14, 21, 25, 30, 42, 50, 70, 75, 105, 150, 175, 210, 350, 525, 1050]
def g166_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 70 (.branch 150 (.branch 30 (.branch 105 (.leaf [(14, 21, 42), (25, 30, 150), (30, 50, 75), (70, 105, 210), (105, 150, 350), (150, 175, 1050)]) (.leaf [(14, 21, 42), (25, 30, 150), (30, 50, 75), (150, 175, 1050), (150, 210, 525)])) (.branch 210 (.leaf [(14, 21, 42), (50, 70, 175), (70, 75, 1050), (70, 105, 210), (150, 210, 525)]) (.leaf [(14, 21, 42), (50, 70, 175), (70, 75, 1050), (105, 150, 350)]))) (.branch 30 (.branch 42 (.branch 105 (.contra 30 42 105) (.branch 1050 (.leaf [(14, 21, 42), (30, 50, 75), (175, 210, 1050), (350, 525, 1050)]) (.leaf [(14, 21, 42), (30, 50, 75), (210, 350, 525)]))) (.leaf [(21, 30, 70), (30, 50, 75), (70, 105, 210), (350, 525, 1050)])) (.leaf [(14, 21, 42), (50, 70, 175), (70, 75, 1050), (70, 105, 210)]))) (.branch 150 (.leaf [(14, 21, 42), (25, 30, 150), (50, 75, 150), (105, 150, 350), (150, 175, 1050)]) (.branch 30 (.branch 42 (.leaf [(14, 21, 42), (30, 42, 105), (30, 50, 75), (175, 210, 1050)]) (.branch 210 (.leaf [(30, 50, 75), (175, 210, 1050), (210, 350, 525)]) (.leaf [(30, 50, 75), (350, 525, 1050)]))) (.branch 210 (.leaf [(14, 21, 42), (175, 210, 1050), (210, 350, 525)]) (.leaf [(14, 21, 42), (350, 525, 1050)])))))
theorem g166_drop_ge_6 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    6 ≤ dropList S (g166_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g166_nodes 6 (is302Free_fiber hS hm) g166_cert (by decide)
#print axioms g166_drop_ge_6

def g169_nodes : List Nat := [280, 315, 320, 360, 420, 540, 756, 840, 945, 1260, 1344, 1512, 1890, 2240, 2520]
def g169_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 420 (.branch 540 (.branch 840 (.branch 1260 (.branch 2520 (.contra 840 1260 2520) (.leaf [(280, 320, 2240), (315, 420, 1260), (420, 540, 1890), (420, 756, 945), (540, 840, 1512)])) (.leaf [(280, 315, 2520), (320, 420, 1344), (420, 540, 1890), (420, 756, 945), (540, 840, 1512)])) (.branch 315 (.leaf [(280, 315, 2520), (315, 420, 1260), (315, 540, 756), (320, 420, 1344), (420, 540, 1890)]) (.leaf [(280, 320, 2240), (360, 420, 2520), (420, 540, 1890), (420, 756, 945)]))) (.branch 2520 (.leaf [(280, 315, 2520), (320, 420, 1344), (360, 420, 2520), (420, 756, 945), (840, 1260, 2520)]) (.leaf [(280, 320, 2240), (315, 420, 1260), (420, 756, 945), (840, 1512, 1890)]))) (.branch 540 (.branch 840 (.leaf [(280, 315, 2520), (540, 756, 1890), (540, 840, 1512), (540, 945, 1260), (840, 1344, 2240)]) (.branch 280 (.leaf [(280, 315, 2520), (280, 320, 2240), (280, 360, 1260), (540, 756, 1890)]) (.leaf [(315, 360, 2520), (540, 756, 1890), (540, 945, 1260)]))) (.branch 2520 (.leaf [(280, 315, 2520), (756, 1260, 1890), (840, 1344, 2240), (945, 1512, 2520)]) (.branch 280 (.leaf [(280, 320, 2240), (280, 360, 1260), (840, 1512, 1890)]) (.leaf [(756, 1260, 1890), (840, 1344, 2240)])))))
theorem g169_drop_ge_6 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    6 ≤ dropList S (g169_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g169_nodes 6 (is302Free_fiber hS hm) g169_cert (by decide)
#print axioms g169_drop_ge_6

def g171_nodes : List Nat := [285, 380, 418, 456, 660, 760, 836, 1000, 1140, 1250, 1320, 2280, 3135, 4180, 5000]
def g171_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 1140 (.branch 2280 (.branch 380 (.leaf [(285, 380, 1140), (380, 418, 4180), (380, 456, 2280), (660, 836, 3135), (760, 1140, 2280), (1000, 1250, 5000)]) (.branch 760 (.contra 760 1140 2280) (.branch 836 (.leaf [(418, 660, 1140), (836, 1140, 3135), (836, 1320, 2280), (1000, 1250, 5000)]) (.leaf [(418, 660, 1140), (1000, 1250, 5000), (1320, 2280, 3135)])))) (.leaf [(285, 380, 1140), (418, 660, 1140), (456, 760, 1140), (836, 1140, 3135), (1000, 1250, 5000)])) (.branch 2280 (.branch 380 (.branch 456 (.contra 380 456 2280) (.branch 836 (.leaf [(380, 418, 4180), (660, 836, 3135), (836, 1320, 2280), (1000, 1250, 5000)]) (.leaf [(380, 418, 4180), (1000, 1250, 5000), (1320, 2280, 3135)]))) (.branch 836 (.leaf [(285, 456, 760), (660, 836, 3135), (836, 1320, 2280), (1000, 1250, 5000)]) (.leaf [(285, 456, 760), (1000, 1250, 5000), (1320, 2280, 3135)]))) (.leaf [(285, 456, 760), (380, 418, 4180), (660, 836, 3135), (1000, 1250, 5000)])))
theorem g171_drop_ge_6 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    6 ≤ dropList S (g171_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g171_nodes 6 (is302Free_fiber hS hm) g171_cert (by decide)
#print axioms g171_drop_ge_6

def g174_nodes : List Nat := [3, 4, 5, 12, 16, 20, 40, 48, 50, 60, 75, 80, 100, 120, 150, 200, 300, 400, 600, 1200]
def g174_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 300 (.branch 120 (.branch 75 (.branch 100 (.contra 75 100 300) (.branch 200 (.contra 75 120 200) (.branch 1200 (.leaf [(3, 4, 12), (16, 20, 80), (40, 60, 120), (48, 50, 1200), (120, 150, 600), (300, 400, 1200)]) (.branch 60 (.contra 60 75 300) (.branch 4 (.leaf [(3, 4, 12), (4, 5, 20), (48, 80, 120), (50, 75, 150)]) (.branch 16 (.leaf [(12, 16, 48), (16, 20, 80), (50, 75, 150)]) (.leaf [(48, 80, 120), (50, 75, 150)]))))))) (.branch 600 (.branch 100 (.contra 100 120 600) (.branch 200 (.contra 120 200 300) (.leaf [(3, 4, 12), (16, 20, 80), (40, 60, 120), (48, 50, 1200), (120, 150, 600)]))) (.branch 48 (.branch 50 (.leaf [(3, 4, 12), (16, 20, 80), (40, 50, 200), (48, 50, 1200), (50, 60, 300), (100, 150, 300)]) (.leaf [(3, 4, 12), (16, 20, 80), (40, 60, 120), (100, 150, 300), (120, 200, 300)])) (.leaf [(3, 4, 12), (16, 20, 80), (40, 50, 200), (60, 100, 150), (300, 400, 1200)])))) (.branch 50 (.branch 75 (.leaf [(3, 4, 12), (16, 20, 80), (40, 50, 200), (48, 50, 1200), (50, 60, 300), (50, 75, 150), (75, 100, 300)]) (.leaf [(3, 4, 12), (16, 20, 80), (40, 50, 200), (48, 50, 1200), (50, 60, 300), (100, 150, 300)])) (.leaf [(3, 4, 12), (16, 20, 80), (60, 75, 300), (100, 150, 300), (200, 300, 600), (300, 400, 1200)]))) (.branch 120 (.branch 80 (.branch 150 (.leaf [(3, 4, 12), (16, 20, 80), (40, 50, 200), (48, 80, 120), (60, 100, 150), (75, 80, 1200), (120, 150, 600)]) (.leaf [(3, 4, 12), (16, 20, 80), (40, 50, 200), (48, 80, 120), (75, 80, 1200), (80, 100, 400)])) (.branch 150 (.branch 600 (.contra 120 150 600) (.branch 50 (.leaf [(3, 4, 12), (40, 50, 200), (48, 50, 1200), (50, 75, 150), (60, 100, 150)]) (.branch 4 (.leaf [(3, 4, 12), (4, 5, 20), (40, 60, 120), (75, 120, 200)]) (.leaf [(12, 16, 48), (40, 60, 120), (75, 120, 200)])))) (.branch 4 (.branch 12 (.leaf [(3, 4, 12), (4, 5, 20), (12, 16, 48), (40, 50, 200), (100, 120, 600)]) (.branch 40 (.leaf [(4, 5, 20), (40, 50, 200), (40, 60, 120), (100, 120, 600)]) (.leaf [(4, 5, 20), (48, 50, 1200), (75, 120, 200)]))) (.branch 40 (.leaf [(12, 16, 48), (40, 50, 200), (40, 60, 120), (100, 120, 600)]) (.leaf [(12, 16, 48), (75, 120, 200), (100, 120, 600)]))))) (.branch 50 (.branch 80 (.leaf [(3, 4, 12), (16, 20, 80), (40, 50, 200), (48, 50, 1200), (50, 75, 150), (80, 100, 400)]) (.branch 150 (.leaf [(3, 4, 12), (40, 50, 200), (48, 50, 1200), (50, 75, 150), (60, 100, 150)]) (.branch 4 (.leaf [(3, 4, 12), (4, 5, 20), (40, 50, 200), (48, 50, 1200)]) (.leaf [(12, 16, 48), (40, 50, 200), (400, 600, 1200)])))) (.branch 80 (.branch 4 (.branch 12 (.leaf [(3, 4, 12), (4, 5, 20), (12, 16, 48), (60, 100, 150), (75, 80, 1200)]) (.branch 20 (.leaf [(4, 5, 20), (16, 20, 80), (60, 100, 150), (75, 80, 1200)]) (.branch 100 (.leaf [(60, 100, 150), (75, 80, 1200), (80, 100, 400)]) (.leaf [(75, 80, 1200), (150, 200, 600)])))) (.branch 16 (.leaf [(12, 16, 48), (16, 20, 80), (60, 100, 150), (75, 80, 1200)]) (.branch 100 (.leaf [(60, 100, 150), (75, 80, 1200), (80, 100, 400)]) (.leaf [(75, 80, 1200), (150, 200, 600)])))) (.branch 4 (.leaf [(3, 4, 12), (4, 5, 20), (60, 100, 150), (400, 600, 1200)]) (.leaf [(12, 16, 48), (60, 100, 150), (400, 600, 1200)]))))))
theorem g174_drop_ge_8 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    8 ≤ dropList S (g174_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g174_nodes 8 (is302Free_fiber hS hm) g174_cert (by decide)
#print axioms g174_drop_ge_8

def g175_nodes : List Nat := [26, 30, 44, 45, 55, 60, 66, 90, 99, 110, 165, 180, 195, 198, 220, 330, 495, 990, 1716, 1980]
def g175_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 165 (.branch 180 (.branch 198 (.branch 90 (.contra 90 165 198) (.branch 220 (.branch 66 (.branch 330 (.leaf [(26, 30, 195), (44, 45, 1980), (55, 66, 330), (66, 99, 198), (66, 110, 165), (165, 198, 990), (198, 330, 495)]) (.branch 1980 (.contra 165 180 1980) (.leaf [(26, 30, 195), (44, 55, 220), (45, 60, 180), (66, 99, 198), (66, 110, 165)]))) (.branch 990 (.contra 165 198 990) (.branch 1980 (.contra 165 180 1980) (.leaf [(26, 30, 195), (44, 55, 220), (45, 60, 180), (99, 180, 220)])))) (.branch 66 (.leaf [(26, 30, 195), (44, 45, 1980), (55, 66, 330), (66, 99, 198), (66, 110, 165), (165, 198, 990)]) (.branch 330 (.branch 990 (.contra 165 198 990) (.leaf [(26, 30, 195), (44, 45, 1980), (110, 165, 330), (198, 330, 495)])) (.branch 1980 (.contra 165 180 1980) (.leaf [(26, 30, 195), (44, 60, 165), (99, 110, 990)])))))) (.branch 90 (.branch 110 (.branch 220 (.branch 990 (.contra 180 220 990) (.leaf [(26, 30, 195), (44, 45, 1980), (55, 66, 330), (60, 90, 180), (90, 110, 495), (99, 180, 220)])) (.leaf [(26, 30, 195), (44, 45, 1980), (55, 66, 330), (60, 90, 180), (90, 99, 990), (90, 110, 495)])) (.branch 220 (.branch 30 (.leaf [(26, 30, 195), (30, 45, 90), (30, 55, 66), (44, 60, 165), (90, 99, 990), (165, 180, 1980)]) (.leaf [(44, 45, 1980), (55, 66, 330), (60, 90, 180), (90, 99, 990), (195, 220, 1716)])) (.leaf [(26, 30, 195), (44, 45, 1980), (55, 66, 330), (60, 90, 180), (90, 99, 990)]))) (.branch 220 (.branch 44 (.leaf [(26, 30, 195), (44, 45, 1980), (44, 55, 220), (44, 60, 165), (66, 110, 165), (99, 180, 220)]) (.leaf [(26, 30, 195), (45, 60, 180), (55, 66, 330), (99, 110, 990), (165, 180, 1980)])) (.branch 66 (.branch 110 (.contra 66 110 165) (.branch 30 (.leaf [(26, 30, 195), (30, 55, 66), (44, 45, 1980), (330, 495, 990)]) (.branch 44 (.leaf [(44, 45, 1980), (44, 60, 165), (55, 66, 330)]) (.leaf [(45, 60, 180), (55, 66, 330)])))) (.branch 44 (.leaf [(26, 30, 195), (44, 45, 1980), (44, 60, 165), (99, 110, 990)]) (.leaf [(26, 30, 195), (45, 60, 180), (99, 110, 990)])))))) (.branch 198 (.branch 66 (.leaf [(26, 30, 195), (44, 45, 1980), (55, 66, 330), (66, 99, 198), (66, 110, 165), (90, 165, 198), (165, 198, 990)]) (.branch 90 (.contra 90 165 198) (.branch 44 (.leaf [(26, 30, 195), (44, 45, 1980), (44, 55, 220), (44, 60, 165), (99, 110, 990)]) (.leaf [(26, 30, 195), (99, 110, 990), (198, 220, 1980), (198, 330, 495)])))) (.branch 110 (.branch 30 (.leaf [(26, 30, 195), (30, 45, 90), (30, 55, 66), (44, 60, 165), (99, 110, 990), (110, 165, 330)]) (.branch 44 (.leaf [(44, 45, 1980), (44, 55, 220), (44, 60, 165), (66, 110, 165), (90, 99, 990)]) (.branch 330 (.contra 110 165 330) (.leaf [(66, 110, 165), (90, 99, 990), (195, 220, 1716)])))) (.branch 30 (.leaf [(26, 30, 195), (30, 45, 90), (30, 55, 66), (44, 60, 165), (330, 495, 990)]) (.leaf [(44, 45, 1980), (55, 66, 330), (90, 99, 990), (195, 220, 1716)]))))) (.branch 180 (.branch 220 (.branch 90 (.branch 99 (.contra 99 180 220) (.leaf [(26, 30, 195), (44, 45, 1980), (55, 66, 330), (60, 90, 180), (90, 110, 495), (180, 220, 990)])) (.branch 198 (.branch 55 (.branch 66 (.branch 99 (.contra 66 99 198) (.branch 330 (.contra 55 66 330) (.branch 1980 (.contra 180 198 1980) (.leaf [(26, 30, 195), (44, 55, 220), (45, 60, 180)])))) (.branch 990 (.contra 180 220 990) (.leaf [(26, 30, 195), (44, 45, 1980), (99, 180, 220), (198, 330, 495)]))) (.leaf [(26, 30, 195), (44, 45, 1980), (66, 99, 198), (180, 220, 990), (198, 330, 495)])) (.branch 55 (.branch 990 (.contra 180 220 990) (.leaf [(26, 30, 195), (44, 45, 1980), (55, 66, 330), (99, 180, 220)])) (.branch 990 (.contra 180 220 990) (.leaf [(26, 30, 195), (44, 45, 1980), (99, 180, 220)]))))) (.branch 90 (.leaf [(26, 30, 195), (44, 45, 1980), (55, 66, 330), (60, 90, 180), (90, 99, 990), (90, 110, 495)]) (.branch 66 (.branch 198 (.branch 330 (.leaf [(26, 30, 195), (44, 45, 1980), (55, 66, 330), (66, 99, 198), (198, 330, 495)]) (.branch 30 (.leaf [(26, 30, 195), (30, 55, 66), (44, 45, 1980), (66, 99, 198)]) (.branch 45 (.leaf [(44, 45, 1980), (45, 60, 180), (66, 99, 198)]) (.leaf [(66, 99, 198), (180, 198, 1980)])))) (.leaf [(26, 30, 195), (44, 45, 1980), (55, 66, 330), (99, 110, 990)])) (.leaf [(26, 30, 195), (44, 45, 1980), (99, 110, 990), (198, 330, 495)])))) (.branch 30 (.branch 55 (.leaf [(26, 30, 195), (30, 45, 90), (30, 55, 66), (44, 55, 220), (99, 110, 990), (198, 330, 495)]) (.branch 90 (.branch 99 (.leaf [(26, 30, 195), (30, 45, 90), (66, 99, 198), (90, 99, 990), (90, 110, 495)]) (.leaf [(26, 30, 195), (30, 45, 90), (90, 110, 495), (198, 220, 1980)])) (.leaf [(26, 30, 195), (44, 45, 1980), (66, 99, 198), (330, 495, 990)]))) (.branch 99 (.branch 198 (.branch 220 (.branch 330 (.leaf [(44, 45, 1980), (55, 66, 330), (90, 99, 990), (195, 220, 1716), (198, 330, 495)]) (.leaf [(44, 45, 1980), (66, 99, 198), (90, 99, 990), (195, 220, 1716)])) (.branch 330 (.leaf [(44, 45, 1980), (55, 66, 330), (90, 99, 990), (198, 330, 495)]) (.leaf [(44, 45, 1980), (66, 99, 198), (90, 99, 990)]))) (.leaf [(44, 45, 1980), (55, 66, 330), (90, 99, 990), (195, 220, 1716)])) (.leaf [(44, 45, 1980), (55, 66, 330), (90, 110, 495), (195, 220, 1716)])))))
theorem g175_drop_ge_8 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    8 ≤ dropList S (g175_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g175_nodes 8 (is302Free_fiber hS hm) g175_cert (by decide)
#print axioms g175_drop_ge_8

def g176_nodes : List Nat := [12, 14, 18, 21, 27, 28, 36, 42, 54, 63, 81, 84, 108, 162, 189, 252, 324, 756, 1134, 2268]
def g176_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 84 (.branch 36 (.branch 108 (.branch 252 (.leaf [(12, 14, 84), (18, 27, 54), (21, 28, 84), (36, 42, 252), (36, 63, 84), (81, 84, 2268), (108, 162, 324), (108, 189, 252)]) (.branch 28 (.leaf [(12, 14, 84), (18, 27, 54), (21, 28, 84), (28, 42, 84), (36, 63, 84), (81, 84, 2268), (108, 162, 324)]) (.branch 54 (.contra 36 54 108) (.leaf [(12, 14, 84), (27, 36, 108), (36, 63, 84), (81, 84, 2268), (108, 162, 324)])))) (.leaf [(12, 14, 84), (18, 27, 54), (21, 28, 84), (36, 42, 252), (36, 63, 84), (81, 84, 2268), (162, 189, 1134)])) (.branch 28 (.leaf [(12, 14, 84), (18, 27, 54), (21, 28, 84), (28, 42, 84), (63, 84, 252), (81, 84, 2268), (108, 162, 324)]) (.branch 189 (.branch 252 (.leaf [(12, 14, 84), (18, 27, 54), (63, 84, 252), (81, 84, 2268), (108, 162, 324), (189, 252, 756)]) (.branch 14 (.leaf [(12, 14, 84), (14, 18, 63), (14, 21, 42), (54, 81, 162), (756, 1134, 2268)]) (.branch 54 (.leaf [(18, 27, 54), (42, 54, 189), (54, 81, 162), (756, 1134, 2268)]) (.branch 81 (.leaf [(81, 84, 2268), (81, 108, 324), (162, 189, 1134)]) (.leaf [(108, 162, 324), (756, 1134, 2268)]))))) (.leaf [(12, 14, 84), (18, 27, 54), (63, 84, 252), (81, 84, 2268), (108, 162, 324)])))) (.branch 108 (.branch 36 (.branch 54 (.contra 36 54 108) (.branch 252 (.branch 189 (.contra 108 189 252) (.branch 324 (.leaf [(12, 18, 36), (14, 21, 42), (27, 28, 756), (81, 108, 324), (108, 162, 324)]) (.branch 12 (.leaf [(12, 18, 36), (12, 21, 28), (27, 36, 108), (36, 42, 252)]) (.leaf [(14, 18, 63), (27, 28, 756), (36, 42, 252)])))) (.leaf [(12, 18, 36), (14, 21, 42), (27, 28, 756), (81, 108, 324), (162, 189, 1134)]))) (.branch 189 (.leaf [(12, 21, 28), (14, 18, 63), (42, 54, 189), (81, 108, 324), (108, 189, 252), (162, 189, 1134)]) (.branch 324 (.branch 14 (.branch 18 (.leaf [(12, 21, 28), (14, 18, 63), (18, 27, 54), (81, 108, 324), (108, 162, 324)]) (.branch 21 (.leaf [(12, 21, 28), (14, 21, 42), (54, 81, 162), (252, 324, 1134)]) (.leaf [(27, 28, 756), (54, 81, 162), (252, 324, 1134)]))) (.leaf [(12, 21, 28), (18, 27, 54), (81, 108, 324), (108, 162, 324)])) (.leaf [(12, 21, 28), (14, 18, 63), (54, 81, 162), (756, 1134, 2268)])))) (.branch 18 (.branch 42 (.branch 54 (.leaf [(12, 18, 36), (14, 18, 63), (18, 27, 54), (42, 54, 189), (54, 81, 162), (252, 324, 1134)]) (.branch 252 (.branch 756 (.branch 1134 (.leaf [(12, 18, 36), (14, 18, 63), (27, 28, 756), (162, 189, 1134), (252, 324, 1134)]) (.leaf [(12, 18, 36), (14, 18, 63), (27, 28, 756), (189, 252, 756)])) (.branch 12 (.leaf [(12, 18, 36), (12, 21, 28), (14, 18, 63), (162, 189, 1134)]) (.leaf [(14, 18, 63), (36, 42, 252), (162, 189, 1134)]))) (.leaf [(12, 18, 36), (14, 18, 63), (27, 28, 756), (162, 189, 1134)]))) (.branch 756 (.branch 1134 (.leaf [(12, 18, 36), (14, 18, 63), (18, 27, 54), (162, 189, 1134), (252, 324, 1134)]) (.leaf [(12, 18, 36), (14, 18, 63), (18, 27, 54), (189, 252, 756)])) (.leaf [(12, 18, 36), (14, 18, 63), (18, 27, 54), (162, 189, 1134)]))) (.branch 42 (.branch 189 (.branch 252 (.leaf [(12, 21, 28), (36, 42, 252), (42, 54, 189), (162, 189, 1134), (189, 252, 756)]) (.branch 21 (.leaf [(12, 21, 28), (14, 21, 42), (42, 54, 189), (162, 189, 1134)]) (.leaf [(27, 28, 756), (42, 54, 189), (162, 189, 1134)]))) (.leaf [(12, 21, 28), (36, 42, 252), (54, 81, 162), (756, 1134, 2268)])) (.branch 756 (.leaf [(12, 21, 28), (54, 81, 162), (189, 252, 756), (756, 1134, 2268)]) (.leaf [(12, 21, 28), (54, 81, 162), (252, 324, 1134)]))))))
theorem g176_drop_ge_8 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    8 ≤ dropList S (g176_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g176_nodes 8 (is302Free_fiber hS hm) g176_cert (by decide)
#print axioms g176_drop_ge_8

def g177_nodes : List Nat := [35, 42, 45, 54, 63, 70, 90, 105, 126, 135, 189, 210, 270, 315, 378, 630, 945, 1470, 1890, 2646]
def g177_cert : BnBCert (List (Nat × Nat × Nat)) :=
  (.branch 210 (.branch 630 (.branch 126 (.leaf [(35, 42, 210), (45, 54, 270), (63, 70, 630), (90, 105, 630), (126, 135, 1890), (126, 189, 378), (126, 210, 315), (945, 1470, 2646)]) (.leaf [(35, 42, 210), (45, 54, 270), (63, 70, 630), (90, 105, 630), (135, 210, 378), (189, 210, 1890), (210, 315, 630)])) (.branch 126 (.leaf [(35, 42, 210), (45, 54, 270), (63, 90, 210), (70, 105, 210), (126, 135, 1890), (126, 189, 378), (126, 210, 315)]) (.leaf [(35, 42, 210), (45, 54, 270), (63, 90, 210), (70, 105, 210), (135, 210, 378), (189, 210, 1890)]))) (.branch 630 (.branch 126 (.leaf [(42, 45, 630), (54, 63, 378), (70, 90, 315), (105, 126, 630), (126, 135, 1890), (189, 270, 630), (945, 1470, 2646)]) (.branch 270 (.branch 54 (.leaf [(42, 45, 630), (54, 63, 378), (54, 90, 135), (189, 270, 630), (270, 315, 1890), (945, 1470, 2646)]) (.leaf [(42, 45, 630), (63, 70, 630), (90, 105, 630), (189, 270, 630), (270, 315, 1890)])) (.branch 42 (.leaf [(42, 45, 630), (42, 54, 189), (42, 70, 105), (315, 378, 1890), (945, 1470, 2646)]) (.branch 90 (.leaf [(54, 63, 378), (70, 90, 315), (90, 105, 630), (630, 945, 1890)]) (.branch 378 (.leaf [(54, 63, 378), (315, 378, 1890), (378, 630, 945)]) (.leaf [(63, 70, 630), (630, 945, 1890)])))))) (.branch 126 (.branch 54 (.branch 90 (.leaf [(42, 54, 189), (45, 54, 270), (54, 63, 378), (54, 90, 135), (70, 90, 315), (945, 1470, 2646)]) (.leaf [(42, 54, 189), (45, 54, 270), (54, 63, 378), (126, 135, 1890), (945, 1470, 2646)])) (.leaf [(42, 63, 126), (45, 70, 126), (90, 126, 315), (126, 135, 1890), (126, 189, 378)])) (.branch 54 (.leaf [(42, 54, 189), (45, 54, 270), (54, 63, 378), (54, 90, 135), (945, 1470, 2646)]) (.leaf [(42, 70, 105), (90, 135, 270), (315, 378, 1890), (945, 1470, 2646)])))))
theorem g177_drop_ge_8 (S : Nat → Bool) (hS : Is302Free S) (m : Nat) (hm : 0 < m) :
    8 ≤ dropList S (g177_nodes.map (fun d => d * m)) := by
  rw [dropList_map_mul]
  exact bnb_drop_sound g177_nodes 8 (is302Free_fiber hS hm) g177_cert (by decide)
#print axioms g177_drop_ge_8

end UNAErdos302StageCGadgets
