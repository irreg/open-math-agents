import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` red, the next red cell at `111` and all cells strictly between blue,
has two red cells `217 - 2d`, `217 - d`. Further cells are fixed: `134` blue, `104` blue, `124` blue, `144` blue, `154` red.  We add a red cell `217` and refute the resulting
colouring of `{0, ..., 217}` by a branching certificate.

The checker (lane-parallel unit propagation on `Nat` bitmasks, `step` / `advance` /
`splitLanes` / `reject3`, with its soundness proof and the bridge lemma `closed_to`) is copied
unchanged from the merged proof of the sibling step `Green14.W_3_15.R1.H1.R1.H2.R1.H3.R1.H2`.
The certificate below is new: it was found by a look-ahead search that runs a port of the
checker to decide which states the kernel pipeline already refutes.
-/

namespace OMA.W315FirstRed

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3
lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    let off0 := Nat.shiftLeft 512 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 512 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 512 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 218) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 512 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 512 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 512 (g + 2)))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (512 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (512 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (512 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))

lemma chk (g r0 r1 r2 r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g r0 r1 r2 r3 h c s = true) : ClosedState 218 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hd109 : d < 109 := by omega
        apply hno
        refine ⟨⟨d, hd109⟩, hd, fun t => ?_⟩
        have ht2 : t.val < 2 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht2)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 2 * d := Nat.mul_lt_mul_of_pos_right ht2 hd
          omega
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have hmul : (2 - t.val) * d = 2 * d - t.val * d := Nat.sub_mul 2 t.val d
          have htle : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      have hne217 : a + 14 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hlt217 : a + 14 * d < 217 := by omega
      apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
      intro t
      have ht : t.val ≤ 14 := by omega
      have hct := hap t ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | h217 | hxm
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 4 3 3 6 h c s = true := by as_aux_lemma => decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

/-- Blocks checked with the shorter propagation schedule `3 2 2 5`. -/
lemma k2 (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by as_aux_lemma => decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR111 : Nat := 0x2000000000000000400000000009000000000000000000000000000
def rootB111 : Nat := 0x1004010006100000000000000000000000000

lemma r_bits111 : ∀ x : Fin 218, Bit rootR111 x.val → x.val = 108 ∨ x.val = 111 ∨ x.val = 217 ∨ x.val ∈ ([154] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits111 : ∀ x : Fin 218, Bit rootB111 x.val → (108 < x.val ∧ x.val < 111) ∨ x.val ∈ ([134, 104, 124, 144] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

/- The tree is partitioned into blocks of terminal colourings.
The kernel checks each bit-parallel contradiction in a separate auxiliary lemma. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem closed111 : ClosedState 218 (rootR111, rootB111) :=
(br 94
(br 116
(br 136
(br 79
(br 113
(k2 5 9 0x2ad56969e282bac75cc4419b42bdf678a0ab308dc14f278972a52568d)
(br 59
(k2 5 7 0xa8c6d09a8a564266efb10995a5b791f6f71d76f127959af0b)
(br 41
(k2 5 13 0xa3ac6b9968829891b52becc31f6a5a372b28a52c147da570b1634f5f653e0b091097d91ef7)
(br 32
(k2 6 13 0x25c2ea643a93266ad4679d6a74ace22c8735986d4787123883858f162a140e285599631914e3c572a5)
(br 23
(k2 6 12 0xc285314849af3130cc535e625986484986759096b95f2b02cc14c584a336d187450ff95c7441919479664652a3de5acd0ff3ca942a74740df6b9)
(k2 6 17 0xb93dd51599f78510959973935dc75a3a84da459d6d4f1d74d19b3f1d64310942cf45a9f731232511193cb3c5a9e2a5))))))
(br 107
(k2 6 10 0x46d174ad569b97f092657e30e6e4191a2fd2e262a929e3303232539662cd375f8b35a8ab4665af713125e3225e5a52bfc26f1b44d2553e1240d1b49d4b05)
(br 93
(k2 6 10 0x833398e3b92f538a720d0efb1d6794ad4a288ff41883a288f8ebc444cff38ef620ce3398978ccb17d9e305071bad2a1c6a75287b47aac11eff989663ac3edd73130c2d4a94ab5)
(br 142
(k2 5 11 0x5ccace33bd192fde284c2c39baca7a6e53e5a42e32ff30abb8b35f8c344e7e2cd9e2cd4af7)
(br 149
(br 65
(k2 5 8 0x42d09529d6732177b44c3c6172716984cc4619d698966b5)
(br 90
(k2 3 3 0x3ad312559ab3166a5)
(br 44
(k2 6 8 0xaf3c5fe78a32a9a3c2cd0a57bec98afc7d835819d630d7b59a06849feab3af4e25502ab2bcb1294e6971720c35cd3d2e75a128d)
(k2 6 12 0x18d0338cb32065f9037da66938fb84dec99931536064c5c64b5033c58694d3c424b94b9d68d15c6b2bd2a779c63b98a2951e424fb5997e730b34b87319a971728d0e7095588b25d520e6ab25d4a75))))
(br 65
(k2 6 10 0x81c4c85c9c81cdc81a3303a98f6fb2e87b238ab4698617f7b17f271e31f85bed31465455cc81b3481cf475afd6b4711781a4e8590b8fa6673)
(k2 6 12 0xf652aac25a657d8a628dc69519a5c9c54a518a37d8f62ad2e2ad26295c66399e8f1464bb143ac75ae5317dafc3da6229676938cf2ad723edd653e12b3)))))))
(br 120
(br 130
(k2 5 13 0x11bb0907393fcbb42d174dc91a3646dc69f1fe9ba4f5553c565372ee373d09da95771f)
(br 133
(br 140
(k2 5 8 0x2aca31cca2cac95b0d1d12ebf32aa2a1cb4a7eb6a3aa699eaf)
(k2 6 10 0x49c5c9771f9da2ea7a4e8f4a6b65c92a4b84fae64694cac718b98fa4647a523fcb94a52795cc42ec52caeba51852c50c395aaa4a662bf1675f898acabfa1931718a323ce32fe3e1df694c6571d))
(br 123
(k2 3 2 0x186ff1ff1b)
(k2 6 14 0x8eacd27959869bbf5190b98ea3c9520e5646d4e14f1d91a9e4ae6e4c5f627a5da9c95a469fbec7db147da3c3eedb1b12e41b0e323ac559292e49897351106c50ab47d1d872b107438bbfd1f))))
(br 96
(br 130
(br 107
(k2 5 9 0x8d1aabd2abe90a20e4b0914e4a9544191a409a423c814194e1dd2a85a94528aa318e241)
(k2 6 9 0x215fe7594aa71ac95137819868f28627d4f3914e529661a8294aa794aaec538a72ac8f9e8a54aa8aa523cb32ad3d3290344c67d1632515371768131cee83))
(br 132
(br 115
(k2 4 7 0x23681a9c771039b9668f2072513781a0d13)
(k2 6 12 0x27cad48c30e329b91759a169711a236466f20646a32833bd1756a5659a3a22e85a57414188bbbcb38c8b391a4a3fd4eab11a2b455e1489db4ea4aa332d))
(k2 6 10 0x2331333c35e170b4c52b73c95870320655a33170e78991346c7485bacef07144e06ed12a46c64e3899196b91b4a54e3b8a776846a3a73c64ed2d48eaad1eff)))
(br 152
(br 132
(br 140
(k2 5 10 0x15f2b46d15a575883a91c821050620d8a2bead314411c84708e412c859194ad314f2852be95)
(br 32
(k2 6 10 0x18a8332a64d7164611b4429d4169e44c93e419ae2c4eaa3d043c8550f2851949928a7559e825047aad)
(br 40
(k2 6 9 0x3ed32730e685132cd1d50a4c8e7b389966d04b91e44f54f4f97648cab95a94b19763ee162adae5fa2f7d)
(br 190
(k2 5 8 0x2142ee822155a6b984a08daad2ed62528ff4c9943a9325894a210ea31)
(k2 6 10 0x4298a2b4eb410834ded3234c9413aaca42994246ab2cae73ee8275a544a9371849915afb32885148ea57c5706973a16751b48526682b1)))))
(br 126
(k2 6 10 0x11d1235f57e47cb4afdce1949394432ae5f6264a525430ab4f293beca7afc41c8cb12469927f1daa97f2ace356e830b0546aa97217419186313)
(br 142
(k2 2 1 0x1cf1b)
(br 140
(k2 6 12 0x2fe368e35d458a34f4f227b57cca3703187a195f146360a28bab8ff40d63690a35a52381d2c146ff33466b9d0b8191b61a273f06d44d0e66bec819ff45)
(k2 5 12 0x4ad55aa9ae769cea59d6779f640e2640d179f87dc2e4f252aaff)))))
(br 88
(br 160
(br 117
(k2 4 7 0x16d4251340d2342c286ad85c74fb)
(br 145
(k2 5 11 0x8730cb93b46761276dd52d22684bf53318584a644cd15191ee7e8df1d)
(br 89
(k2 5 11 0x22e8c91b76c254f51481a2ed71866bc9c4ad86e71176190982c4c559f6b91fb1d)
(k2 6 9 0x81c243dc4c369445f156d71af1d1565fa3a264dac3212b92271f44d8645a0614d5644df6859cf13414fb2171f21317ad909476d297))))
(br 176
(br 130
(k2 5 8 0x12d2565a4b5765527d0310a410eb09f598819c8d4d220e5545)
(br 148
(k2 2 2 0x15d564b9)
(k2 6 14 0x7519e73b325542c4a8854bab53946afab48ff42eaa15a8d556b239f2a20bf42bd133fe3296ad34502ccb5724296a02b52caadaa28aaed12a216d72067bc4c9fbfca6d14fb8c87fd14ca69)))
(br 168
(br 146
(k2 3 3 0x1a4655a505)
(k2 6 14 0x4ad158512b0b989ab51a27e0a4aed2fd14582bb53d15a95b3a491451a0a24af3a8d1cf133288582913c288da2e8d2667a1448d4f49ea1495e16d309554899458297232889ae545c2aab2d20b29))
(br 184
(br 132
(k2 6 10 0x46a3b3750c56c4c4ae152b28a8eda482db42b46a089022763acdcef3295f4a8ad2548145c648ca9eada6e1cce73fd0b5698548d737d)
(k2 5 10 0x41519252d744c2abfc4e4aaaf1175d8cdb482d14233397f9de7ec747eae444dfa7da5359))
(br 172
(k2 5 12 0x973edfb134951b40cea7d91a73956235024ec8d11a751e9238d88dcc91dd283db48a309)
(br 156
(k2 4 5 0x24692ae5195e646b48ff8cc7505)
(br 132
(br 86
(k2 4 5 0x2db2d534d319194186f28d10b5d)
(k2 6 10 0x4944963abf0cb2b53d764f925a394f8eb0a475255f9533ecaecde577911749ef292e24478354291abe8972ccd73292a2cc92b5c6bd8d4712a599d4b4cac7fc745dd350319))
(k2 4 6 0x5a5ee85c749f3fc82664aa8eafb6d))))))))
(br 160
(br 64
(br 130
(br 167
(k2 2 1 0x25d3f)
(k2 6 12 0x6b9135dacc974248724aeb1766b8d7aca8a849af715fc52d1c972e2eb18885a5ed72388db5d192eec62ba31aadec564eb92a4e5851b38d5989a8a51633391766b8d7ac8eba28a5938d722e1273))
(br 133
(k2 6 12 0xa7ab69544d1d1fad7314b928aed226a1945958abb6c248ea7e91afc2ac2e557431cd4a49df65f8bf75c9442646ad95227e974255f19)
(k2 6 11 0x8c907034651b1572b84a06ed1192ee12fb1db2d1ce89c9484bf4425ce71a568f9d68da3277c74849136ba5696973464f7928f78e93735c91c4c95c95fb17)))
(br 48
(br 130
(k2 5 7 0x9fb0c9cc4c4bc24539b446d65099f92ad75a438d065594e35e3646d7eeb)
(br 132
(k2 6 12 0xb6cde2ea7a56ab22ebf29e9bc8ce712385bec859cf130f24c91b4adde42a9e215724a92339e262b5f78511746d66bbab645dd73d)
(k2 6 11 0x1ae5cbbd5673c2cd742e06335ce5a5ee9ca272592a8a8ba4e8e9ae818c789bf41732585a3689bb448e4afb1fb2d)))
(br 118
(k2 3 5 0x19a39a146d1e4b9)
(br 130
(k2 6 12 0xeb35c8f718ca248f223ce32ca94b50973acd28d10b294d25d8a5328a52a9511948b84a649cbaca52652549c8bc253e3d926295cf5908f5289932a3242d141948f52a8aa9)
(br 140
(k2 5 7 0x3346d29cd7334d2852b42ad0b34a348e99a39e1279)
(br 133
(k2 5 10 0x25677a3f1d56ca7c2484c4c2ae3ab923a8991db491d9fe1495a275516947a468e99a7597325)
(k2 6 16 0x13d4dceb4f62e95a5e8f892c5e464254f03156ef212f714afb11784a06fd16a73c4d2d0e7898e7849d71d)))))))
(br 64
(br 176
(br 130
(k2 6 7 0xe6bb35d76758ce950d46d6b9a5faaaa26695d8add4e7273d64bbaeaea6ba0cbb7e9758d97641c4c89aab5d53e72a504ac8d762967345)
(k2 6 11 0x40d132862571791cad072323c91a56b985927aa8529730b7da6e23485bed3789845d7234a3e613b54596bf427269ca96d20867a46ff44d0315d579470ba2835655af19))
(br 140
(k2 5 9 0x6546ba266919eff2dba9518f64b94e4a93730d6f46d66368d751cbb2555f0912e85909919671d)
(k2 6 11 0x42c5749cde6ee576525161705272ed2731d287690950ee14ee5f87fa55699584acf3855c92735c6bc6d4726f1d1f65fa4646cacca474a19f7692f3051a83cc6d05b6c2489a3b55)))
(k2 6 12 0x1fa1ec993b4348b5acc947ecb6460a366c8ca235c25b596b8ab235160a1ae89b5eb2a2c14f720b0309524bf489913829f7675987dbf47eb9cff3b505678272e389a6ea2c1492c2cff4a5d751))))))))
(br 98
(br 120
(br 140
(br 174
(k2 6 10 0xc4a069a2a6c34514b30e9a911f6b925f15a68fb9f94d4b8978d4f7b087bd14b924bfcb09ff3109d2546a30cba24b84a7a8b39)
(br 202
(k2 6 8 0xb3519665f1c2832b6ff29b5b52e8a1762aaf1ee2bd062a67a2bd2a2553f7f0e17d8e1889457f88598a9c97a9ca34284a6067a0a797a153d8a89552e8ab9)
(k2 6 11 0x3a8b3255223c8859881e5aafb3dd0b4e94b51a5f4d4e448c442ce229521f3d5c891a2a96a8c9f24448d469d7f851dc53124488b0d5229)))
(br 125
(br 136
(k2 6 10 0xff164b925b4f25ee12d296a4cb92bcf35992ba68812e4a321cf752db47081b5c25948cf479a7e4fe7a8a9c425e2963f455792f28dfe25aa35c9c361)
(k2 6 12 0x49c1ab4148945859fea33cec23ceb22bd7f15093c2e5b1f16d858527fca4455297f9d71b1fe42d3b296ff949730f))
(br 143
(k2 6 13 0x28d7e96a7288c2cf746c94c5d0f1d73d1d688c542daaf388b252c14414f68590571a565d8e18d9d68b967415234bcf346cf745e5a4162b6124673a16b0a368b9e731)
(k2 6 12 0x8bcc45fae4eb4a5552534f77c2c455c687cac4551b45ddf2d4143561e58515564b94a5c638e627fa573d16d4f53b514ef71c4427e1ea561c6ceb49d230eb2960b1743c5921eb92c31571a6337))))
(br 136
(br 125
(br 75
(k2 6 9 0xd73dcbc3ad8d5551c2c48bfc6aa163da0cb30ea398ee969cc751dd095186b1dcf620d169f0a9878a9a39ae2ccaf488914f87b5e50b5853293)
(br 82
(k2 6 9 0x1052aa4be0a6520a9325e4192619453410ea36db53b146b9328654dec2aacb421cc2549220ee9116cb23d05d4f5054194428cf7579ae5d86724d4e1652ac9)
(br 89
(k2 4 7 0x57a0bcc4268e9f13f534ed2f126bf)
(k2 6 10 0x4252670abc57ae44fb1cbb122a929c35d2213a9f7088d5cd3d3b35c41a7c4fd150905751bde7e2ce7babcd72fc9f9eea7ad9ec28cd71aeaf489755e6122557315))))
(br 119
(k2 5 9 0x57afcbb87967094dc85cb45fbdc2457f03176898952fe1671b2429d3d64946f3)
(br 121
(k2 6 11 0x1ed1d4149f42d1920cf6a59139fa3446cdc46a328ad042360a6508d89cb4538a73d91a27f13578af8594142c85cc48d45546c91c682a330f)
(k2 6 14 0x972fc96c762638e6e38dae9287b8fbdcc34bc0cb3186bf1873346dee4199271c642edc70f23244d2e87a070b12e5f9c30911946ce37ba1305))))
(br 130
(br 160
(k2 6 11 0x21c3494b154cd84592f3390825d04138ef23aec2264597da04308812cc9489c6427ab7a764a9ba3223e4591fb3a323527b25b088b59d329104f70248a74b20f23eef2a5105592e9251a93d4ca3251)
(br 48
(k2 2 1 0x5c561)
(br 72
(br 176
(k2 6 10 0x1ee93c7ce73ad5913f9293da8835208b692ca6ba26e9d45532456b2fb1ae5764a7fa7719075b5d4f92a8739)
(k2 6 10 0xb23ecb38cc95750e789dc499089e04735fa7a4f646a7a727127a0b53d14d4f2c97f5d92a72494eb29f2317eb313292dcc46cf4e244f0b51))
(br 168
(br 132
(k2 0 0 0x0)
(br 172
(k2 3 3 0x2469e9c4c90f4e325)
(k2 6 12 0x2f2a5494a53ce3e9b9f7610921a9c45f53d574e21654a1925abaa4a274e22d15d4f72a47c71a96c21d6710c92d168c41ce879aea540a7a410eb4e94a51038b8e6e21f5d928b33ae2781)))
(k2 5 14 0x53b5d390a59c8719ed0b94a869ba3ea56549c9cf59b0894d87028113bb09ff1942451)))))
(br 132
(br 112
(br 140
(k2 5 8 0x1aafb3fcf34e9f6791aa952452514e92bdc9e966ad)
(k2 6 9 0xc915b4a6262b67a5b65615b372373d2db29779642bb5164c943cafc7992ad64aed22b489ad692df47a1e4ca0ad399659206d64ab495274611e48379))
(br 72
(k2 6 12 0x1411412cbec759e7131417d941569333d27a5cb0aef3bd668325cff3acd7879923bd7f311d6779697dc944c62644ef2779793acd75f86ade5f7710a35c7124fb6222a599e55a0f2ad98a4b19)
(k2 6 11 0x898ef46cd530856985ae21ed548d0b615f60ba4f50a615c8d51e6853de33411921048735dd72f3acbf2e4d7288eb92a06132c942c649e7414dc972fdde14632465ff31)))
(br 146
(k2 4 8 0x1234feba8da1f1945ceb3bcf7)
(br 150
(k2 5 9 0xf72722b2f32c30ba08e270c540d514bec7da769ab0d744ebfcad70c6551)
(br 138
(br 125
(k2 6 12 0x20493a328b2bd1b8991b5faeb415a420491574bf8ce047f8a5244f3a08e33d17227a9111b750ef48afc81a0d84b093dbcd644882fc41aea4559b0b0b29)
(k2 6 10 0xef23b3110f2c32377a630b38442c838c92a719e52f0f3133261e4653da0a330f23287a456140d1af310329470a9c53bacaf8991385a3ee70a744d0f176838c9197391971a52ff))
(br 152
(k2 5 9 0x4bd4b46cc387a071947c2b6326aaea949d71310aef)
(br 129
(k2 5 10 0x5547d9ff4b4b8f73d94b918fb3dc83272e759939898799ec64ad)
(k2 6 14 0x28cff8c91961bdd0f126ff27d2f4b92f3d90fa68f79187b2ee3646d66fb106599768998687b9ceb3bc9188dc8e328b9ee649fef30e799a3729))))))))))
(br 92
(br 125
(br 140
(br 132
(k2 6 11 0x1a8bf1aa85d2c85c4d029895b71104adaeaca1b69a534ad0dad5b4b1215a6d0d74db8969208ff2b95eb1083c49aa91828daa81245e62455b41)
(br 146
(k2 3 3 0xaecfcc0c3d69)
(br 174
(k2 6 12 0x70d1d291474bd139fad29199f33227030654fc51c486acc865b894d4a9c32d978f25fadaaa8870ff97994821951158865028a32c46a10e469944d129114abc4254ffb397e286f35862644d9f15)
(br 160
(k2 5 6 0x91a9d671b23e88cfca5c3c70ab73305fa8761859e715)
(br 20
(br 136
(k2 5 8 0x4c54db1c3c78cfc9f89fa5c6c9fccc6aa1652d3e79d144b9665888db09532d)
(k2 6 11 0x3a86a8a90b4d2973108578a2a3a8d52d58885454a922a9110d841a92ae11c2c0a9a4916978974708a2ad09f255c2d5))
(k2 6 11 0x2231b5ed6328eb0aab8123769223031c2b4ccc4fe668dd14ff5170a387062fca23393fcd8ff978a742d52f10b1dc55556d9988ad256a9b2d0cea9a352b6162b6d22c59e919e715))))))
(br 136
(br 176
(br 79
(k2 5 7 0x2eb2d08d71cbc3c4823cac44b9ae97cad6278aaa438b1968979791a53)
(br 57
(k2 6 11 0x47ece234a321e8e1d45fa456246afc46cad7d5052d66aac25daa96c2ca3b3c2fcd7a3a572f19af3)
(br 112
(k2 4 7 0x4bc792fd7544d9b25f770f2d5)
(k2 6 10 0x42cff11338d16d74ac89b07550abb18e36b8ea9586c4fe168311af321677a1d477544c46b355219e830ab99b5cef968a94b48e16d55a3497a1cce115a3aac48a5ccf2cdaa25d4735d7f4f))))
(br 170
(br 32
(k2 6 10 0x12eb9bac75b8c58b5c759cc559aebf0e73b14b96ace858958fa522cccf97d3c3ce9e40d062988e5fc4c4aea292a5a8fa52e1)
(br 88
(k2 5 6 0x4fa9ed571b8e9ea8cb471a56eb0e3a7afe1f2d7892d7592d7e92f5fa3673)
(k2 6 10 0x14f29f13156bf0a72b38c5765aa5b029faa32f29f4f42ece59ee651b1c9d2acaf28cca1962612d529965e1aeeb295c642cab2bd7e95)))
(br 146
(k2 5 6 0x5f5d7413dafca0aa2e3283a507b5fae67929aa08cb2b)
(br 182
(k2 6 14 0x56d5badd1d9333e5a5152da0ae294d3ca79e28da671f12e75afc6254196a378528297a5b731e211a9f758c09d6f13d89fa094a3c5661d7479694752d9f2b0afa8f75244bf52cbacbe8331)
(k2 6 13 0x194aeabe43a822892f73614532fefa2b226163a0d3ca0d76ea2fcabaf95c288875c4ca1a9b452e8289a0c194c685aba79)))))
(br 132
(br 152
(k2 6 11 0xbf085588da2c86228906652442c50a63959de92848c94e75f8516a84bd3a512c5fa0fd949e55b6915a7783dafd4328a51859aa2576551cc741)
(k2 6 11 0x2528125646f02b112285c3c0f6633f50279146a21aa7919562196fb25065169a898cfd2d38192de48d9ab41))
(br 138
(br 120
(k2 4 8 0x58bfd0b1aa562fc9a59cffa3d84f32b295)
(k2 6 12 0x13444e1685a448d124369e6adb09755850a40ac648a8f615e4ad6ad04ff0bab34b12fe62b3da458c6151d2b4c4f22444d5751b29161356822b6524c59f59))
(br 126
(br 133
(k2 6 12 0x2442b652b1252a30bf93962f1335132cea894f8994f91d5424ef1aada491c941b4cab48975a4731c51643994b48a41eca26dba96913e14a8d0620c6daa8bf52de21542a9b41d1c428bc4f331)
(k2 6 11 0xa35b5c57954626b49e3310cf262f348e2630af333ce7356a278d543ce62bcaa22fc3daac975a4a570a524c5512cd29928f32b59f0f2460d579c4dc278a521e713679cf61))
(k2 3 3 0x12785a3f61))))))
(br 119
(br 85
(br 132
(k2 6 10 0x4dd3115aa7a574b296a317598afd792ccd7888c24897e5f6624ad1d3cd17a0cf445d3d4294d988b3c195b19)
(br 126
(k2 4 6 0x22f234c4e3247552c22fe630317eaaa632b)
(br 133
(k2 6 9 0x3c4bac8c4ba55e28cd9c788e358c4488827e5b6778a8c21eeab3a2ebf0f33c632a1d2c1226d2be32ed)
(br 118
(k2 2 1 0x22b03)
(br 129
(k2 6 9 0x163799c2af8a74dcab152232922b3f2231b27e27f11a597e455119e8a78dc6425c8626375575153ca371d)
(k2 5 14 0x45d154aa7a27d46f322279b8c88bac43de71b4b52948cd50f346e231d0f30f2971fe1ee1))))))
(br 121
(k2 6 13 0x14e8f27c8c87b9ec65559d88c9ed09446960f719a09199b92b3985398f3b87a5c43d09599bc0f2a714f23274f68d08bc2632a3)
(k2 6 9 0x85c8ce30e33dc3c718eb57bc48590b75a0635afc89afd192329f85a467e8792fd198189f2451d8ca86276630b78a8c212973c4de48ceb3ca370f1bcfd09571bc53e14e91c3cf6b3)))
(br 113
(br 120
(k2 6 13 0x12b154c5fa9ebccc33ad234651b45c3da2a5927ab31676d47e2298a461173d79a2e4c6330f0a3c191f5f91f23ea5b395597821cd2518a2fd456621ed67083b3afc28cbe330b)
(br 126
(k2 6 11 0x47d43495312ce225891fa8a86898a59284f9e4a912f3ca949d98c3c459551e4a3222b121f5955a5a4564737088aa48528c794591142d3a4452abf21e9684756355145299196136a2a8d)
(k2 6 11 0x46410319b0bfc3ce6285c3c8cc0c7fac26aa16eb2f24c60693d54caab0caf3144fe79a161d7557f9e43fe2a1ff3d75a361e0ab8abce8296859a62f342d038c97f11)))
(br 137
(br 121
(br 115
(k2 4 6 0x2a29e9752398ab68146e3246c251d)
(br 135
(k2 5 9 0x1dcc722c08457239e44b458eb22d0646a9c59916c3)
(k2 6 11 0x3f65f7da1a9e4c6128d94fa2c6420519b0a128d11b8c92e4c6135f425173fe32bca4a98afb4b11a8cd544c523849fe88cdc45d0b25c6f1e48d4be329ba2341)))
(br 126
(k2 6 9 0x12b618bb311664ad54792ab314bc8c48c6b22d2f370c31eeaa1ed4691d55a53c93181afc097bcc8ca961a34196aa4697e878aad4546106585aec345837a5d672d)
(k2 6 10 0x8ca168a9153fd5a5560673a1ea0aeb034664aed0972fdd68c88373846a9cb330e1f0917f110a3455fe59903769d6e1)))
(br 107
(br 121
(k2 6 10 0xb32de9748c46b344694d3d4ac8d668cdaa8cd919098caac0bb194b99b2f085d04a0c24fd48d5695)
(br 126
(k2 6 11 0x9285d556630b45c59a4a95ad253c5fd3d6985a5eaa99466946624ad1b0f21f370bf2ce562225fcad872d)
(k2 6 14 0x2fd2948c4664695986454c3156ab1552230d2f1917e5591f2515698a2e1625c98aac5892e41c65fe599254249743dd6ed40c5fa5b110ab8c9dae1)))
(k2 6 14 0x4c496a668321d33262a3788f1618f12152e91c2ce1061bb476aae168fa371514711217091e251b9d03))))))
(br 86
(br 132
(br 140
(br 107
(k2 5 11 0x14aacb358a6285234493245927a58b04154ab162853695e91)
(k2 6 11 0x3847b8ff9ea0c56e3713495f64282eb05de910a0afd229881a522b3305c220c912cd317da54106bf2a9667d9e455a0657c8d926559b436bfc36b55f62ce3a2cddeb1))
(br 152
(br 100
(k2 4 5 0x3add6636b8fb5fa4e48e2641)
(k2 6 13 0x4aafc1d6aba0a6e919234b8eb8799452d2fb4a823d2a2baa7a329e4150f432aeb7d28e5f6a32f318ba8cb697e8b18589ea8e633f523354adc2e82fb282063a0becbf2e8d531e4713))
(br 146
(k2 5 9 0x57a94b260b84610e12c6f2c0df42c983690eb649044896279)
(k2 6 12 0x43d1b59e8259183812c4a0af2e12a2a091b255c25061e5062a94bec7d84a92341304e1544b2d711b455f61fefb8788bd05373edde35ceb3ed921657f2b2a212ac970ea446cc1244e11c3512ca5313))))
(br 126
(br 152
(br 125
(k2 6 10 0x15585a268b44caa48d444f86570cfc52851aa8c419f554fcaa3d25e4bca2ac99c859e429616939e689a4670d04455e69499e73a4769)
(k2 5 9 0x85a55aebaaac2ae1671a1ebf1036bc945d6fb1f04890f7b5f9c3130ab21dc643dfe59a3e79))
(br 176
(k2 6 10 0x45459cac8bc8d033ec2bc831c5f64ac2c95a1681c9464b8551216bf4e51e18551639ff1317e2a30b7d8fbaca7245ddf1f07144e167f962e3)
(k2 6 9 0x28313474bc8aba8a448fa26e128238dc569226a0d64389c677ce4a8b5d4a5944c2cc744a855b5d4a91a08b3244cf4e4e22456244dc325)))
(br 138
(br 152
(k2 6 14 0x38c899ff0f21f031e7192cc3ae26bf29e7aba8c941a6e0a90f1e965898b4bace20d59e962cfbfce7154a20e39eda64e1167998e8227f135761613d7f97e6d15d7fd7cd720e32fb)
(br 156
(k2 3 3 0x1fe76d8503)
(br 172
(k2 4 5 0x77a7a7dbcce3bca2741)
(br 140
(k2 6 12 0x3bdae48c2d4540c94becc7858c7ca94f73891798ef122fba29da878cf39e071309ea26b3bed6148982ff)
(br 194
(k2 5 7 0x89a4ee77d9da584fb77a3a79254a344de65161741)
(br 206
(k2 5 9 0x29626917d9da075858a5de24606122fb294f23acef44d0f1aab0bce7a4f51317675c3cb341)
(k2 6 9 0x3bd1a9129471a06fb5168a89c0c48df691559f673a7aa5b083ede64de073d42ef34115d489c43ed23a9)))))))
(br 118
(k2 5 8 0xeb4651e859e7138c9de5fa270f2270312eff11934ca4819af31)
(br 146
(k2 3 5 0x85256ba9cc650f)
(br 119
(k2 5 13 0x14657bdc91ccc7ba5df6369aaab12e9328c51ccd1d20e06255e71945c60c3d2d)
(k2 6 12 0x1031ee799465da26818e75988b1d44aa4496a0c2c5ee1ac8c267453fcd54a93358a5c45a4cbb2444d25d62418126d1032b71b604952aad2aecf5f719)))))))
(br 74
(br 140
(br 119
(br 87
(k2 5 7 0xb379c24ab598d68d9571121259aec919828fc2c16711a2a36fb)
(br 112
(k2 6 12 0x1465b1aa2ba0c9dd7cfb3c4b6b34ad1b1098b9062ccce6a9f66b1662da2a930a09aaa7799664ed2648d624ed3e2fe5e7b2063c4575f96fd083ca7c596a89d419312cd26ab)
(k2 6 13 0x167094c626598f639891a7a763049198909104d24250f5f071af922cd12210a912052530455a1e122459a3ce228311348cccf1)))
(br 113
(k2 5 9 0x82e055f117b9f63dde3450c161a7678db4871e7130818a846c4582ff0e2cd)
(br 95
(k2 6 14 0x5923e670b2271143caf8f6739670910b76a12af1cf037094689a76598b3888f791a2a21270cac55c3f424449719323456664ad5efb0e1205da8310230d5551d22424ce64c1416711355f687a16f1)
(br 89
(k2 5 8 0x910e6414447166b54af06ad35c23862219d1148d1457947399ee89c6c8da76a2a62f1)
(k2 6 12 0x57ca69ee9aab3fe1e5365697336be7092e2f81a5aae178cc43d93f77084cc4f64bd6c5d9922fcfc0d5849ec82578be78c8c1c4f1c48853da9b1519a0e2cd4990e8995ecf)))))
(br 152
(br 119
(br 120
(k2 2 2 0x10b3ace1)
(br 132
(k2 6 12 0xa3cdcfb2170f2ea669dc46ccb3d21e43e9e5590f9591b9e90b5f8612659ab3d042ac41399e43ca94044f29f888a50f241928d224aab25c9d27d2212eab42839aed820f64119532c9)
(br 126
(k2 4 8 0x11143d371e6fb29f2f2fc5fbb523226d5)
(k2 6 11 0x42c87baec69faa625efb2ce363ae2614b0f79941939752ea8dcf44cde495c2da10ca89dbc95a0e071126e1e50f4ded22ac2b87920e9e42ec25310f3c9047da16bf0a67d8f68242c97cdc8f3ed6b15))))
(br 107
(br 126
(k2 5 8 0x10b2ac42d2b55d0444cca958eefb42c911cd564c93a769c2bf)
(k2 6 12 0x13727b4188a4af32173d46d5b17e9ec5487c2e2291a4afb1f68abfc7da0692b848abb445cca76a827987b106977d8ab3ee4e07aeb3f831bad0b3b4a73cd9309))
(br 125
(br 95
(k2 5 9 0xae5785a447ecad0f14184922d518138b24e114e8724f0ebba1642d8e54d455568f111c2f1)
(br 89
(k2 6 10 0x12b082888a715237113548229cf525029e226acac5331c2495a82fd27af10979ce123f5c289863529e265)
(k2 6 11 0x3dcac826314747ccb1106587b8487a132514a70a564ae823cbf5152ea6a90461264c619432dd45ac54e2708c946cff84cf442441319329291f545fa334eb389111fb0f709dc8fa2af1)))
(k2 4 9 0x4196695bf50f40d1539ceb19309))))
(br 146
(br 113
(k2 6 9 0x1fa69b0c1487a465b4a582d045060b593049194aacbf4ac94aeb2c60a66d440ba7b904c61c9793f8353887d8f287da452b245a5f6eb0f752d059b11)
(br 119
(br 136
(k2 6 10 0x10f3f212d730441947a9becb6c2c8254cab848fb57bac1e5099ea9e329095facc1ef025e70a5e73213f81a6ac260b842ac593eebaa5)
(k2 6 14 0x247611661ae939ecb32c2cd7694b410ab76ac4c1193090a53ad6f64de4290f5991955984ac2a0a72e1))
(br 107
(br 126
(k2 4 6 0x2960aab2cca7957412d30f14afb122388f6bf)
(k2 6 12 0x85bacf714a9e98c8331d85d6af9ee3acff0528284bcc0ef39579c42cde63254a608ab415d60713d87175d4cc74dd0b7dc44212ab7d9e659b841eceb8589d20e0aed))
(br 125
(br 95
(k2 5 8 0x444e12a6eb8891159a17792f30518ea9bf444c55bae22ac9c2545fa71)
(k2 6 12 0x1111c509256591c4c95ce22386127e9046aa365a612b32222ea639595e7e8e25314a48ceb295c28292b7e969388e12122bdc25914a291c566651c24246aa6ee1bc8c9384e2104713260a4ddfa77))
(k2 4 5 0x75c3c7ba1eb37eaa270a23551d6c9)))))
(br 136
(br 119
(k2 6 11 0xf13246097575a2a550ab131d62d1923ca265790fa08c286aeb53de291165f6793cd75923eeee324521e6aa3265e0f2b0d74caa0a94b09aac0aee97b8423453194b25e53746d92156c920a8309)
(br 113
(k2 6 13 0x1153ed1a79504c90b23c98259534aa27d1a04315bce042c8aa2d0cd9d9d64122a6682ae04b216883a91fe15679a57153259a599c4335d6a6983950cd38b0a2a975a69836d21e7d9065584116592a5)
(br 107
(k2 6 10 0x2266330e3e4de56f340c95bfceb0ff4de568dbec45452424b21659a336c28d0c260922e119f0a7b22c9321c775bceb20cc641)
(br 125
(br 112
(k2 4 8 0x12b604ae1ed63a8d4c9f2a2d51672f1ab71)
(k2 6 14 0x5985729f0a593392f499aa605d607953dd71244e8241212bf0eb5f8c9b6835669c42c69a5faee758e2105532fe2a44ccd424715f4d5598eb97de466864b357e2fcaa8d))
(k2 0 0 0x0)))))
(br 113
(k2 5 10 0xa0ab2f31e23c4eb13271a8ac38134878baeb260559a08f1b694b05)
(br 120
(k2 3 3 0x14e413bcbf)
(k2 6 12 0x4bdd6919fed71c4e789838a14997dc1489a2a4142ca2a2098c8aa35f67088576905b0d042d5c2879f6ef162489c23049108270b03a96b8915f8c1105de122ba8bb4129ae10d764b04b309)))))))
(br 140
(br 56
(br 95
(br 89
(br 85
(k2 5 10 0x58cc34f5868891f4f4ed311e31d19a931227bb84d7)
(k2 6 15 0x414de739229d18c2b9ec3d93aa313a830e73ed227508b2bc8282a043791eb509d2aa0a2745541522275aa2bcea9316a24d22790f71bd3a47a2e73a26498f18e9ae48a148e89d6b9c2b1))
(br 138
(k2 5 6 0x1ab9e0b0b1cf034f4f11222689593547b0a7afb)
(br 61
(k2 6 9 0x85bdced445134c4ef262f1155489ae988b520491708c955547ad93f384af35cd6fb0f748a36769c323)
(br 173
(k2 3 3 0x246fb123051e331)
(br 180
(k2 5 6 0x10548bedae7dc16473f44531034c2cfb988a2f1)
(br 187
(br 33
(k2 4 4 0xab4c4ed3693178a230b)
(k2 6 10 0x246ab52d310be369e288c2c48dc2386621b5aefb10348d5698a4698ada5923cd78586bc8d3143df61926638cab24cda88a624c4fb7889c91a622bd3128e1648ce724df60c378cc4e148c36c155635))
(br 194
(k2 3 3 0x48e47054c4858daf1)
(br 201
(k2 5 5 0x1053dc7dcc485bb4e1369b616c982a633f0c3989f6f1)
(br 208
(k2 5 10 0x1053694626db45148c40e4636a5a78d55253023864698a5a788d49192376a624c5e243)
(br 215
(k2 6 11 0x38561aeb026d44531216ed0c33ecbef123a38571918604bef1446621c381928641c2c0cfcda246e128a229893130de2270559173f2a4da17e4648d5e2c323518d49192376a6230de243)
(br 26
(k2 5 7 0x5193a5797c35d26b19fa466d246a927e828c0c16461b5e2ab)
(br 12
(k2 5 8 0x5555dd4cc53f6245b4da6764696dc45d1b6624fe7a9189117e0a1b50548c4e48c8781)
(k2 6 12 0xe17092673a06779237b9b5114c491a62ed13f85a22289f6f1085bc66291a068290c9f9ae7087de057128a229890b1b4513ede227)))))))))))))
(br 89
(br 125
(k2 6 13 0xf31ce8f20c9f10273a0c8f4e8793388f4f88f29c9f6a95f58b8448cab4e96a51b34256f77095e8b15e4e99a7ba4c88a14a392624dee7387691)
(k2 5 13 0xb53dc3551eb5205c2489ae89c0c5abb435dee79b8c79c3c8e9def109d204f76ba8a48a2705))
(br 83
(br 66
(k2 6 11 0x3ec9ec54384877d8fb668fb89cc436bbc5a91d104da44e2a24e0ad70be1b47dc56865486d6b8e36a8d7139df231e266c8d130db3117df61633148c91c95ae48d3171834bee2a511566b9c6c1)
(br 107
(k2 5 9 0x88c0cf740cff36cfd2312340c141b4552d67e4ea627b096c109b15)
(br 90
(k2 5 9 0x10e41d0dff437d8d28d0af47a04235fed50d2579c670a7420df71306d8abbc6690ea9)
(br 106
(k2 4 6 0x709529eb853a58841a759afb22ae3)
(k2 6 14 0x5b45787b051708bf2328acf1268715e6d7da3a19ef14fce31f7233047dc4dfe13ae177994ff1b5f62067698a3a514fb11e4990e81898af4e87dc459a3ed6213a517087b204b17790f3c9547d9df15)))))
(br 59
(k2 4 7 0x4c47b48e7e43e622fb5c6bb04cf)
(br 71
(k2 6 13 0x11306b113ee7e4551a329b48a8b1499ec33505194da3dda4579564306d3283a5f14b588b1898ba8899b310be28d138a87fc546dad82a9b60a4c4a210f98d1d5b454f630de2e31c277b04cf)
(k2 4 5 0x1ee272357a7f0522731899565a93f1520ac1))))))
(br 89
(k2 6 13 0xf2b52c606e143c7bc4c60c244b9cc8538c515027888d9027928ef77085db8470bce261c2818492b2ed62fb1627ba0ac3102498c126e81103614a52e0f6459a4491dc594e8ed12e49bdd62d7)
(br 83
(br 107
(br 152
(k2 3 6 0x8da0684a146d304a9)
(k2 6 12 0x2142e98d023990655a46970933ccab2c52e5f10210385164694b9ec2349d91ddc12e288f685589231ecd2548828e17da15894e4584db2512e1f10a8d40870bed1d2ae233f081459065d9c6c1))
(br 127
(k2 5 11 0x25e878da6794b25ccf7892ba28cf3ce36fb4fc355097db62b0a73232627dc4cc1)
(k2 6 10 0x819e6499034b8ab4eb843cece98c2440d568720a555155e44cd2788af84a620b142c2479398d5214429e43ccc53f0855151723079b0a229d70bec44d0ee3)))
(k2 6 14 0x60abcff30cf1061ac51e779c2358a95495f1120d5681107611f741156e12c67e1069d25cf627e973b8215629710a9d106a9989052764623d82d7))))
(br 95
(br 136
(k2 5 9 0x91779af031ed2f75a9652ceb87a06fb1f6b31f6335c6ad967051668ea8ef7)
(br 142
(k2 3 6 0x11340d0f42ceb3bcf7)
(br 112
(k2 3 3 0x44cfb4a4f7)
(k2 6 12 0x48a261d6912bc692d5ae1046940c1448bf482ac426a4481275d6334a20d5815641ab34f61d6919e8cd2267b7e848bf4e73dcfb5993f48cb376d441aeaa92355962fd3bceb85a2e8d8c935e0731))))
(br 107
(br 71
(k2 4 7 0xfdb0a9e719db311ee7dc443dc14c1)
(k2 6 12 0x29cb516a42c1475247231b57756c8243d033f66260d3c4c6227e84182854a0a4ed8506651611960a5aacc2ad0f8896a64893275112d4b12160a43cfd8eb8c769fa88cac2a49d27d068796a77))
(br 113
(k2 5 8 0x7da3c47c44b5474c911e75c1586829e505669fa4155e2d2ab8e96ab324633662609d63f63a83)
(k2 6 11 0x3acc9546c2eb75cc4cd88865709d6ada7f113267a40e56fb21eed2231d21e585f681a0afd0ca8e9da7e879aaa775cc3ba631122265122e10ca3bbf5f63ae56b3))))))))))
(br 84
(br 122
(br 130
(br 102
(k2 6 11 0x2368fa2751162a88d4490552cceba88db25125a8da479d6430d432926479b0212950dc450a4551558a15c58739)
(br 118
(k2 6 10 0x2048997e94a845fd4449956b313a6d2754294842b8556308ab5449d3889ba85fec317e232955dac4369565d91b61a961b6762cde62fe66c7)
(br 70
(k2 6 14 0x25445dc74d2660278b0c8f20265aec78ba4a70f60f6e30f671a0c5f10b1361a840b30112355a869a4053274afc255865594ac70af8c8cb1a9e24c8924285fa45d2b1)
(br 150
(k2 6 8 0x1963ace6025894b891894e586c512a3ad342c6a2e90f16194a5e54d5c6022edc26d2a385508e24c9a112571286f21ff1343e0212e7126470932b32973a9d)
(br 78
(br 98
(k2 3 3 0xdec329499)
(br 158
(k2 5 7 0x27c75d461ec3186b30f161962bf4a4a89965997f01)
(br 174
(k2 6 11 0x369a4e325789a4b380ad2c327c61a6425bcca50b32092361932e10cba38f187ac42ce4e9c89799ad21954ac7)
(br 198
(k2 6 12 0x1c4e1214b11139c9064fce2c7162bf1565f96263e2438a029914222d7e419c49b47c20a02b3272590eaa12593908520c977f25291e543c50b895a459a643ec30cb30d3f296a20b341d458e5467325)
(k2 4 7 0xf142aa2bcec5890c378c9499)))))
(k2 6 9 0x13ef1254a54044ab85e25092a749796060227e3253e734d050a02c3202f3a6b1487a329c94a3fc7d97661b84f39f89927cab3849ca955e1970130c9f4e5ef5d))))))
(br 127
(br 75
(br 97
(k2 6 9 0x3a54b45d5b0ee56ad956e31c67712a8cb5c466569b0f174a5e7b9631d07b16e964597b74a56466b62658b13)
(k2 6 14 0xb98ca068ba1ed544cad0a589a067db1c62a7c639e6d71aeab18aaf256465c68b9e63b626cd19ab1))
(br 82
(k2 6 11 0x13125245d568ecb496a3b3719655973231868e9f696a0c21d069697d7dc3d0691996a19c632cee7491e3a5015c9297da3474ac246e624c61e80931262e931cb923e3af1)
(br 145
(br 47
(k2 6 11 0x2ad0e6b996bb284a714ed52b4cd27a7492a519da5d9aa53ae451b141071722f7126529458d73f54b4a55620d76c3)
(br 97
(k2 4 8 0x252ab234773c4559fc33aec94abc7b)
(k2 6 11 0x28c953a5564f89d3c47b1563da349558b2c4fa84f6952e54b559e654dc208e9558aec509767da6258b544e5194a5566a95a2ad193ed5e58b3498834cc5aac5)))
(br 152
(k2 6 12 0xab1e31d3ed0f21efd32d1b314bb789c29b8d58c9f63f49d558ab5897c5591d19661c6d19789f646c95879426d)
(k2 6 11 0x4b4cd4bc9d8c395a5f1911f0314f1b2332925b271ee5a80a2e94a4e78a367da3a30c1b5ab390f74f2c458bdc3da7c3dbb6333f)))))
(br 112
(br 135
(br 152
(k2 5 10 0x639574b354ad04aa7696c318687162bb1868dafc3c59661cbc4a8daa695a2ed42555fb59)
(k2 6 11 0x4e44eab2566d2fd2262e4ab48eb32d05ca9555496b34d246b48f6f112d52d44b795121cbf969e21ed729d58c368349699d51ac85ccb4d53c5164e63a9714d4397f01))
(br 137
(k2 6 11 0x2d296ae425ad579aec04165994ad082b91727b9693991a5c4c923569234292abf1aa8348c91cfd5552c870f69712f372fd86202c3354fb2ed26a1)
(k2 5 10 0x47e4661a3b032472949d251295f92b2ede2818a5a56c3508a180c5c61a0680bdcfb1f71b)))
(br 118
(br 135
(k2 6 12 0x16659a9a0852aa1b894d40840dc5d6684d558c64b49d751059a86a22063258c94a8a732d0b350a5b59)
(k2 6 10 0xc32e63e5f9d32352d3711d6194215bb0d3d3f96893a8ab8ca4b19193325a9fd3d3752cf78cc4c27ea18cc6c918b0c8e069697b8c8bf7b93f17))
(br 121
(br 102
(k2 5 9 0x4b48d6a92d61aa3134c51b0ab94c0c4b5021444eb551b1d6630f)
(br 137
(k2 5 8 0x48daafb1716ac3c3ee5aa5232c31012475a61a3430d665c94a9730daa3a8f69f92e91926a1)
(br 74
(k2 4 6 0x10343c8fd9d614048791a34c644c6d359)
(br 81
(k2 5 8 0x1171920aa30325afb2324e44196c048cd9c9fa3a8cace2520759)
(k2 6 10 0x4048d3f4fb25e965ca1eb96a8a13ed8a52cc5208c59794b21efb4bd8e1c70f61a1c4c5254650e7dd9c2b2566a30f4bc8d46d0e8b898c3dfa4f)))))
(br 106
(br 135
(k2 5 10 0xb48cdb896319979624bd9a4acce8dcc55904ab0cbb989632325f39061a566258a5b512271d)
(k2 6 11 0x12f27d234ed478cbec4a647173dc91a84b194847e4729b09239ca5e465238b88fca6a3032331d1f658450ac29dce4b1919171868bacc7b2c4eb48e3313))
(br 139
(br 79
(k2 5 6 0x235968320d2ec54ba4662ae4419e2a513f40a84eb)
(k2 6 14 0x40d1b20c87b8d135592e23ad22969a9f8da75ae4959564590f75e2444e5a25c678797e205614057220632cb196759ac808d61ae3ab7bdc5597e509e2899fa853323f6567b9d281a2723))
(k2 6 9 0x5597f312271923292a26b10e289a5b51226fd3c449432b2c52a6d62132972cd4f48d7f0f296989d701))))))))
(br 128
(br 98
(br 100
(br 86
(k2 4 4 0x26c6d2bd7e5793aeb13a97)
(br 150
(k2 4 7 0x619ce9d23c52bcc79d14b0a16f127f1d)
(br 38
(k2 5 6 0xcb8ebac276626d0bb36a3b3f23a1d66297274f7a68ca8e9e2a5)
(br 30
(k2 4 7 0x4e9e3314fd1e7f32d3a57bac9713aa50d26d)
(br 6
(k2 5 6 0x4c4eb2bd4d23b1347436cc4829d1313688ea75d62d0411b53a788c2a5)
(k2 6 11 0x3dc69a68823ce627b10c1946265bac2da8120a5c3888bd8471208c0d34c0a9b5d4c4d26d1e220a209946d4ea8aa50cb30dee75c743484454b4d4c4da8e8311b51d32dd62d))))))
(br 97
(br 78
(k2 5 10 0x222b32e4690d34d4c51d17e9917e2fd32eb167051051b46619481208baa5)
(k2 6 12 0x1b436a043dcdaf10da2528a509e282dd43684d5b4b9ad8739e3771321e8db5b5286d3c4812e69b2d17248a04693dd312e4da3ac9a5b47a1676d9684d4cd747f84328a8b759731d))
(br 115
(k2 6 11 0x88a2e276333f4c44464f1396a049d368ea123051e85b60b5d2ea4c3acba3ac74578ca5991342c57bcc26e0a7bace5a748b32e8a09763a21ca7a54e917576a513ead)
(br 127
(k2 6 14 0x2264ba6eb989ac285cb5277dab68791778a3aa513e4154a5da1617744e5ab6a9527465f73f1e33113aeb)
(k2 6 10 0x45d112ce5a829e21472d3289f42d068e89fa6a948e9053c54a1f73f4f8b92969a7b0f137906a0cc44ca0aeb)))))
(br 126
(br 82
(br 50
(br 92
(k2 5 8 0x3ed2a69bccb4f10cf969376325b3f1464aa2c89a740e48a2e866749028d)
(k2 6 10 0x30c85b2cd7146c91eec33248f6b8c333ca3658d74a90b3cdc6370952ad868312ac76b885b5d761dcc920d9619ecb4790f3cdc76f1766499f3b))
(k2 6 13 0x234b93a5413c46192e55b0ce79685d16f33b123d638ab2ed1a2ede23a59e0c4595d8d24b5868d29e0c4baf11b4615ca54b090ba0a1e7dc9461911a091743dcf3d18632d1ec9))
(br 74
(br 112
(k2 5 9 0x4c6825067e4eb1c5599459a8419556b91566b8a15c97ec303dae4cacf)
(k2 6 10 0xb923411ab988966c31318f8b26ba6297619a42e85d61a9e4991ae7131739d4156bd8c489d3d394688248b3c2ede6619313ccd299))
(br 66
(k2 6 10 0x3dcfc31cbf3db9c504dabf1b43d28662e114279d34979ce8ba2285a9a5f044d7e7b4767ec905d73acc738879e2b9384873389b2e4e13c516649eecf)
(br 146
(k2 3 3 0x1029d1d4c9)
(br 86
(k2 5 6 0x126e75c4cacf09332b84234ca350c7679c2750fb31c8f6789d1c27523d2ec9)
(br 70
(k2 6 9 0x324bf0d6538ab3ccca2e4914fc6a3aa5c5c899aacf39f9ec538e940ae26525b1322f3d5c8ea47b3c5c9e6558b9678eb4d)
(k2 6 12 0x9b349723a8e11a8699e94e9709fa62439348a4c46a6d1427b0bf20d86559e61d57e209eec339cab4b9312e4f62ae7e1ed92651024c8ba2c8eab3)))))))
(br 130
(br 78
(k2 6 12 0x254d2972958675b8c61abc63861a6d2a929139eacc70a9c20d8608f52ddc61bacca186652e8c930e7a29672ababa96994534f4820cac09a545388e150b2ca2966c0932196c3758eb30dce51556bf)
(br 70
(k2 6 13 0x96a95c6a2b0cfb33c8f2222c9d671c9dd678b0ccf2ecee2bd1e1dc52abc6574b2c5da9c2a86195487678c348a849e9814aad45153f3d871cbdd60caeb1b5ce38d2ebf)
(br 54
(br 82
(k2 5 9 0xab25b4d4e57d718e39ea5496b2c9289cb2d251992a6531abaa7ebeadae9)
(k2 6 9 0x5c4ab3d0aa48ceceb302ffa693f0d2af3deba9511345ebaa6b842feba693dd2a70ada7509f9c295ae922b68692467a850e93856b2d))
(br 46
(br 66
(k2 3 5 0xeb4a9c34d5b4b5)
(br 174
(k2 4 7 0x176a688b6199e70a5470cb465)
(k2 6 13 0x2cc8b966e323cb50e1a692d5292d6794b2d25abf2d43baee66156bf20871d371a31d4529b5fd08b34c89998620d45990838d14a999e92d78a54719665a8552d67b6d)))
(k2 4 7 0x1f66538d4d11152a9a954fccf12ab3)))))
(br 90
(br 150
(br 103
(k2 5 11 0x3fca3438ae2fab4590775295a650878999661ae4568e1baa8423d2640932b31862357295)
(br 159
(k2 5 11 0xb92f9423d9d2529c6bb25c2ed137f8e379b5c2e5c2b31cebf)
(k2 6 9 0x39cf342d190c3a9a5713041195ef7721cda5dd110cb7ba644da1c9a0cab92ea942b6f34457761847934ad4757770acc8e9551949536852994ba7b)))
(br 142
(br 123
(k2 5 8 0x659ea4a32865a8cc489cfc929669e8cacf262369361b5862e99e71136ad)
(k2 6 10 0x26662f14ccad49d469e8ad2e8654c6a25512797a6667267131c253b3cb32e546978a73cca5386263cdae1ac75a8cf164cfc3ad86bf))
(k2 5 7 0x40a226d22f173dcda8fa1ee103945dc25d4eaad0cf5c91f45d5d43dc23854a5d)))
(br 74
(k2 3 3 0x1c2eb34b2519)
(br 86
(k2 6 12 0x12ee73241e66d98c944ca76c9384cb8e9fe28de65c976eb1e6b304b5ce758e9328c847c74f723aa321d2d648e1508359748f3a51acf)
(k2 6 10 0xbb30cc9164b30ab32986f72ad32c32cd13215ae4106199232aacff7bb2c51ae40bb26aae82aa9712e4b8b0c85cc5e232d1ae90ab4f56631d1e4f5ae44ce9328a32ccf13a463a3c61b5cee2ad965d)))))))
(br 116
(br 130
(br 72
(br 118
(k2 4 5 0xc78598e8d9fec307fc652abb)
(k2 6 14 0x5598e329428d1b42e91acf17f3d29abb03d9661e95556638cac302fafd1a750b117ec3142c7468ba850f17393ec5062b0cbb2c4f13691aa50672fec64595e1ff139c889dc562fd))
(br 82
(k2 6 11 0x19562a09635d5a67a4f49f88867789b40d44aac6e22c4bb2ce82565e23c586fd06d589e37d0338675d93357d74db6d1597893d47e22256a34d08127c9520d968d)
(br 162
(k2 5 9 0x5443b45b6d1a9d4174a7d1c834acb4652144b52ab5282fd)
(br 12
(k2 4 7 0xeb3b4aa6282d4aaec55a0c4da7c5a98a41)
(k2 6 11 0x2822d4ed5d98d8c881e36aa5505aa1204055057605b415467220c83591da15416d44b14457620a8e9cea44a96a41aaa0812864ebb28339106b3950c5209d62849b32d869f)))))
(br 126
(br 133
(br 152
(k2 5 6 0x24a91d2c675891644d328fd143dd6252c9c8e8bf61a3e5ca273f)
(br 160
(k2 5 8 0x2ad86a53dccd459eea2a3a52c8c52996668f6af2273f)
(k2 6 8 0x554235622c553aa98547de359236e2b4aaa5c6962c5cf39272a10cee78fa568ba05168d3a956a11c6b13de4611a915f848a1422ae4469d4a519667a55e361)))
(br 139
(k2 6 10 0x1590cd618b152d04294ca95a04bea44a0a845a64af11af5b52cad862ccad6792a9ba266388113961a2681a349f3b57214a812459761)
(k2 6 12 0xc34c51395a6eff3ec76c7ccf49d2539c3fe261ff1d96889bfe7e18713458677d8cf475ee33e3e514b9475da73c8c73a4703)))
(br 136
(br 102
(br 127
(k2 5 8 0x30a3bcac8d1dca55a87773cf495beca694ae30ee3a956469c719)
(k2 6 12 0x5f9571d245372df1b38dee0de5640d3ec30bf53e0640d8646e3a40e16898ab29656e7256eb07b4b84d9074728eb926e5ccac95ac7a328e5ce2467956b88ddce33e16fb))
(k2 6 15 0x3ec5c8bba05861fec39e8e752b142d69a9ec946297e5594155a953f25d374b5197f8f7679d6256ff7892b3fcc53de171d0ab2d5865ca16589ce8d0b93165a95))
(br 129
(k2 5 14 0xa0acd56639065fbb5172c4ff2e2e72d531216a52b4c5)
(br 127
(br 142
(br 102
(k2 4 9 0x7562972209854095b411c48ca45a1)
(k2 6 13 0x2d2a51864c8ab3c572835592e4d0a26d39d4a39c5d85593572658e762a950341156409e28d27ab8bb44294ab10eda0ab430c9b32e965c93f6297357d6554e3639d5b31))
(k2 5 12 0x7120467a56e291768a2235423ab34815168296897246ed588cf5689162c6531))
(br 120
(k2 4 9 0x6d5cc2c8d2551b4b5193dcc5)
(k2 6 15 0x3351d4ac3351b25e32a9a36a2d04a191bb48eac47bc9476a9b510914eddb611562964a58cc42371d11eed232811872d38dee3de4b133ac7ba3289c5c2e2e78ca1662a5afb)))))))
(br 140
(br 130
(br 98
(k2 5 7 0x81aea7a4fc453966b9c44e22c930c88b9cda61a9a64a7a91)
(br 113
(k2 6 11 0x4aaba8d1a46d19622c085a514e250a74a0962410a2d05114ea9a550d39504b9d68d888955894d50941208e36d14228f11286da1c672208b2aaa4acd)
(br 50
(k2 5 8 0x5749d272a2a74a2d7626276762b7397f8cb75bec2e8cb4693b3d)
(br 95
(k2 5 10 0xcd071286c6f766aad130955593aeb0eb4a9228d142ed0af3ac914aac44a9925153ac3)
(k2 6 9 0xab6693a71142ff089a36baa39436d5552566a7a514a13353afb1d67f8c709d9cbfc9ec6ca0d1488a35f695)))))
(br 118
(br 127
(k2 5 8 0x11b4fd0f0773c49ab91733d918b526d2ed725e951aead)
(br 121
(k2 4 5 0x3ad0f8db5572969ef13)
(k2 6 13 0x23cd728423ec21c6c2cd5598e46dae2fd4f1eceb9296135c8f89c2c8ebc461a164ac3c75a2687a82ad18630d7e87a2eb31ae1ae8fa9f231ce505aeeb0951d5567b186971aa96c4e16b9)))
(br 86
(k2 0 0 0x0)
(br 142
(k2 6 12 0x3fd370ff7b9e6c52227fbc4c378a8a7f98a42b2c7b9e2bf062bfd377b9d6cd18a789e6b916a8d0970cb31628b2268e25997e5c9e29d18ad5)
(br 78
(k2 6 15 0x3550b3fcfb27e4aa8a0a264b16623146a28ac52ca5a075ae964691152a31134111459a334c59284d94e59b34bf389311a4ca11a67b357311)
(br 150
(k2 6 9 0x21d9e58bec7d9a47f972c53da5df6d73edfe6798a59b3444c25cd65dae45cb15f6d51ae62bccf1)
(br 70
(k2 5 11 0x7db34334ebbdaca7bb8ccb1947da5c7fbadaa85956334977386abae0679ae4355727dad4f1)
(br 98
(k2 6 11 0x29a85206223ab0c4fb9c87b5427c7ba9ac90f74fbce226a9b4619cf5d0f73c49fa693430cd227cda27ceacd)
(br 136
(br 158
(k2 6 12 0x6042d4e37d8ba3fd72d51aa3d1aa9538d1b165f6255fe26e64a5451135ee5d5812a855bed223fd72cd16a739926d)
(br 102
(br 74
(k2 5 6 0x2e4cf30d7e7b9c63edd6c913971972d51aa1ddf6ff)
(k2 6 12 0xff1a433c4db9df67507b3a8755887a368baae8eb0fb759c6739fe3fceb6d0e7116e2ab8da33caaf71abadd6e743c75c2c4bbfc432def712e511aa29d626d20689b3c9a711ee8586068e71245f725))
(k2 1 0 0x14d)))
(k2 3 4 0xbb0bad59eabab5))))))))))
(br 98
(br 130
(br 146
(k2 5 9 0x5978b8c490de9d34b0cc909d3c5e664a7a66af2a51111c6f1285396193e5d)
(br 137
(k2 6 10 0x16d21e4eaceaa75b9c870aac44b2a519aa088da9ee79cde4284ba1cec338cf42f29d79a64bca7ac9)
(br 143
(k2 4 5 0x2dac9aa9eec339c5b4b2a50f1649873d)
(br 161
(k2 4 4 0x4cd04a5a0bed3927af1)
(k2 6 11 0x1591813fd86ac94152cf44ea7b552f2cd1518d89cc6d23446aa969414467afb061cde3646d2d5c569565f64de1e4dcfb94861d062f6d2b2b6bc5869d936578eb7d99a52888bedfecb)))))
(br 136
(br 152
(k2 5 10 0x719b71a268a530d3ac9186b53cca5c3cff0afc7626e7)
(br 176
(k2 6 11 0x3ec579865ca8a9d13a971eeba9ee97bec2ca54d74ae5aa51e22d2a512b2d094917baea979b40ff1ea95f6618c35a97e03d5290efb73b345d5f63fde2a893b3d)
(br 44
(br 158
(k2 5 7 0xc339cbf43c6abec39deeaaa1ea504ebdd4a78a3ac92ab03)
(k2 6 13 0xd51b5f60a52a30a965a24ca51b53a1f673a942eb0cc94bdb48ecfc52a4acd0f7648e378d342965a4ea3b550c903d1b52a66a965a5563a47e9b85))
(k2 6 9 0x11d23a4b56659ab6c34e92d66db53f14a30de27d8fb738e34f8fb6aae4ad9f644e7e4fe065c8974fca53c5ff3d1e20b561cfc5aacca5798f16a99325))))
(k2 5 10 0x13b2539cf33550b23f2d3dc798d5949928dbec619c6859ee96c5c4b5f6ff)))
(br 92
(br 126
(br 152
(br 78
(k2 4 8 0x10e8747e1e679f64fb84174ca78a94708a311)
(k2 6 9 0x13f355166abee7f1327f0b7d9168988b47dc222cd30f0d5508d532ca4429ab1d034a54d532832a5485aac4428cca4a89f8a345944010a46ab1ae1b488eb5de2a5))
(br 176
(br 137
(k2 5 11 0x25a969169732891b55433957cbf24688d55371aa4687b5292d88bec4685359)
(k2 6 14 0x42c59e172d3c48dacbeccd2fd3d4dd2b216d7217250a32cd596b97e9ec5c234d585a467fb8c6b9c622ccd7d97e38e7a9684bafd3d3365711))
(br 188
(k2 4 6 0x2aa89b85423886548ce571)
(br 156
(k2 5 14 0x3db84ed18487a2688b552a4fca24e8da38846c45023b4d54453f488d550d5571)
(k2 6 14 0x1e25357171845c4c44a144d2b3ece138ee29682555e2bd171127702575812b2e1d088578b3213f4686d234451293a2350a2352b113b71355087a7b5970da452c9447d96445c62864a495c329)))))
(br 125
(k2 6 15 0x2266694a08166b559a1a8da4acb4a0a94f10eb3559a52a36da1563ae564b59ecd2970a20c6d2552daa8668873a8da4d23496d556a0cf39cea6aafacd9885acfc5599ecd1ab7d2956d9293b11)
(br 113
(k2 4 8 0x141559aa75b352d4946ac0cf1)
(br 120
(k2 4 7 0xcf10e6194b0f92851a7b1d7fb5c76a171f)
(k2 6 12 0x12b66aaca388a06f305ab3d9a6a8555e7114f63a3ce1e85c4c59e22989aeff1fe5065250da551aa92970a83031772d494252d533e1eb0bce2609f919872544d2d85bb4cb)))))
(br 86
(br 113
(k2 1 0 0x131)
(br 126
(k2 6 11 0x324919c24993e11b1f678cf92b2c1c29389acc44dc28fcc4283135850b43d1f4b8972666245cf359b5ce18fa4e4c90f94a4a918871e6991c2cf236262c2a0c4d9273864c8c9733c67cc616fb)
(k2 4 8 0x40c94a47296bc8d0f2fe4a67966ed32cfb)))
(br 80
(br 130
(br 125
(k2 5 9 0x36d749d1c25fab29cb3563a8891b8ab256e82648fd70cf41749d1519fb34fd92e1446e836d)
(k2 6 8 0x186fd44e7e91b8c89acc89b2c719967ec7ca6a822b2e3a88e33c65238d66313133f63f3d19632d66275e325))
(br 126
(br 152
(k2 5 8 0x91b2cfb3fcbf22d0a4a93b0f0879d50b291f6d50db0b)
(k2 6 11 0x4f4d72fe266b92559c5c65c0c9ebed1f43c6b891b2ced9290b7d8ff35626915140db253568249652b0b34659416b848e8296a7e5fc4d0f70941719e355))
(k2 5 12 0x3ec2fdae87d4616d74fccf2cd039283fdaf293c67aed1c3311e2d51e32d)))
(br 74
(br 146
(br 113
(k2 5 7 0x3f4545621d76978a83052ccb2a694a2aac311031648c2cd)
(br 107
(k2 5 10 0x2fdc28b98685bf4b132448d92a0a1e43d2347cf745de2ed2d43499a3347a335d63349a528bb11)
(br 101
(k2 5 12 0x1fa41682a8ac485cc443ec69899d7522dfa75b845893170992f11e2b51053693b110ab70a22cd)
(k2 6 10 0x4149ea7a5f9b60a445e24153a504bf2d59afb10b588bf82863c4dc2fd13aa0bb40f6c90ca64b3c64b547eac5f6a7))))
(br 120
(k2 4 6 0x2cdaafb4c498b5c98a0abf156e3)
(br 118
(k2 2 1 0x41541)
(br 112
(k2 6 8 0x99227315990f30dae21f3135d7e1164ec4cbcc7d964c4bfb0bf4cd44cfd5f8bf1f6aacc5662fcc36b8d7b0864cc59711)
(br 150
(k2 0 0 0x0)
(br 126
(br 156
(k2 0 0 0x0)
(br 170
(k2 4 4 0x11159bcdae42d97312824c5f723)
(k2 6 12 0x2569b97e4c61ed722298898b0d7f134ad0f47d031e66ac4c0dd7f0b988858590f6a89932865358f71ecc6f24691182bec3fe1e5050f8891182b8c17f1332c85b5d1f98ac246a0b59)))
(br 136
(br 90
(k2 3 4 0x3ee6265b3555)
(br 170
(k2 2 2 0x914c4a5)
(br 130
(k2 4 7 0xfb7594a7da36591f71f32c3ed9313)
(br 176
(k2 4 7 0x282d74dce355b3485afce7)
(k2 6 9 0x1673138c7b9f6be8f71e7413566253a7afb3692e75b5c7bb8d92cd19a192cd98a743344399a7b7185059afb98a943cdae659c61aa711aa514f76487a32cc466a35f76d)))))
(k2 4 6 0x5946a82b11f69156471))))))))
(br 107
(k2 5 10 0x47662fd3cc91d4561aa95187ab29485fc3de2ed2d48e931668ab758ea4296711)
(k2 6 13 0xfb0d54c429d6a418b564b34bf7d8d52cdc711474b388811a894e5f8ba30c589c6b329cbf4e9593a8eb428bf38e2619a8f26d132fd6b0519ab09e2336621c7314293189bf454592ed)))))))))))
(br 89
(br 74
(br 118
(br 122
(br 130
(k2 5 8 0x27aa9ac491204495c23fa84a09c248abc20682508fe70a0c99)
(k2 6 11 0x8ca5aa125ca0aacbf6a92e3557e4793d558b7c65235c917638d589923a99198dc248c8f357c752ae822e5414b5024654136863588bb509330f))
(br 116
(br 132
(k2 6 11 0x25e8273ad22915658a82652832d414b7a6e8d86b19156990e72ac832658ead04f9fe560dab1264ca50632a1)
(k2 5 13 0x5a45099aa18ba82fd4b445dfae722e81bbc285fb134948ac6c30d362c5225ac147ea2ef719f19))
(br 119
(k2 6 9 0x19a709152fe630344e2a5fa46a094187a5afd226f721e89c643ce2e8ca0654e261573745d0f8d97f09)
(br 107
(k2 6 13 0x43c8f9e2226e15097ea1369e2b153c8da6e4b050a8cf60b1720af34c52d4548984c9c6aa505555684c9941fd62a1506625cc24172c32fd372049989a1e43e564ad3184889cc51f8a9254f62efd)
(br 101
(k2 6 11 0x26e8fa1296a84ab2d4f13dc9ec148b870ac4a182a272513aa7ac698a7675a2615a4dd0b6928cb931d1b849e319)
(k2 6 14 0x329424dcbf98a82fd3dcaaa622fd42148b9a0c247ecb50520a39daa47c4c6aa74b7aac20d7f37246c784a36789e71922a7ec7c7e9ee8ca0b25))))))
(br 112
(br 126
(br 137
(k2 6 13 0x936699e32972fb0a13d947231aaa1919e6499865b0f3919277dd2c2c66e6f0a5b566e61a0c7d8fb9b8d741099354de618f649afc2732361a5c35eaa4888f2767a2867305)
(br 122
(k2 3 5 0x4acc778c5d012fcfb)
(k2 6 13 0xc3142c350602f30e780c0c31e571f33ccd03cc7d177395678ae5230c34163e4153792b2c80a3ebf1095553d91a5e27b038fa624965627b09938a149ccf8089ec7d3119b2b2fc5fc0622fb)))
(br 102
(br 132
(k2 5 9 0x4ad555a6a6555aafb1e65fbbca3a367b89f77c64349ab410677d9e6a1)
(k2 6 14 0x2066aa728da2e88c64bf32c9587998ad26289353d56bb8de498de320d319233039d8d5aa91989bec156fb8c9deeb0a3c6df69ca2e75c947dbcc79a3315))
(br 86
(k2 5 12 0x494f555a1267a367a8cf3793e20d261cc836ac643ae3281b2c84926c1038c059eb5)
(br 78
(br 130
(k2 6 10 0x1069cc6441b14a3c7c7da4446c8dc646798a537da7c61c0480a731335c4234a368c9221ed0260913306c2106c1bea7af5)
(br 132
(k2 4 8 0x1c58a8c98ed5534cb444c1)
(k2 6 10 0x33906fb3ac8cbbc5598e8c9def30790f2c320602499bc3d1266720c911f635606798c9173ec34c651b4fb144e5ab1346c2ebdc5cb050119efb8cbd428f191196ac7d317da2e7b9eaf1)))
(br 158
(br 106
(k2 4 5 0xaea025d1e63288a023c8f425)
(br 46
(k2 6 13 0x89bdd15186b5419052d4f64b90545aac295562d20a5a9944548b54556939cc6085460a835aa2a2d4fe4154a23c8362cdc16ad73f9e64991e3d505458f548c6c5a8696293258bc48098ab9)
(br 54
(k2 6 11 0x8cc9602888e4993d47ac6c65a94f54f8e6c32fc73808fb3d63633cc1488ab6b88332c14415965fbc488ae413e8f1c8de52839b0c5f95e6e13e8f499115c86927de2c5)
(k2 5 9 0x264c3284351155ad34154b550c9488ae448ac46790532a942964af5))))
(br 54
(br 174
(br 122
(k2 4 5 0x24b0581ae67260c6482c9c639726a9e317)
(k2 6 12 0xa0b1480c251762c24f25ca62d5284f10d552c44509e3250721a5263dc648a9865c8b98c8e633d56789613c4c188ad4809252ad7e4dd8a4de3246537b0913639e305))
(k2 6 10 0x404fb6ad2cc5818fb8d9ef191271142452c54928f78d9d61ce6e305ea1ea9f3151e46d8f0504f9ecc362a4ab5))
(k2 5 9 0x444f71197db14b18c9428d96a88c0c8cc544e63301272808a12952305)))))))
(br 106
(br 136
(br 85
(k2 5 11 0x87a06e31b61e2b867af85943e8e172679c93efb3bc8c9de8327a7e93b0114af1)
(k2 6 13 0xb69f1947929ebf0f13eebe9d94a1e5013edf695a768c92b8096c834f8e73ed3b3d8f13ef063f586630fd404c61fb01618e323273c0475bbd3f170e78093b0da7eae53111920b347398e9b7d9e2cf))
(br 128
(br 139
(k2 6 7 0x27aa12ee1e73d5c399769fabc644f8715094d8ca732b14a7abc5271769639e355d4f4fd95858ce6fd3c6b62e67341)
(k2 6 11 0xe73d497c9d1907992a4e536330905d4edce0d8e77da727ec4c26ca5738369c93b1f0f28ca7e124ee06899272b6ca5051930cba1e5199289dd36721867ece47d8bb5d2334d2b63ef3))
(br 132
(br 125
(k2 5 10 0xe73128237282b91a48114a20d03711729893240904b89c41c4f2aaa83510c627e7655932b1)
(k2 6 12 0x1c697096a7c474bc5c7aaac3d52e798f555c8c369063098c185067f265ea389315e5552e5fb0f314a7a46adacb1312f21e5dc8ca37aa06bf096ae626e7))
(br 140
(k2 5 10 0xa5a5e3199e18df6918cd08ec718e2614371a8f0f8b84745e064bd36f5)
(br 126
(k2 6 12 0xa0cadea8f9e25ca731722e6385f48d4e778ef5ca5645ea30f0bb7aafc87a7a47e624f64efb13d3d49cbce1ee30f3a0a84b143dea5caaa272f5b0941ac8b93ee622469945d7f13)
(k2 6 14 0x45c3ec1fe727dcb4969e4832fe2678a628d87f194b1b48efa0943314e48bd44f10cf3ccfe209414c4da4cc9c5e6e22e682a8cb417d82309695f6624c5624c5e222f794c48263878c745e06f5))))))
(br 130
(br 78
(br 88
(k2 6 14 0x17f25054349ec69164224f4e21a6c2426aa489b4719f6411866ba84508825050a6082af5036a4509929417a8f520e842fd2236a73191ae3d596679c6f1)
(br 97
(k2 6 10 0x559ea84c10f620c048c93e91232f5119488bf1faa193901564a0a84f5a999e750e30821ec43013695e4f4af194e244cd746522690a1ac90620d225793d3491449d3d202790ba71444d2c5)
(k2 6 10 0x174c51d64f97e60b9c738d2a08916387a92283409ae7a975110bf488e4b536925102f542596ab02fd226d5593e659d4204af89a8a2847b1229f3c5eacf)))
(br 126
(br 88
(k2 4 6 0x1b484a6c848eac30dee3368823a5e2a51d291)
(k2 6 16 0x3cc2aa7a1ec2ec953d1583b4118e61976211fd4aa11c433cbb528a54f8e931a441419e975714e5613a542391142c26d508e9489d43ed9e659428108184d542aac3509d299))
(br 54
(br 158
(k2 6 13 0xe33c92238e02a514a5d186a133c4894a61aac34ad41c58650a643ce3673b0446df6558eb718ab73ac42ecbf6ba4e489eaf1)
(br 174
(k2 6 15 0x5d27d26c517e7ab045d1a51e329c663b0c464e9848c7348c74892578ac4cf0d2b51094649158aac58a64174f63f8ea379328ca84749611e2e953cca445c6284f17a8b1445363c58aa5)
(k2 6 10 0x15691202790eb80b1426d4a55c4488a64b5232294fe4ca840c6c33a8bac10e9639c6425ee3ee32465d6b10d252889d3c61b8dd20d2e9b08294fea1305ea2863e04d88441844d22c8f250a96032d)))
(br 150
(k2 6 10 0x132b13a4a12969a4ca7224c04738d2c5102790d2b50c17aada53dd2529015a97457a0626b153caf7a90616343788bb4c8a09863da94f780861d64a526460c258a3d)
(br 46
(k2 6 11 0x5798231abe5156b19294545eb271827f26420b0c69164af52841a3257954579c542285e218cc31c53239d1b60cf42be7a1c586124d2c5)
(k2 5 9 0x1e27b1bcf64294a4198c5f9869b042ac4aa4da643c4d2b51fc3f932a1))))))
(br 115
(br 90
(k2 5 8 0x3168a2aa74632ecf4696288a275031125ae9222f10699ea5b15)
(br 126
(k2 6 10 0x2a663bec529037db3c74ae4a1b0c7dcac8b9f72513d8ac7c2ed3d5298629656c733d0323ec3399117b850aeca54fc048892661a3ebf)
(k2 6 13 0xb92e9e33d0bf75831d5a9ea6d4a2b4ba14b3d62c5427c73408d3112221ea944454a6d628ba60901569632d0da5690127ac518b2752c9427c79c452514540c64f124d8a9d)))
(br 121
(br 82
(br 97
(k2 4 5 0x10163c3c37a855520d37)
(k2 6 10 0x3352d0daf1194ad19cc7456761e3896287de259a40565aa8639b45d3f5727b1224c4fd42542b08a180880a865a1f709454f587cbc7d9e26b853b8c815d8a15c8e335d9a9f))
(br 76
(k2 5 8 0xc77e8f596a845dab4f11f650c548aa7a889e2b525a4b56ac5)
(br 64
(br 97
(k2 5 11 0x212ab809eafd464c11eab91fb2521e7ab351512d80ad44456a878f2c5)
(k2 6 10 0x1553db34a0ae47e99acf1197a8f27dcbe22cf7aa5a334a17ea2a5a8f560976334a11df414645d2d57219b2753d3b244b926d8a9f))
(k2 6 13 0xcd1fa49515334d20bb852d52d3db0c669d44196a314b9629728a9745a934d23165a106c54e8ea156e36685d7ea7c314d23a86966a4c40572cf))))
(br 103
(br 136
(k2 5 10 0xf70b12d4fe8c9ec7f18c812959a334e219b2d4dbec5abc481a1e19463a6d3d7d9e2fd)
(k2 6 9 0x74c54f11157d8fb899d2fd163191ee8189da9e1e4662693bd5fa50a5a97a1e3d5e23d5031eafd4047abc5023c4f53f532264fd21ef1294ad4556317))
(br 136
(k2 5 9 0xb574c05151d6cd2a70f1d70938c4893e809aef72aa879562fe56a585ccae5afd)
(br 82
(k2 5 12 0x8f4f9e53e558a43f8f48787c55d2c5591c4f96c7acb487a0c55cdc55c8c7e93e49916a1)
(k2 6 10 0x4244ad629ebf47e8753ac3cff5f0ff471169935d62f51626906325ab95fc5c9fdea8a848e5761494f543dfa811ea4e94143dfb01))))))))))
(br 64
(br 98
(br 97
(br 128
(k2 6 9 0x264b91e52d8a9155aa32c2c741e49b4d93a5a4f972172b525ae14ba9a45de23c54a6d10f52d533c8b51e4ba4acf5232d5898f526dee52d2b3ad7e9d)
(br 129
(k2 5 7 0x5f5192331d5548e8978ca745f9ab1d4b89ab699632889114ea2a1ef11a68dab517ecd)
(k2 6 10 0x1eb193d57e2e65f0f3cccd3a4165e68dbdc7a9ce172f5969d23d51113f4ec648ed6427632f3495ee87c4c44de715)))
(br 106
(k2 6 11 0x971ce36863cb5f7131013d4da1763a9691d4650197901ac94123b0146626790f540532bf0fb2ea06809acf543c7abec418994b297035d480d9c80c3c4da33133c91340eb240cf1126f545d7e9d)
(br 112
(br 76
(k2 6 12 0x2032f4463a808de2d2229723b6d57480d3495a5a91a74a5a465f9749693a5352d88bec1bc7b9784d9693f05)
(br 82
(k2 5 7 0x1cef71014e9e44fa752f3d86d7395d96c143cb34f1)
(br 92
(k2 1 0 0x6d)
(br 102
(k2 3 3 0x222fb2449f)
(br 72
(k2 5 12 0x897c535346a289b4590b47512e9f13f1d1944d)
(k2 6 11 0x139414720e4f2aba743bc2ec056b1d13f39c53c153a3aa7c82934414f68986b4fadaab8f795a029f2747393e411c46513e830ca9720a4fa3c4fd356a6d))))))
(br 115
(k2 6 11 0x4653e89a5675a742be5a3ad3a4fa3ab51cc9b24e8e889d3d19ae9b49f475261d31d26a4481ae478844c826d3de5a3de3a19c3dc153a494f2475d210526cb4e927492a5)
(k2 6 12 0x134379b60b2f12f459233cbd4eb25ea54e85a2ea648ab342ea4c4cc741decd5a95e78852bdccd419369f)))))
(br 122
(br 106
(br 80
(k2 6 13 0x31d2589a82ae9198da74b398e95a1e19636175197dcb431d2789b344e8a789bb44ea5b1704ed7cc720e4aa69db0328291a1e2df418b932fd21e4ea32a697f01)
(br 92
(k2 5 8 0x13e3d9e53e53a82a3bec7d9944f9f641cb4424ca7da465383fc3d23a0a5c4b9da7d91328d0719)
(br 76
(k2 4 5 0x3857e78c051d4057e6790444e5b61)
(br 96
(k2 3 2 0xb30f21e9d)
(k2 6 14 0x5f8aa4166bec9acd1dd2e1046a7887dd85013788bc4d5952d0619b7f6187943d193c46f67820d057e9d1f63c91d5f8da7899a8509345d8e67994418417d9e2a5045d7f41256cf4e8bf5899a59)))))
(br 78
(br 80
(br 102
(k2 3 5 0x24a899549b3bc83)
(k2 6 14 0x551ecbe8c8f739708573f87b078424d85f58b3cd722e22c79a6efe11c9b67897a269c92c7edfdc248ced3f6a6c3186bf18617cf6a09ae5057e63a4c589fa7b8c32c47b3c97eab))
(br 44
(k2 6 11 0x13e4bbb479aaca50c63dcf3412fcf1bf97f1c88eaaea6c3061d063a3c8f18ba32b10a34ad062892b788b128cde48842cacfd3cb3c3c6823c52227d0705)
(br 32
(br 176
(k2 6 10 0x4c97f0546479bec2faac414bf3694c3ed9e5f8a67719667956a720a8b98e619464157e668679ed4130e268305f259f6538ee97)
(k2 6 10 0x9cc143d20341141619c29710567996669444060aa096218d9aab3c445cf338602c490a790d245d86589dabf19e33cf12ae726250b19))
(k2 6 10 0xc7334f32ad9a63a2f61105b0b843858f01122bf2c28087a78d857f202793c5a92ff792c2111a901a9b0c2ac82a0cfb4b6c2cf))))
(br 82
(br 142
(k2 4 7 0xf19694187a7e758fd91b0ccb)
(k2 6 14 0x31c3d98f0518e0cd8e34aae0a94a5e919b4385971707936bcc70ae4a691796b0c18e5a535361e47dba4f72732d3fb3c70a128992f504b10a161c8c9f32ce18b92f18f1328de6fd))
(br 102
(k2 6 10 0x14128291ae49309f1fd4296bb443d3e76926911fd2d89a12489f64261ecf1423b6beb10fd50a529183ba862e2850ac3082227410fea0c94835087208292a72419352210691284b305)
(br 92
(k2 5 6 0x4b942465e6c30dacf6199d56518e94f96275142e1)
(k2 6 12 0x2bd9e25d86a14741facf3b56260aaca8c3c30d6319076a4d62bf3c48ca44f38e8cf1da61d7d5d0f461bf5428525a18679a1496b3d4226a643284d9868510abf3854218667a844d4c9226d))))))
(br 116
(br 118
(k2 6 10 0x9498703206cd0cd50c5433542fd036bf6c28e8cd94a3285282329ceb93a8c1369321568c9d4655081ac64652856266c246b8b1849226093305)
(br 102
(k2 4 6 0xc367b3e229150433d4a852e43dd9ea1)
(br 126
(k2 6 9 0xbb2c646476827891750b0c5cb3c84c14992843549450d048ebc586226bb82917919f689e1429c949b67841b9c95c5cb932d050bbb0ae241b3ccaa5)
(k2 5 8 0x84a02ab1eef161c754d226cf0fb679ce5b58630e3b15))))
(br 128
(br 78
(br 95
(k2 4 7 0xe74752b579ce38d864db5475c1491)
(br 90
(k2 4 5 0x11d71a320f21d9591d1c482c3)
(k2 6 13 0x1e673e14a10556193461b8413586554619365e384c3898e151b540f2fd618d5b08ee8c8d447d13708aa84cb426a941cef74bd872503ba56e726841528e31d0fd70b2c7099653a8232daf05)))
(br 90
(br 142
(k2 5 7 0x9f1c64ac332c6a964c3b6afc739c29f8db5527e96a2ab9147968d58c93fac81d2e6824feaa41)
(k2 6 13 0xa110420a673892b1546d75a26a2db417656b6b865a30a5d28d721426d168745ca0aacc94b68f41065b55))
(br 80
(k2 5 12 0x8fcbd251b499534d5414f226e2630deea51741e54a829aa85)
(br 130
(k2 4 6 0xbbb0a82a692d639964d)
(k2 6 12 0x12e2ecbcda972bc39c9a9b3c8fd476262325d51b547525a1371d20d467880752bc2a4afd0e75c93f1d3c8c37ba940f47b9347952a440dad53869aae90a1e2a58e8a3968ba3a8e299)))))
(br 92
(br 140
(k2 5 7 0x10944ced36a0640dde2c52d7db55137dc7513798d55194176a5eb51aa85)
(br 146
(k2 6 9 0x73c0c36c2476c7476b2c658a166a1e28626fd212e318539d597e96a1b5aafb38444cfb19b035a94a334eb6aa3b11)
(br 170
(k2 6 12 0x1510f333d9a06d66beced6a91d52c252d1137696b2923ae107da26d5614da144a52d65a1f6d526c443299e8894228c797dcbcef1b43cac436c4c1e63a856a826b559a19ecd44caa355dafd)
(k2 6 10 0x354898ca50c4d4afd0da851fa528fd96c44b51238a86a9faf32683ecf25ae1622cd23e7ea26ed1418e9038aa221c6779ab371deed849154440db2d88a2ad522aa52d5f76d))))
(br 140
(br 80
(k2 6 8 0x10325b454ec2a9daa2c4cd724c9f30d6a8a83ac4dda1749d6ab848567c6c8de8537385da92a2b09)
(br 90
(k2 6 9 0xed559e9d2aca31c2b6956970e3b6a7c4762624e5e3851d7b82ea5dda51994768ed828caa68fb96e14b68389e3118e878c74619a465aea9b25)
(k2 6 15 0x3ac474da2a9c3055145fdb492c740d574306aa2fdaa2fe3a92c253a32a2a3a9c41094e9c5aa850659dcbf33d3a488414e28aa1e1c61278ac50a274cf194b22c5aaed)))
(br 80
(br 146
(k2 6 12 0x35d861e5c273bf54d0ca4d9b54a2e96a3ee9a424d75653b0535427de6106e1414f37d905658e17794f1e69b1c32b1f6b10a6c31ddfacd20a709fa3f4fb52bc4252d732ca0bbd9aed)
(k2 6 11 0x1052fcd7386264a63eed0cd82b8ce7252ef252f14b438420bb4ea2760a30d0a42470c4c42c14aa6a8919552b354a08da8547d9afd))
(k2 6 12 0x474c3889117099ab50a3093f438d9a899ae5f90b051055ab0415182b5d3a78bb442451474ed544f14eb540dacd2760ab1))))))))
(br 54
(br 82
(br 80
(br 112
(br 102
(k2 4 9 0x3ee368bc94459070947d3145513212ef)
(k2 6 11 0x1771b829fafb0cf176b9898cf82bd4b53bc2e4f3012268296ad708ac4d01459134bdea44d363d60a4053253522c72260cefb8287dc96128aa063ee02239decb))
(br 130
(br 35
(k2 5 12 0x19a1467144e90de49264791ec67962639fc28a9a9e907271eb2d1e6cd)
(br 63
(k2 5 7 0xcf6b976b1163531574119e5da7c5899e7509a7b)
(k2 6 12 0x4f449b2c92b5ce344c5dc953d195162ad0620ce63f54d3a86f22cf24f853174fd48932550ea2793e2f825a14993b8672885f458d71dcde19cf69b)))
(br 115
(k2 4 5 0xfd454797e95a7bc044d9fae9)
(br 88
(k2 3 4 0xfb3a4f13f523)
(k2 6 12 0x517d93e7f15d2f0ff170fe4726c31e263c9ee3d90938d9af32522b9e6ab22a4da2e0f29b7989b669eac313247c61884991332f27de627ca2334c355a82334c3948bb32cef2ae46fd)))))
(br 92
(br 88
(k2 4 9 0xcf1e2cf355f661a2c459ec9f1e29d39c85)
(br 46
(k2 5 12 0xb540d3d67c0cf5104d7418833da752f0ee899067f0fe28a5e9f11e67ba419de285)
(br 116
(k2 4 7 0x22dfb173ec78c44b510a47b9c4791651)
(br 151
(k2 4 7 0x8b7d92516658fb3384db848b3d9e45aa144f)
(k2 6 11 0x26c42b9c6520d0f0fe4050ab50ce17cd24914e7b4588b89822cfe339247b4189d1ed3e18e7f14d3d19c7b4d9e420ca232c7b354f2788944f62244dce559c240c795a9e24f)))))
(br 98
(br 60
(br 72
(k2 4 7 0x4c4ce4e85378c9473ba4cb1ecad)
(k2 6 11 0x3d62e5d4e8762b88b638214d88b20c04405e67b88b1dc7b20e0a1eef339d36f1106739441645f3cd1622cee22cf61ed3627506e11e2202772e882174a21cf31a7996236fb39d3b45cf33c5c293))
(br 72
(k2 5 7 0x4451b788f179c15231070f106fb31a899eeae96774b02e7)
(k2 6 11 0x13b0580a82355062122339174f7808512c9d298b9c404513550620a74c04de1114182a227d904194378cafb458fe39e1e610f30f3b0a030508b45e9ae920228a74d2f1)))
(br 86
(k2 6 11 0x27c49cbe02d5798ca5893efb16280b3c679ee335e6ab11d67a0279a0c46d2548d1f405137d94141b841e602479568f90163863c062633dd2e7)
(br 116
(k2 6 10 0x2268da3a88aeccd2023c8ca3c8b7173dd1b788b120af14a5232d4de93a6eeb3dd1348cb54189b3f5cec307982a465888f7387ee1d7156c4d1613ca36329fde2cf)
(br 122
(br 32
(k2 5 12 0x2acc720af10ee7f61a0a31daa79186cb18e45b84534f25116479a441ab013c4f22cb3c679e261)
(k2 6 12 0x2032731c661570134941386f217633244cb050f1618e10ca419e2911859ef7174829e28ba26bc9e430cf732a5e2ecc4678bb709aa3859633d561858659))
(k2 6 11 0x19e93c151d19e3cbf442ad47e97455b5c3ba56cb0cf3cb54bb0cf7ba7a978254c8b23dcd22ac558fe419a4e1186f7136591460a27a3bc14f71ce78c75224d)))))))
(br 76
(br 86
(k2 6 11 0x49d172fc5fc8daa8b97679a4c49ad47ab2c9f0d54596a8b9e6ab2c448b1c499565a91e3a94226c48a3cf2cf)
(br 80
(k2 5 11 0x9b1e2b51d43d99e4fa6c4db5d0a11cea1d5c238bb4989c282c542fddafd)
(br 122
(br 116
(k2 0 0 0x0)
(br 50
(k2 6 10 0x18694a829d3c44bdaa61cc44ea0ac125a98de498982ed09ecc53a4c5aa29d134f541bc848d860a3c844b084a7883f095223860a415822fe62354f23550a29)
(k2 6 12 0x12c27496539ec8f1dc6ab5477414f71e4964da2c5d93a0f25fb55161e66239091afd1313daa6f1d45fa14ed)))
(br 50
(k2 1 0 0xb5)
(br 26
(k2 4 11 0x71384f22fde21e682d530475215053a53d)
(br 14
(k2 4 5 0x17ed51e47516a80a144e96a829da71)
(br 20
(k2 4 11 0x384f25f92d5a87b829823a84d4e90a029d301)
(br 170
(k2 5 10 0x79a74cf44d3626e5e7191d5fb5438c145aba4ed0912d49a7e9d242cf405)
(k2 6 13 0x6b38c9d3d92217ed51ad166aa6cbf414fd44437a751e3a83cb550508eb51e25aa6cef0118680a14ed17e30ce31c2bf096775a9fa02a796a80a30dd271)))))))))
(br 88
(br 86
(k2 6 14 0x1cf150912159f0931df667a067ba5a9799a91c6517122e9024cef50c9612466060ab92c24928f78cc6c5fca5f696849612fb44dfae10fd3dd0370a1e4bc740778ca4d15136797d9c63edded5)
(br 78
(k2 6 11 0x43e7afd4b46b9c284c1438a7ca135cfe30cf6186a126d1648c94154c35096476a3a329098292e35d423b5231921238a32213196acc43b4fe618fefd49477508ed4d88b4b8653f63a114f21e522b9)
(br 58
(k2 2 2 0x9133519)
(br 106
(k2 6 9 0x4d86727d2e791731d3346a21271aa8b3190977e90a4d9345ccc42ed261f6b94b99438526779e325)
(br 118
(k2 5 13 0x74a5c2c91345cfe38b5cc3428854b976a1085668e29f1569b0329c50a930854b9ce2e55691)
(k2 6 11 0x931364b9f6a123a8b1424d0fb50a0a5912e50a14b9142618fb70ce55582a8450cc497142856691d425d222ca15cbf41e59a91))))))
(br 73
(br 80
(br 112
(k2 6 11 0x7e9254d1c47ec15253b43ccae4fb346698e4e96a1289ea760a505ea3d4b51eced1faad32944898ae55116ab31c2aa76820aaad73856b9ce2334f644cf5405865d061bd4f7414fd4ea4a5a95a75)
(k2 6 11 0x274f333682335ea39ca2389363f8e7282c37e8515a8511495522aa9ea2e9097e8fe9d3ac143cc9111365b5cc33d4389753a0fe570feab6686b9fc33a6c4dc6c4ebbceaed))
(br 86
(br 58
(k2 5 11 0x19a60ad4832fd1e32d3ae1182e71ceab0e7334bf3498255ca42ae02cf)
(k2 6 14 0x39c404cd424e220b54488fb7b91b5f8913ed22388829d233290671b0e239d22570774e9a420b5460a3e261aa48c659ae11ce85))
(br 78
(br 56
(k2 6 13 0xe43c889b86da7911839ab8f6d50f25113f251c2fd0a28cbb48c89f39ca23842a0a27b1692276c143153dab901b68395b64a20c793d8532fd225d)
(br 50
(k2 4 5 0xed414ce510a2c518a45)
(br 98
(k2 6 9 0x5d06f7397e288e73c86f4f9a48c8d23c9e2d50d31979a020df0127e0a13f059e8513588344d22355e64920c899063303b7d1373b244f2e1)
(k2 6 10 0xfe12dc23855e791565d09639182510ea5f8b586609d602354727687a9fcba26ca259059385e22787970db4105e2708e40f2d520e643060a7082b411edea69041a0a413ecf11e4bf7a86a91))))
(br 72
(k2 6 13 0x5970ca471708d2c73c4629e28d877053f48da5278bd44d9ea749d466a14ed18ec10451c59aab1c265)
(k2 6 14 0x2ac136e11a4ab4dcb271883013c8202e73ca3ce32acea0f282b0dd232ad43a536ed08e9e56a628cad50d2748c2cd1da71)))))
(br 79
(br 86
(k2 5 11 0x3de069d7b89d1ca0d2f334770fe4199e709d4419c2690c17099e8f12f3cb54308d285)
(br 72
(k2 6 11 0x55bd4590e63c9c5ee60a0a2093a809d275073508a17a9e27ea141d275769ea88ae410aab339ee3d60a4b8e93d4f2cd0e139c963dc9739c72c5)
(br 66
(k2 6 12 0xe998a12a146482a3d822ebd45084da85da749d461bf41c49e9a42d82a62b516a7ac7408aed1247350b3474c4466b545a986c5)
(br 78
(k2 6 12 0x3dcc323ce1144e234972b50e2ab05d2c9bc4799e1648f6187f389e41acf21e4e22e4ee62a5c828a78bb05404e2629531e5ea5c879174388712e9c22c85d3cc1439172459e90135cf51e4c533dee83)
(k2 6 14 0xe141a0250a0d865d8f64d8d5384a13fad4779c67a9d2cd0c3106a15a9d27a9da753141aa47936795ab04088974752026f3851e79119222fb3ca7a74a0d6ab91da2e9c23c9aa628ea97)))))
(br 85
(br 80
(br 118
(k2 6 11 0x114334e22e4bf8c9de8b26c334f52e8cd28a44145ea7f08a5f945367e8bf778de388453f8ba851ae48b84429224d87f26d7e3d50675)
(k2 6 12 0x1d4f520c7b22d157090a5d0ea619ce1692c1edc24e9ea450457088b5f9bcaaa4a3f8274e2913f466a2cba1749d7088b378757a90b050f570845669fa51))
(br 78
(br 60
(k2 6 11 0x134e11053641c05191861a63a828f16a89b2887f105c2f508a7a86a56a443a8ba59194405c26192271)
(k2 6 10 0x61b8434a22708c176853a45961e2f51231967bdc494929ece20eaaa18c697a87f244712691932c142c9fc7126daa489063a9194042c9d60a1ae8c9c5dabf))
(br 72
(k2 6 8 0x5cbb60a8c9727da370fa0d0633052368cca5ea3edc2cd1ea5cbf4798fd2b872bf13c1c88b2bbdc6b045308ae35975c2ad)
(k2 6 11 0x1010b23a8e28f20c4799466a9c80936d514483018e9d4f2474c226ce225dc2ad11e3295ac11c23a8fe33906ac99a53ae424aed4d9aa668889e6988e2cd5c86aae4f74b85ca9d161d49b39d5a85))))
(br 97
(br 80
(k2 6 9 0x1ac4da0b593f5413dbb426cf72913d0d45d3d43d8ba2d4e99ae10f52d5c23b5fa1da913d89d4d8e126d2e2e50a75)
(br 78
(br 52
(k2 6 10 0x414e126c9b0124aed164b5096268795c8b9385361fcb2f5414673cd1e2c8f61fd363c4e14584788922c5)
(k2 6 10 0x1011da708ba1c223cbb131d492b9080a0a75609645c9bc4b708d51ec22318e13a8385ea7535511209e492a02910ba1c65d5a8ca419aa71))
(k2 6 11 0x348e44b304cd2d4b90755c98a3898204b629d5223c4b516ab93b4c13496ab53db84c1334632e4d516a753c8339fcde9b)))
(br 52
(k2 3 3 0x13ae72fc79)
(br 103
(br 86
(k2 2 2 0x7db84a1)
(br 90
(k2 5 11 0x3aae542308e2284f231a0c3aa3c50a9c6f17285)
(k2 6 12 0x709064da843c8cef5489193ece2769c2a1164ea1053d87b7aa84ba1d47131850b84de11d3add5255846f769fb131ea795ca7438b543b5428505146c57508eacd)))
(k2 4 7 0x7f3348322c8f1e44eabca7))))))))))
(br 44
(br 82
(br 65
(br 122
(k2 5 9 0x1e8f32d3141e98c96936bb5d70b1a429de62cf48b9aefd21f1d141208a2489569d)
(br 50
(k2 4 4 0x122c54453ab9172fd09d629c23d)
(br 59
(k2 5 9 0x172fd154d7a29aa175724e8e143e9b01172cb1cee91aa4e8e7488ae5cb144e9aa3497263)
(k2 6 8 0x11d44c89bf43149d3f4f33d0e762bdc62b343c9d25b572aa986911fa791fae93367a3f69e3f47ecf4cd4554241))))
(br 66
(k2 6 11 0xa2ab4144dca27387aa0a1f1d19a4e9fa51444e7504ab1566ac063a3a4ad406ea309e420ad429dfa82aeaa1)
(br 72
(k2 6 11 0xcf33556619cc55c3d050732ba841ed56690a13cdf62861e2860a7718a30dfa5693a5db9c2ba6e194f37d8e13ece60cb2987867bf4cd828cf315014e89d315ce174e730d1d32c70b355679)
(br 69
(k2 6 13 0xfd7ba841bccf39c37ac4513abed052ac7995a62926772bc3da9ce715a8095dfa19e6698b2f14e5a39e3a559e414389144f27788e1d45d996809e4cd70941629747798a69202629729d)
(k2 6 14 0x2d52daf9014e901208e7579414041ecb58a2bdfa13ae72ae3a1c25d4b49d3a56a791a47da3c329cc5788daecf25a91e4d9ec334b5479763d4b14e8f2628e757893334f675)))))
(br 88
(br 102
(k2 6 12 0x1226aa22cf232e102b2becf3cc3d1945ebebaa2a3de22245da4548cc44f57daac559fa7bc740aebe20c141582b3a8822b8fd56a3a5ca5c2742b95a8b3c85d1ec791fce2a1)
(br 106
(k2 6 11 0x7d8ba710bf37bd5113c4eb3499e9d184bee1479724f9263d53a274e6568ad4d8f52a9e41e5364795a65)
(br 122
(br 175
(br 60
(k2 4 7 0x7b92ec32b456ca51738505)
(k2 6 13 0x1dcf7678ee829da911bc4b9d4378ca89994752b64a19e752747620a9d2aced658755c9fc7b0e63a92e4e839a74913289d619744b98418305182c31da5d4e95a40d13709a40ea7f4e95aa1))
(br 43
(k2 4 5 0x8ba75867e9c31d0fb4eb3cf1)
(br 32
(k2 2 1 0x3b4eaad)
(k2 6 13 0x414fd19ecf2b525304f2308d2709db1d012a759e2aa0a2b5da9119e156569e40a93a9113a753f63a5d0b4c15e2609da6524a82855c945fc4e3a0f2769871d384ba1563a93b1d15878a0a15a74cba1))))
(br 126
(k2 6 13 0x79245c2ad41461922568d44e9542297439854619d456987750cf5690415c914ebb43cc7461922f1)
(k2 6 10 0xfb8a88ac0ddaad20656a74f110356a2b1d0a14ec14679da233054753a2b4aeba9e215a9d285da2ed7c5695cf121f1d928e73b62a65)))))
(br 85
(br 78
(br 130
(k2 5 9 0x1058719404c13a8c63f8ce634047f2e8f51c8bf38a0c3d4baf12021eb25404bf788918c88269)
(k2 6 10 0xcd08ebd586750eae733d113c5113c89eb0e02136bf50880b0ce23ce02c33d4853ae960fb8cc459a23280936bf222cd24cd2d517e849098b8f57ba323d61eed))
(br 86
(k2 5 12 0x2125fa06778bf7a9ae67996ed19af31e63a9a422ce2d519a7b877cf61222cfb2849323e32e1)
(br 80
(k2 6 10 0x7145906338e61c4f25d136778fe4121f5f08af1455da850ed1eacd4289a384cd388cd2a93d32b5439cf51350a75)
(br 72
(k2 5 10 0x2ebd4514446945622429c27690f7a83fa32834960acd1da551ea651dab9)
(k2 6 11 0x8089a793a4690ba23ab50baf553430d06637a9de4dbb50ac1076ad44d428ba3a9c474b3426d3d20c855a85d7a9da1e59a214e2b9)))))
(br 79
(br 66
(k2 6 9 0xcf2d54266986834e89d78c1511208ba4e89d3491178b8c41274833c60af30738492275b9c4ba3d195a95f50941248c1418974e8cb78bb4142ef668f54e98a0ba7960946d5)
(br 72
(k2 4 6 0x11176a7466c14690d2c538455)
(br 78
(k2 6 9 0x20ab50d647a0a6f20a35d6a7d8b53a9fc3b47544434c14fe971dd0538a562098a7a97283101335aa5a8d5228ea3360a79)
(k2 6 13 0x969aa2ec04e90ed4145d5a9ea6a9412d4f2a10e1509ea30b34c5136b53ec5b1bc973a83ab0526385423c9aaad10611d334ea2e9416a906b53c92eb91da4792669))))
(br 73
(br 78
(br 106
(k2 4 7 0x692fcc34e4a11e417e693b86cb5)
(br 118
(k2 5 9 0x4b0664bb2cb509650afc32d42618d4658e27796a0a84a62929423897ec119682a26cf)
(k2 6 12 0x1a4e717f258c9a465284f5618a21013d4bac32458b0518a61c742460a7ab3c5f8f71af0549d1725c98ca480b9d863d59e39e227505d44c62c04fb33dcef3)))
(br 86
(k2 6 11 0x32a4475a08fda991e465cee133c488922445f9975f3295e2151e23eeaed0b5708e15f99e73c741dd7ed5)
(k2 6 11 0x10f32b5450974f2385dab50ea5a984691aa7116a8e9ea768aa388eac11361d29b5a92e8505d42b147090a91)))
(br 52
(k2 6 13 0x2447892e48982ed1d4af45d29354f53b57e329111bc7ba44411949298a5fa02f18290520af522ccd4b838c156a9d0c34d922388ea7b018abf45a7485454ed2e5865a95ae7186e1)
(br 97
(br 49
(k2 5 13 0x20c433a8ca398f21d4fe4da745a93a851ec41abc609723ca5c91)
(br 72
(k2 2 1 0x1da85)
(br 58
(k2 6 14 0xb54a4e28e8b5108ca208f2232c13f5ea9d16aaf13a3ca6ccd314958ae398f2428ee21536214f6a1142284b54e9d2b9)
(k2 6 14 0x3843c479c05aa3c60a608c132a74169ec669fa6518445134551e43db35163b56a4d8834153a4ba841aa9b1754285))))
(br 103
(br 72
(k2 2 1 0xbacd)
(br 55
(k2 4 6 0x8b3da84a323c4ea6cad)
(br 49
(k2 3 3 0x51c453a2b53675)
(br 43
(k2 4 6 0x16aa13855a4e97220d42750ea8b)
(k2 6 11 0x1e426d0a3296aa1275726689d5a89d5689d578508f27f0bee71ed361ea9d518b9458e72d420ce288a747b479d4769726a99a0f6a12e8755a8753c95a13a9b1fc711750a51)))))
(k2 5 8 0xbf0cd519fab948ccecd39d42304b94da1420ce11fd424d8bf429e422d4271)))))))))
(br 14
(br 76
(br 98
(br 121
(k2 5 9 0x44e62bcc3d111f6832d43856b1d14e5ac0488982b0a0305)
(br 97
(k2 5 8 0x1ee849d6bf0e15fbd45fc0480c14184e17a91d7489d8089d82a5c74a0a27602b5)
(k2 6 11 0x349311a646f51cc9b42480a0a7da7b414752d0be77ad62e44c7dc6ea62a705475099180f25f4b9be5ee109370a2ea510a479229f)))
(br 86
(k2 6 12 0x65bb4631da93142a52464985770afc4b97676ac49f08b384915fa2e5aaac45e2697bcc7696252b1c588459c4691ea835fb5423cf57d9560aa7a9e5225087bc04cb3d42b9e506cf)
(br 122
(br 78
(br 103
(k2 3 3 0x3c489b8522709e2fd)
(br 26
(k2 4 10 0x1e52d808924890a2a8a2416a44b60361)
(k2 6 12 0xcb70a0c5107517d86971349104d61a143858630cc64c5e63bc9a790831c2c3244f1b08221fac36ba62650ea779c2558650e449144850722a9d506c1354195da4060a1a5aabf)))
(br 118
(k2 5 10 0xc17094275262510ea69124910ea610c65d13455)
(k2 6 11 0x1044d9e9053a4c677936554793c46aa8461956f37e8678a4a0b54f10d63a851fa0ab3d262fd2c5aa5c4ba355318e8ea65032d748ea149aa695d30ce12e906c3194fb3c4a13cc79aece1355faa5)))
(br 116
(k2 5 10 0x12d5ac145d474ab2d5865d9faa5186b111744dfacf16aed)
(br 56
(k2 5 12 0x2aa6a8d57886a2294296a3a828eb0109b3abb40bf709ae4c52b6192bc2a0e02b5)
(br 158
(k2 6 12 0xadb0d0a58bf480a84c3194698297667a3aa53b4126a114285828ca8ead42954331042c049a308ca70a527690178a3ad5)
(br 176
(k2 2 1 0x4053b2d)
(br 170
(k2 5 7 0x1da84a849d41476cc51d0d550835de682a850afd)
(br 182
(k2 3 4 0x78c05052d4d5)
(br 188
(k2 5 8 0x9b05474ed0d532891809ae619350a44d4a22f011370afd)
(k2 6 13 0x262d54149d2d4653b42760240586589da32901195aa44d4afd244d5809fb312750a96a3a4754a829da5a8ed32e7435042bc63a4d4b505274b5809da0ba42c05fa1a8cb85)))))))))))
(br 82
(br 60
(br 65
(k2 6 11 0x30ce6a118af119aab1d665a74cb3998a92a024053a2f18a2ebd42141255665bf51d7a99a4118a4c5fa928c5bc99433beccb4e8fd2e90a4594227d468eae4559cead)
(br 73
(k2 6 10 0xf562a0a669fb610fb43deb3113a8ec042984932a6c456ea57dfa3f5e266a844f51d0d4652e8cf32dfa66ba431ccb7e93a4f467ba5556683ba758a41)
(br 69
(k2 6 9 0x3f45d32d9e7398691629fa10cde0845d1685e66bcc79a3a4759e73aec3f4ca7506f798ae50962ad)
(br 80
(k2 4 6 0xde78a1491114571225d)
(k2 6 13 0x9b2c5fa6f4e8ae3182fb0d566713a33b3c629e266924125369f17455ab44da8c3a47ea3a658ad753291d39d5a578cf1d2657885f1ea772b4823ece730d8a9109b2757219a412e5d25d51d2c55a85)))))
(br 52
(k2 6 9 0x329e688becab19a41d0474a3a569451d4d98a752ae8222ac5b4b9c628d5474e7518b95891d74bc4808c518a654053a314ba09b3d7499b05)
(br 72
(br 50
(k2 5 8 0xe13a4ab39c7ebc4a0a0e467aa1e4198673c749ea3a74b143f4e9159e2a1)
(k2 6 9 0x5b20c5f16cad3f8c7508672f954419422d9dc2acc6731d2135e2a083dd06f17a87356855a0c709cd425d1868e847b15ce2ae46878e77d94275))
(br 80
(k2 6 15 0xb906f16cfe538deab1fc752e5060fb7e904ee1de74906ea0defd78a1439c2ab0d0a730e3354f142a7c06f209549e8e437925fa8b07f3a8ee459e29b0124a24f1744d459947e8ca2e8ee93)
(k2 6 11 0x4784595a4137ac43947473972829bcab0bab52091d28c1bc8235d72b1788b53c506850b5104ea9d039d46832c53a65)))))
(br 88
(br 142
(k2 6 15 0x792adfa3a59e3a64a8c8cf5c8e22ad5a85444cd09156b842ad22ed0b94b8e246471558715fb5443cd57a9da6512e206f543d9e889c275)
(br 120
(k2 5 9 0x3f61ef5679ce27daa3f60a853b45c9222450f3ecd5415ea35d429d)
(br 175
(br 32
(k2 6 12 0x25d3af53b4829c4708757a9da8a8ed48ab438b5433d3aa13f555414aa1fb133ecfe77823bd4ef8c8cd3f57204f9bdea553bcb9268fd74866c64e239d5a85)
(br 43
(k2 5 9 0x2b44e8e2ad3fa4c49a7c7925c4e87956a3c3ec9d3f51e274fe750ad3a9768b)
(br 10
(k2 6 12 0x4d274710b93899afd13a48bd42abb4509ea5d08538976d513a245ea9689a2e9aa6513a7e8ba8a9d4348de679d51e1d4d62e86b488cd1ad0a1d54239cfd3c915354ed3f4e2ad)
(k2 6 11 0x24c751569127dea1c63212c929c4fd3a8e75c8d750a74668cd4897433e2644dce39ce1268e16588c9a5da0ee551fc7538ab44e9251c55ad5))))
(k2 6 11 0x27d3b191fa76ae4e91ae4e8f2a10d74e95c65125829d4849d2212578c8fd8b9093a470c65ce1ce711d62a2131924448d04a176ab415c8aa12ad104e2d510927632829d256a2a85))))
(br 73
(br 80
(br 106
(k2 4 6 0x1dc71184cd20c30ce2669749d)
(br 120
(k2 2 1 0x2d4ed)
(br 43
(k2 3 4 0x9d1945d2b4454f2cd)
(br 65
(k2 4 5 0x115565d3b4ad06b3a8e29d)
(br 175
(k2 6 11 0x790563c9943586b33bb4f5488339ac9613a672a8ad4d9d401299cca75768ed414739453a3859a710ea82838995da334ba770489ac56a6cea18e658768d9d5c241)
(k2 4 5 0x5696ae113b050f2cd1194e8e2ed))))))
(br 86
(k2 6 11 0x709c53a308ed6099e7385d93a6913ac17088cbb4e27521470956228ba34a455651609fc69488ab16873956751d8ab156f3428f7388ab43e362b87571c7440d153cd0f389ea1c602d5)
(br 78
(br 56
(k2 5 9 0x1ee89bb4cd3841c9aeaf99461904832be3305404464724f9c2d5)
(k2 6 10 0x3b469789e44970bd50111932944c1092bd4fd32a44214d2609221a47aa44ca808a4244105c2797aa7a92a023506524451708e70f4c3144bf1c27927cd22fdaac5))
(k2 5 9 0x315c31d0e25d3d4fd0e762b04328e2ed0e2d5070b151d404e93c982b5))))
(br 79
(br 66
(k2 6 9 0xc51ce6093a6905d88b0c8a955423893a2846960c145ab3c314b52b439b3e3a3f60a4153a7507eb354260946d5)
(br 72
(k2 5 11 0x119496075f1428c905da579ea754747abf41fd563c942cd1d22d92ec5)
(br 78
(k2 6 14 0x2b48c94f054195a33cc35a8ee4b8753f88cb2cef769aa71038c14973f956690cb3a8d2b91fa888d24b99a1c60a20acd30cfe79)
(k2 6 10 0x61a0c5588339c30b3c47b8430bb4eaad2b4c33b506478ea6a982710f31d62270ae44156a1065cbb4e125cea334e13c9aaa1))))
(br 85
(br 65
(br 80
(k2 5 8 0x19a769ea5d08a9d0ed66944335c2ad20a415863c9d44659ad5)
(k2 6 12 0x17e2fc5f9a522a58d61d4f2ad35404556b85113b522cd0e2334a260a2227c14fd1e4f53a86bc94c1464f57682fc7db34a2716a8e73b463488ad22a741d53a3295a42ad41a476a448b1e59ab9))
(br 43
(k2 5 8 0x3a9e4e11d4f71c56a8f2ea404ad17cfe78a74a113a8b)
(br 142
(k2 6 12 0x1d267a6cc13a860bccd23b57e245c2ad04d9e55a488d2f50cb489d2cd354429ea6aae4428ad3a8f2b5)
(br 120
(k2 4 10 0x288fe428f2488f53485fb56029d10a5d2d4b9)
(br 175
(br 32
(k2 5 6 0x3f61eed232e711ee11cf111a4284ce4b91e1fd5ad5)
(k2 6 13 0x2e8fe398ca8b1a434a6c3a4fe752227913a9715a8f1c24e8753d50f76a22910ea9d19a391fa63618a2228e12e8e1a983a51948b0c74b9c8f1ea7f768e1334d239cb588885202bf2b5aa15))
(k2 6 12 0x56ab5aa349c4619d4b90274e9e49b0694e89b56875509fc5697238a3c3ed9a8890976a45011a4ad4e8ad3c8ad609722756a1d5422b51e084ba4eaed2b4cd489048099a828ea85))))))
(br 97
(br 49
(k2 6 14 0xed2fcb51bc41b547326c973886f3c8753fa742e4713a93a8289d6aa1439d8a5c93a911820bf329ce4b98a8f1e4910653c97e4b9fd3a25d7269)
(br 58
(k2 6 10 0x12e911cdda7a8f582a8447972c5142c10b941a3a4b91eb51ea0d6a62584bdfcaf2a683508ed1da352d505388a14964e1c2f52859e1ea832d5729d)
(br 46
(k2 4 6 0x10666bcd05429daa11a491)
(br 78
(k2 6 11 0x48ce2d54141c57e3b52e43de279994f1464c530462c060a1d67bafc8cbc622414f26907f194b9348aa4190a3c8ae45019cdef3404f2388af9ce789a4a1458b941922e1)
(k2 4 11 0x21e853cc836aa0a2d5c2a1314b91e469)))))
(k2 5 9 0x32bb4509e4a19786522a7450b9c47ad5134bce77690a8a89d5aae41c353284e741ab47396b1d))))))))
(br 34
(br 66
(br 142
(br 56
(k2 4 5 0x2acc13b45cb344f47ab5202349daad)
(br 92
(k2 5 8 0x26de69d8d27b09a4e9fa31a944e9d419ccd4d94eab0794d9e2cf)
(k2 6 12 0x52c3c9a5f9e63c59e5a9cf0104c8f24d80ea433e032514a208d43c4f539d227e941768cf4c99ae90c174c643b4d230922334ed3045aa3269558911454a1d2914059ead)))
(br 76
(k2 5 9 0xfd2acc67e8d57ebd662202d54d9012e8633f5d24d1053567aae9de1687aa10c69d)
(br 120
(k2 6 10 0x58b3dea829743d67ad50b49e8f45ca029d25671ac572989115ccf5554c48209ab119eb97a8a5808e2fd0716b996ed)
(br 65
(k2 6 13 0x186552e99aa118e6193f110eae713a511562aca13aa221271167ca4829a4334fe77a8494bd471122ad558e65a87f4ebb449d9e399ce285863f5724ea94464ef50a021356a4e8e22033d3f572d5)
(br 175
(br 32
(k2 6 11 0x55ba4a719a4ea6c27a5d6a8557eae4334aa415192e89a1adde2c5417e9191ac5d23bd4135da465154167aaa8213b53d63455239de35922cd1fdeaa113650ab4334b92c67a3346a7695a416aa71)
(k2 5 8 0x1627107158ab50129c6b4159a4898638a847182f6aae427d427497240d5a9b))
(k2 5 9 0x285da4ee14b90cd749353113b011aa5296a84a2a285da80cf4425daad))))))
(br 72
(br 86
(br 85
(k2 6 16 0x419da528834c8ba670e6c70aa508ca570cf1ccce5f0ce9319a3998c418ce739a42fa6c66a5c509da6794a1c2658e8baa095f588d28b9e67f0e6418ca608e166a2c84a3a808bf7e91d669da71)
(k2 6 14 0x43d32cf1328b19ecf3b49d46c57498c67739c5fb84284ca7f132769c2690650cafb31d9e195e6314c773a941fa15b9ced3b87767ac43ed9e73))
(br 78
(br 98
(k2 5 9 0x88926708834c994bf0f6e713252d84f748ca53854d79a4a495ce79)
(k2 6 13 0x3cc94ed20c176e241aeb05476327e9945c9da20cc45ccf4351343849905d82b0c9a52c0407f1545f929d45587b8c99e499760a30c7b144ab24c41975daa1))
(br 102
(k2 6 11 0x2ae4aa1104750f2509353d2325d43c4d768837984182bd455855afe4a3a9052849a679c46794292a94529e6c519e1429f2adda27e221d562b9)
(br 126
(k2 5 10 0xc33ece70d5d2a088206a32ba5e23c4e980a94b9)
(k2 6 12 0x1032adee74a065750889a8484ba5722855eed055c04e70f54a5cc748e89a50cf4284b92adda33e7a27aa52683a6baa58ebd42ad1b104af50c1439c194f2295ce3d0b44fb845743d3de6e8db0e3ac5)))))
(br 65
(br 76
(br 86
(k2 4 8 0x5d9962758a7eb84f52127ab546a9eabf176e9)
(br 78
(k2 4 6 0x1e482995c2809012eb1441)
(k2 6 11 0x10182934a13d4619e62698ec51c2294e93162a2d4c51963a314e92860a315ea5d27a2947131602509ead503d70d84e9628b550a02584c57a8ba1eb01105615543d3154b2d0651e54afd)))
(br 80
(k2 6 13 0x7b4e93e275263847a828cd15d4a3849a793b4ad0f776889bb53a568ed2b5d21ee0a519d41ea66c64a50ee5c9eae13c974579aa0b93a96aed4b457ab4ee3559a71)
(br 56
(k2 4 7 0x30d5e4b99a3dcd54f91651ab4b9)
(br 48
(k2 4 8 0x156935693e519d4d5314b9)
(k2 6 13 0x19a32bc4ca5d74a2c2ad9a41529464f89a27d724b9e418ae13288226841294a31d4510f666b3c67a32791463ca7d7212b628b93b97e268827980a747889a2096a1e9da3a972669a4208a2ad)))))
(br 69
(br 78
(k2 6 11 0xc50f1258d530d7ec509b05808c5209a4750993a96228ab47d92eb9285daf1618bf5589231ccb708a267889b0d722e54a2ad823147db853265)
(br 82
(k2 5 8 0x7962879328bb709e5425d0ca412e4530575c994f2fd06137956329424d142cd132ad)
(br 98
(k2 5 10 0x3554d61a7a4bcf281b0e3a175260ee797995a99304b9)
(k2 6 16 0x3343cd9a5580b85132bccd4a4f52c5052e8cd76a842eb0475162156b11d5c2798c72adce2beb16a8069c61c9c4a149830a4ccaad0ed50ae4404e10e2f356a0a4f4ad1e5ea2e8ea99))))
(br 63
(br 78
(k2 6 14 0x2b49897e1ee7b05474a51e2d5808b5136c21365fb164a42496c04ed568c32b4ca69282618673d93e1c234b0c930f3809c2a5629e4209dab1136769e2848ed6b8aa3c99aa1)
(br 60
(k2 5 10 0x284cd4056a8ea6c509d41053626dd22edd2209429332a9419466a6d4ac5304388cd50ac497)
(br 80
(k2 5 9 0xa5158823aa4c1243d3292655bb4f3308ed0f449388ed5d42a9b1ae6694a3a93e571daf1)
(k2 6 10 0xbaa53a4cd314c12d4798185daab27ce10deb10c2cf3aab41549b49892609946adf47e98a3d23a84a0249cb44dad55a71))))
(br 73
(br 60
(k2 6 15 0x1faa510f20a3ac72ed4a6085da95323abd458b3432ad47a8f33559a334a52ea841e6cd50932710a52ea9e659826696ac504114af11458a26d429d)
(br 58
(k2 6 11 0x55bb4bb2d4972bdda2bd9e2adce71ab467b349295a3493146482106021a8a1328ad4ca748e95ac5)
(k2 6 10 0x4e8ee4e9dcca35962691314053aad0d27482e9dd8a144f50f7312b4e932a64274776295a32962309bc0be7732a8417e61569423398e608f671)))
(br 61
(k2 6 10 0x2c28ebd43cafcbb18f052685fa3a651eb14559423c850cb4ca9ea9431531269d24f6021ead43ccb5628e1404f21c2c598a741054afd)
(k2 5 9 0xb15ca0a2858630daa9d2324eb3450bd4589564c9944e9d40f532b0d2315d3273972c5))))))))
(br 49
(br 92
(k2 6 11 0x2d51e2e8ca3ca94a51e5063a8419ec6b61936294c3479629d162971623483ca944eac469789828504139cea3b4ca2c4a23b4ba91)
(br 86
(br 128
(k2 5 7 0x2653ae1294ab09b3ab3c70b9de65a9560f2994e9262e94ad5)
(br 132
(k2 6 9 0x1198aa5e3323246c12464124779076c7525589de7324a49646b68cf48e6e0f3695be2639cc42c5da7da32cb0d20ca91bc94a4c882e1)
(k2 6 12 0x3ee6248982589d62c5cf15474e93b433d31879560f3133ed316a8b14651376848c4dc2f50eda092223aa56787db3c79589ce245c2fd)))
(br 98
(br 115
(k2 4 6 0x24d3a79214750ea910d2d5)
(br 97
(k2 5 8 0x5d4e9e4a53c91e1e9e52e134c2428275d69723cba9917e479329e936669a42760a4b9e291)
(br 61
(k2 5 7 0x9d0e5c2a72d5e6991f680a46a51331128ebbc142649d8296b2f)
(k2 6 13 0x21f23282979063ca661e8c8996a9e25abcc5f96a798ba52b844c8690e16a9e4419e6650f2a54e8691689d084ba1a59a9303370a5e529266f0d24c96a751220934eb844d1d4d24054a1a46705))))
(br 50
(br 116
(k2 5 9 0xd2a510a52bd46bbb4694f50a529869919efd132b5)
(br 152
(k2 4 5 0xa57e89942bd4ed0f2b5)
(k2 6 14 0x1511623c922348a29d1d414b549ca9487ac5111e45d1253a769aa0d58e86976ac4b54450a13ab1289113ac648c94a22258c653d282994e9044e8489327d9e29d13ab10b44c9624d162ed3f5eb61)))
(br 116
(k2 5 10 0x554ea61a0aa53b4c1264b50fd3b50a29532668d4618c34c9620997e8997692e4754ab12d50a4d)
(br 122
(br 26
(k2 4 7 0x69405326688f27562529d458a1479)
(k2 6 17 0x75262789328508e9047a2e9fa1065a10a4d08a9420922cd09734ac4992fc4d154510ea4ba4c7b20283041b0d325d20834934225850a0f6551443d1d5220ea978c8f29d0ed355624b54a2c59a29))
(k2 5 8 0x7b20e0abe9e2690f6b516a5d0d5414d22aa742654a75)))))))
(br 69
(br 98
(br 97
(k2 6 14 0x69515064d05d348c2a50ba17602529e44c8f33d0611e5331d1d4328ba850752fd32428b4b9244cd02599480afcd241869489729d)
(br 106
(k2 4 4 0x2e8f2a52745da02fb7992699)
(k2 6 11 0x39dc2691e4911270542501798f38a863bce3a31cf3246464ecf31c2eb2462e3ce229909315c7b799d44bcde4b4cafb20a7920d0f25af1475e620a6f1e5264745d0f2ad24434a75cea5)))
(br 86
(k2 6 10 0x23a7ec5c9da2e2765e937098e6099a8baaca50e124c6f2a8eab10c7779c23f926d50ae8e956335aa19aab3558e21ec73d53260bcc245c2768ea6a98e52982e7)
(br 80
(br 66
(k2 6 12 0x2654a7aa624f6e2414d5aa8ab1ec2a135134c861a6536fd03c4ca4c8e5fa0f1da1edaaef04b4c8844d96319)
(br 78
(k2 4 7 0x30dfae13d41c8ba55bb42ea0a912c4d5)
(k2 6 10 0x268f2992448a80d5e62d19dfa25a4d1e49152994e71c9866ac94d51454afd1faf5158798c8d5778809eae14648e5d04891cba1c85d208a226b3432932ed)))
(br 92
(k2 5 9 0xc31d4cf2ac4ea443a994791561559e34a1432b548e82d789f62686f4e9063a556a5)
(br 50
(k2 6 14 0x98bf56102e9fd3d48ba46b8a5106c333dc277a648292451065b8532789a461c65ea9d13a0567aa4474a65fa8c9da7511978a1417ee13c5323ca32d5)
(br 116
(k2 5 9 0x8ba3ac37ea0a4d0ea414f11a4ba4f49aa518646656ed09b42b041d522cd)
(k2 6 11 0x1fa9d13a5533476956ef19ea502ea653ae1349ea1a65a4167a9288547475589da1362aa15016a99a584809017093669099809753a4d055529321448eac4f10993b5de2a94a2c5fa417a9012764a35)))))))
(br 59
(br 97
(br 98
(k2 5 9 0x618e8f28288ebaccb4ba644bae496a94cd0bf39e3a91)
(k2 6 14 0x4cba52540447464b910a5d10a651d4a57e99a23a360ce85244473d8478ca845a92258954295ce8c91d5a8b54c8cd0f4fd509e29b0b1304a52d5d22d5727f))
(br 103
(br 77
(k2 5 11 0x405ef2b43d1fb2c25ce639fa9c9ee2866e3d60a286331346c488415094a788d55895e35532fb)
(br 63
(k2 4 7 0x28522752c458a3c2ba744e97480a5e93)
(br 35
(k2 4 7 0x56a4448a6452a0c5d11e6f1227b0834e8f319)
(k2 6 12 0x52a147b0ca9d24c479e405d1ca84b93c8528f69d24ca11ea99328992b4a530b84b7a94992b49332872428a2384a5308653aa4415a91528ba378f63a906245262e53a24e3255))))
(br 73
(br 115
(k2 4 7 0x4653ac5202bb2fc5d98afb17f13136e9)
(br 106
(k2 4 6 0x65508d2174694ebcc9787962a6426d3353)
(k2 6 14 0x7a9552f3f469159172a8758caa628536ed0ff29139349222455a194f22ed42e10c132e2e5058a9944419562198d288a94628c5335c23d5da0f2c5c4834bb4c59781ee0ac50f6cd528cd314aef3)))
(br 88
(k2 6 11 0xe102bb5a74412b496379e2e717573c8c274ca428fc15a917395c4e936275fa8ea22275c2669ec48d0a73922ed)
(br 82
(k2 6 11 0x1326aa5e489428ea227b03f285aa0a24292e5eafbec5da852f414f13d866a843dbc4791a44e1327b23c3da14de20cf18ebcc488f64190a1ed36214c52451d0f6d52ec8317880aef02e7)
(k2 6 12 0x7b919e6e126d0937a028286f97891a74f33d8fb3ce22c50c5258652844d942851a450a74f631c8597b5420c8f3cc4737c5c3d4ad70bb442b9c315e68293675))))))
(br 19
(br 66
(br 98
(k2 4 6 0xc324daa9d619a46f39c4c85392cbb6a9ec75)
(br 77
(k2 6 10 0x284823c54a0f2d58e9ec78a3a510f152c14619aa691d23295a9314a2b4cf7389128556750d5415428e9d299)
(br 76
(k2 5 6 0x1093a47acc47a97ce92684150b0caaf55e4e932bf4798aaef)
(br 119
(k2 5 8 0x8eaac79a8482528ab78b5455a4c91ac42e5ab11)
(br 63
(k2 5 10 0xca914ac7520ba467972fb0cb2519e529626aa8461afc6794aad)
(k2 6 11 0xa53d4652742e99d5f50ac2328b15690450962e91d31d06f3549a2e8cab920a32972162b97896378972fd335d25055a162e92e42aba8e90b14c4ad7a8f774bf4589963a172b12749e99473ab63255))))))
(br 63
(br 72
(k2 5 6 0x9d3a4caa517f0119eb913a66a845095652962ad)
(br 78
(k2 6 15 0x354085864d07a2d34b1480ab4c12c414a3cd86696299430cf2b91aa70a84588c5348f25c9445f8ca58972551723c834b0cd52ae02223793295a5d19e50a0a75)
(k2 6 11 0x2c432893569465ca94970b13495a9b669369b2b56a5289b2c4ca294c36294e26d462c52e499e407a932d4ca6684126d5a15a9b3a92ea1)))
(br 61
(br 76
(k2 6 10 0x4748eb54ca4d1d48ead426826b857e31df623d6ac50c32696a6ad342949b808cab53a42abd49a62cf431cbb52bf4628c5809c63d482314ca40cc546d01446c29d)
(br 72
(k2 5 8 0xab4e99a5d14ac503d629a4509845519a52a0a629263a56275)
(k2 6 12 0x5aa4c6549a0224dea65589825c8b1508cd2ea74611261c263a3d3a5084d6683c5e680a74b962865529e4284e7529627511e18a50a4d2b47d3a9b)))
(br 60
(br 73
(k2 5 8 0x27452bf49d7a89d629945293aa11fa508b470942cd)
(br 71
(k2 6 11 0x136779417eab49d73ab5626096b190ad089344e95a2446aab489a65eb611ce7a96a8ccc4969aa19e79a655a1c2c34ec043f4cd588cd559aab90693853a3cd0117c709bd321a5ce474eac5)
(k2 6 10 0x12e5f194a1559cca31564e9ac3a92e17c9755a6c3295a6294251936990d5328ba3a95a3d4b92b522671364e98a6f)))
(br 53
(k2 4 8 0x2d49b39cf33a8d24ca7439a846f0ea97)
(br 52
(k2 5 8 0x1cc3798aa57386f6197e8f18a931264898637a6c7093697)
(br 58
(k2 6 9 0x914756248c1448a6c47bcc2c55a62b9c5598e7eb9c48aad1e2c536a50576788f589e69913258a5c3dc4f335e688a0a5589d14aad315ce93)
(k2 5 8 0x4b896709aa5899e99294392e85d30cc230d321565d2b8e72889d0f56291))))))))
(br 29
(br 66
(br 98
(k2 5 10 0xba3da9a8eb547545d111bce7109759ea799e2c3)
(br 63
(k2 5 9 0x2c4ab29466956528f61ede6a11a4b176a3a888f652ba4d50d2b9)
(br 77
(k2 5 9 0x6199c931ae7b1aef339c6391e2fe3d5f1e74717f2f3387b0d8a12ad2e44ce92d5cf4f0f673)
(br 42
(k2 6 10 0x2630924e3bcd598bd482d845894a6aae455a4ee9156912b6be268ca162c37a8b178858ba5323c572fd0b14995a3ed3a275721ed4719)
(k2 6 13 0x474ed19ad51e6338d6f11e24d05430c9a99508a1b0bf439c6435cf5508733544b77994424677ea3a73a32e91e673ab40ce7b6a96219cfd528eab9)))))
(br 60
(br 86
(k2 5 11 0x23ca2d5348ae948ea4caac79a94e729e73a46b11326f08f2a88f7e9363ecfecf)
(br 98
(br 97
(k2 5 9 0x992029b3d51e1ed069d09975a5c4d9844eae4a509d5f99a91)
(k2 6 9 0x354e85d32b847524429d26274fe4d87b48a942e9c2419ec708d2930f6809453a60972d51ea3d662b0841b860a13af5808e1405aa99))
(br 80
(k2 6 12 0x8324d3a498d52e8935ab845a9bc4e9fa7aaac70906cd05d194b570c144eac41756a990fd499363f532968f5418f366a941c85a2747a5a89a274ba75)
(br 92
(k2 5 9 0x7eb3ce17a8c35aa7447aac3a956cd13658b54a5)
(k2 6 11 0x79af29d2c4cd091b09628c96a0fdb09614ca32f54e994294b12d4cb250e14b53a9e9fb613345853a11465ea3507ea94b10a4757acc41573d20d6a38470b0c994e8eb01)))))
(br 58
(br 63
(k2 5 7 0x24ddaa11daad2b59a4a5d26097eab156678e6a50ad679d2b1)
(br 73
(k2 4 9 0x26cc71bc1745c63bf4d70be971daef12ec5)
(br 72
(k2 5 9 0x30d86fd136f309b4eb3c33a94470fd55bb455bbc275565c954c5)
(k2 6 12 0x304cf274e779bcd1e7699e9916a20d3ac311e5a93aa511ea302ba0dea411953a264e6265467b0f62b499308d21a4a25ca6c20a6f2fcab47ac43bd06a10996196239d5a30d0697))))
(br 61
(br 72
(k2 4 8 0x829422ea7450a950114ae92e4c5)
(k2 6 17 0x922a8e11c2af1cdea9914452ae47f1687a2ac9a1a882748499ea9d3289d6a9825c8655896a31455a74b509d6299482ba5322c59a6908eb1451a9532668a5589843ccd70fe9332a841ea8f20d3a5d))
(br 63
(k2 6 11 0xb9126049995c27695d5a1454a9141556768ab315e624daa2949d1f8c13b4f3354ae2ac9d2956213aa52c4de69049bb469294cd48a026298409d37ac4512ac70962572d449b5449a94caa1)
(k2 6 11 0x6530ca51bc6905352b9c2651e970ab70ab4cd30c49b1522378c50d2910d255274650bab95289d5084d21ead069268bb2fd5aa8b842c2497aa62651dee90baa109a569aa618e14e8492eb153283))))))
(br 66
(br 98
(k2 4 6 0x24d27264a71bce71ee73932c3)
(br 80
(k2 5 10 0x7b2ac676190555936fd20a4cc8cef0f67f1563f9864dbb43dcfecf1f6e7)
(br 77
(k2 5 11 0xf23492c34c14390caed1da5114ad514acf09a7a9ec31cca56a4c99)
(br 63
(k2 5 11 0x11d20e7a568529286af70824eb1c4d194b9186d7156a7)
(br 42
(k2 6 10 0x1093bd3a98b349d2089926931568559e27dc9ec2f51ce82ba44e99ab908eba5625554156865135323a5e25cbf456926669820a2654e89d5c858b9d4719)
(k2 5 6 0xb9134531724c9ac20a0d2b7e94e41a32e91faad))))))
(br 72
(br 86
(k2 5 10 0x551a506799da5749883679943fa3c2adc2671066b0ab4c9627910662b9c558d22b94a73)
(br 98
(k2 5 7 0xd2528a23ca74cd19a7512639c9d528691958639cea3d)
(k2 6 13 0x1553341ec7520d264c9e6650f220aacb084470932354e99af5041b3c2e9fa651fae7748f51e2fd496c2474fd98a94829c2126a520a9d1ea832e85d274ea186751fc2eb35daa10ea6799a33556b9)))
(br 65
(br 76
(k2 5 11 0xb51f7794ad612fdc22fd86c516a410657098a3a8c22ebd4476068aa12ad1c2a1)
(k2 6 10 0x5c9425595a5191e145262acc27514650a94a52adc27a9ecab6a8b9888baab33ca539d42294cf3a856aad1e1c2a1194ab23d86274650ca289752679))
(br 71
(br 60
(k2 6 8 0x3555aab1d45598a99162e709d314b9799ec2d6aa49d8a5c85c99cc77a8b973b0c13b552d53b328a693)
(k2 6 9 0x275262b5562b9ce314f669184399d232a64af867618ab88861aadda1f747bb8fd464c57387eb9d620feab2c4ae75))
(br 76
(k2 5 8 0xa51d4a53d8f2f50935fb144e99430ab430926328eaa1)
(k2 6 12 0xb51ecc12c43da746515a49bccad295311aeb93a4d23084e994ea7f0562743a9262b994fe24cf6a114a508a14ea6cce16a7a2e89d7e9945a9ad260d69326cf626d723cd5a79)))))))))))))))))
(br 99
(br 54
(br 86
(br 100
(br 85
(k2 5 10 0x80a1d314651d262589fa809e677c247e93191c251b4556d585f68fa32cd)
(k2 6 11 0xfd42dae8b4544259a85a27153cd23458cd1094391539a2c84a95aa505617ebed030505e70966ac2819de8eb8c43852a2ae321252bcd161f6873cd0701))
(br 106
(br 122
(k2 6 12 0x714c46924448c3d09988baa685d3c87934aac559bc3ed764d89555a5aa503ca1df64b90621cdf3f0fb488972ace252b3c564e2978c29f)
(br 119
(k2 3 5 0x505134a52547519)
(br 128
(k2 6 9 0x1130f248913438a2914243ca949b186824249b8cb9c4dbfc358bf14b132543dbe93e12228a1c9f17eab1e699a08ab1566927e32fb)
(k2 6 19 0xf3464b8d05152126519a5122bad52c8aa46b2c4e6214941208b14c541bc90962a4a0f4bcc2525ac93f22ec2586725065a263094952d94833613310e666ac484d0632fb))))
(br 88
(br 127
(k2 5 10 0x44e2a8c8d7154648aaac8a9ce861d65afb47450bf4e9)
(k2 6 14 0x22c872fdc65d956fd14177c55191570317ee71038a9fa5d92b3f419a46c2d042851684c54456832d8591539e5244c49e1252c2c519282549119a071549632fb1fb17176e9048aacfd7da06cf))
(br 82
(br 115
(k2 5 9 0x1fa89b3d5f43e029b10ef310179a727ea2c26e2680c2440d36ab)
(br 121
(k2 5 6 0x55cc50b98a02fb202e310b55a1e7da2c3ec9f66a264065ea1)
(k2 6 16 0x41254caa594266bec2374b7aa1279226fd15326df6cf0874d99e971413edfe2baac879432f2024b4fb7e844df7614c62b0b1613f5fe84c8c558973cc743d5ff17)))
(k2 6 11 0x246cd47498bf51622e0233466a2aa143c22d9a9739a6466a0c79a2a3ee1666bcd53948992e8fd3d4cd348998b879a02792fe3aab12e3f5093a53294b3c1365593f013a63ae7)))))
(br 92
(br 82
(br 88
(k2 5 11 0x585766514cfd5e413e5dbf511b0a547de15311e232c7478d54509f6739e325)
(br 137
(k2 6 11 0xc11164391a61c3c879bc12d3635d01618d79188b79a5d2d709fe8a9e680afa42c5d95cc37e8f53f51aa119e4b6027a9fa9188b658cf8888b79bec2230147536e7)
(br 151
(k2 6 11 0x32ce33c9ae2ec3c3d61e378b632a540970f4d996919e64fa5c495fa30cf34b5ea5062aa13cdfe87a2e88a166790b4d8d77089b13d86f117631536e7)
(br 74
(k2 6 11 0x93c447ecb50b47c42c96c450f7ec047ec249ca22679c3151fb251e6f51253f61e93a468d847bd62e4b6234b1fa709de789ea2864a4558a5360359)
(k2 6 12 0x1ea9b0a6a73047a8fcef142cb222fb24a24b14238a6329ec2ecbe19596718bb3b8cb4795918d36872da52cfb23dea0be3ba1d8a1e48f928873f525ba9747e8fd1fb0f3d511a5a2a4063b67)))))
(br 88
(br 102
(k2 2 1 0x27ccb)
(br 142
(k2 3 2 0x14e8d1fa9d)
(k2 6 14 0x155114554e94e670a7274ce2f1c69f1164fa5446942bb2762ed1692a1e7ea1281986ed24a5d9947512e19d3150a7e8512345c7ecfc9733d2a13e4abf53a30cca3acb45d97e4b8957e9223a90b15)))
(br 79
(br 102
(k2 4 9 0x10950a1ef344479c2cff197191e6cf1d2e7)
(br 74
(k2 6 13 0xfd0d2799a5fa4fcba6199f1149446c54751e28ca02e11c29d196b39863a99e79bd4505d27a8cb8c9aeed)
(k2 6 10 0x101136e720d8a8a9ea468d776a1c408e15089b32cd7314e3469fa0d68d25d3b2f111628ff40d1b246cb3ece33151ae9)))
(br 97
(k2 6 12 0x73a6c953b47ea3476bc41364767a9a469e2f5089bf5067e936e9469c23a88d3f52a3f64a1d47aa353aa121e50c542264b3b4d70bd3a48942408fd4291a97)
(br 80
(k2 5 12 0x3f4425028d26cbb215ea19a8d2e88b2ecde5862a5652a4eb3c7a9d4e1)
(k2 6 15 0x1073f0205f63edd27aa6d9a232ff4753681bd515136b0bf497468754ab3c89bcc122f54751a4398a9d09d6790eed1ea20c1acc525913418ce8d92f65a6c35bcc4da2c42aed0ee1))))))
(br 88
(br 80
(k2 6 14 0x214719f64aa325851a19c95425d22350a574a5208bf70c142fdc29c997250754a7f8a53a870a2d0a618c3aa909468c374bf4829de38e1e43d2b2169f232ff659923bdae1938535d257db34829ae9d)
(br 146
(k2 6 12 0x29c2f271ac2413a60a384ed3f56178a542fc6baae0a3c9c424c66379d30511d2a2fce2288f2770ef3ec4e5da98b5ca517ed54a89374994425f66aa3a768716b8ed7499b19)
(br 83
(k2 5 8 0x8d559cdf665a5474934649d2711097699474b8c3eced4a99a653fc910caed2551a749ab19)
(br 74
(k2 6 12 0xe11fb1326240dda7ebbc8cc7c8aa220f5fa41632fb2468b4c5da9683d7e982529318ab2c76b5ce31fa21c4bb5c5e5fa7584882a4c32aecaa1cf09ac87eb9e6246522e9)
(k2 5 7 0x235da714e99b19156410e3311d24d23248c151a7e9aa3b53abf)))))
(br 85
(br 74
(br 122
(k2 5 9 0x50b84d509a918ba0a708ff41712404a1384f21428db7922a5122cd1c21c9fa4b97671)
(br 128
(k2 5 7 0x4ad42fd2761691389c24dc147ebbc294e177b547d8fb9fa2abf)
(br 140
(k2 5 7 0x445fecd3fe222ebed9a419225fbb42ec835fb5466a9ca17d9c276b2476992ef)
(k2 6 11 0x6694f2b455593b476992cd6b8fd8f8fd3ed7e1fae11faed65cc4769aaef1de658e26a882becef294cb488d7308e15047550852bece135d9b25))))
(br 80
(br 102
(k2 5 11 0x829927fc64a7232d71f68cd8422afb79cc4cb131505f665bf43f61265d5494a0af5)
(k2 6 11 0x3bc649c2bf1745f9ac228ae7930c8da58ba35bd42961e5fd65152aa8c996234d77d8fd4289c90b3eebaa6c954a2949685f52a342354b4d274c17a90b3ccf53ee0305))
(br 122
(k2 6 14 0x27433d3a1c29d989aa9b20aa51964127c4d669aa34902414f246849503052444d4e8989e5823346aa7122414795299420afc3850535ccb4e90e4697e17e9d6a99a71)
(k2 6 8 0x2749b1c26b99626ccb82c0441a760a7799a334ed0e3053059719202275af194051a80a4a52bee0a1231966a9c64848c0582244654c53a3349a385053f5321054889a9d2164abf))))
(br 83
(br 98
(k2 6 14 0x39c14833cd01424f23cc821e6b22794d2352a3ce263cca11e70f3c4979787dc14f14264625c8d8899aa51f679879a34938997ed5)
(k2 6 12 0x24cd5414469ea79a55054043cd3e7da46a152880a6489bedaa142a540592bb11964bb4cf1924a99e52841942f320450bfced7a881bb64a3b63a325aac1))
(br 95
(k2 5 12 0xa0976468ba70a4cbb73889b9cea19a46b9d0224d32116fb19a93274fd2ed92a13b4d5)
(br 93
(br 80
(br 126
(k2 5 7 0x19c52c4acbd05b1a951380a554a7a819532959891a8b0953d513529c32d)
(br 98
(k2 5 8 0x15e263ca5ee13cc93708f34f913858924aa0b4d175fea504752a345754ae7)
(k2 6 11 0x6782a9747f2652b050fb3f9134dadaadc4cf5123255b60a136f53beba0f282bd5c22bb054b5e2a51050775299f137a8f525632415e28d10513e955291ab08958c9d315)))
(k2 6 12 0x4688d4ab14e938ccb202989969289a719ae7a8791258286780b14b0a024d18b130654c8f2870921960a438fb8989af54da0282a62889e4610f2e7111308f578a344c4ca3ca64314f2914aa94c9))
(br 97
(br 71
(k2 5 7 0x416c2f535cf54d8f57e9137199aa1113719eb31105117136b90521f1371871a54bb01)
(k2 6 12 0x11f4c536f51dc3f52ad71372d7a8f5949ae78a2a2264dbd47a936e347e0a336622831356d617ea84829e6415ea26850b5d2a255c7250f5414ca269ae38c38e0a64b5d2a13e8b1c70b0f53ca6d4301))
(k2 6 10 0x1031af314058a255eaf32068f12ae31ea1c2773c91acb07987a6c414f540473799c6658794da8435cc532d0b4590e7190f2853665)))))))))
(br 74
(br 82
(br 126
(br 120
(k2 6 13 0xc2e30872b79a62b947cef10179bec80a9c82acf251c6f50d78087dbcd7259e4a19c98a2d51249ea7faec779c6b1)
(br 76
(k2 4 6 0x284fb50901779aeab14298b0c3c956ad)
(br 43
(br 186
(k2 6 8 0x25b01202354960277972b0a8487956d71015ca22fb0e73ec6bd04ca588709946150cc42ae622328602569317d8e132e4a79)
(k2 6 10 0x95a868fa032d2034361573495422edae22c795455998c3c85bec7db9c1dd426ba62445f632c3ca9c77156d720817696a1187313eca360ccb5f))
(br 122
(k2 4 6 0xfb43c65b84ff4050311f17)
(br 175
(k2 6 9 0x61074a10e7569c68f30d036b9f67191e6599438e1e92a46404551b9dc30cb96b925719de455f61e60241)
(k2 6 10 0x584cb24b133ec185ae5c962195433105512b189742550941284c20c4ab348189a4652e4811565b0120223cd73ed79a09255e6d265852328c2ab0ca7dad2ad2c6622acb95082ec065a41))))))
(br 102
(k2 4 7 0x13142542569968f9aeab30cc5)
(br 86
(k2 6 11 0xe73ce63155855557d151e8f264869454c91e6ea1e667012821a60284cb4202fb3bcae1f6aac24e33cc5699c94235fe2362e4cde6f51018a880cc5f699)
(br 70
(k2 6 9 0xff1f76d6343cec3793cd4d586223fd1178b15554247d8c589c1482873afa8561177331feb90baa6ac65a4b5e2f5)
(br 150
(k2 6 13 0x29a5d9560a5598b012c56d1436103058b013c8ca40875405423d113b7a7626c9a4f89f938f377bd41d4813058b550d738e0a3f9eab69de5d1ea404f1175fe629ceb9)
(k2 4 7 0x2027d9c67ac14b9454828a170ad2c5))))))
(br 96
(k2 6 11 0x20aa12c4b1414bf7a9aa3d4d5508bf62a741eaff13b0558cb4739628d0e13d53a9691ab90e3649ce589eaad)
(br 103
(br 116
(k2 6 11 0x8140c4d366191a50ae47f840bed113b59a4caac55a8c96aec177137aa2a4ce0a30d1ab11fa80962ad)
(br 122
(k2 6 11 0x96c4d0f156a7226fb1e687a067da0b5f1594e9e54b2355a518ad66a0a898a12871940c89cb443dfefb5ca0c879f62ecb1829c227f814b632b09519cccc7f9f6f1)
(k2 6 11 0x204457ea6ced274456622644db260248972ad28c7f99aab07eae5137d986b120a89a840d588b34ff7d9c289962a7)))
(br 75
(br 85
(br 120
(k2 2 1 0x3f4f5)
(k2 6 10 0x404f50f5acab4cd0fb73ba470b2ce1779f6335966b89d808fd455193a498c055a3f4a73bccd202d720dd47492b213236b9034d8a72b903358ad65d7c8c9f66b87fb35d21e43cc7d6945deb33))
(br 88
(k2 5 9 0x959ea256ed3d5ae4cceec344c46b5d0f27e0a64a1656b8c21c753c5163da0afb)
(br 86
(k2 5 8 0x3cd01378ba34b54ff08764b9c38a7c466c2356828d10b519e64f996ed)
(k2 6 15 0x4653ac34b44b62250a464db0d4b48cf170bf4cd1c24ebb43f50161b9c42dda466221a4ed205fa32cd7708c33b4fe9f1868d1aabf05751b245c9c2c51aaa7))))
(br 61
(br 152
(br 102
(k2 5 9 0x7151afc7d9e4715391174820b25ae1e5ea0af0b0aefb1d4f55faacb9)
(k2 6 12 0x3bd0113ab935dc23a9323ecbf588a72fcfb6abf4466be57d62a6bd47ec9433917152824c8995f909418838c9ce1ae996490b78bb4c5))
(br 166
(br 88
(k2 5 7 0x2fce3494b947dea7e9f65720ae91da8aa0b331c699)
(k2 6 10 0x7953a7488901648841a434c055631222b92641870f3c97e1a556405924cb844659a6498a1bcc35c976912c274aad9a4c89b4e89d538d55d8bf62896a7d7281))
(br 138
(k2 5 8 0xb18f9d2b938c74bbc74bee3e669d2649f63b573191c2c51fb01)
(br 145
(k2 6 11 0x3a4415d31f3bc74a0afb0fd8fd8484a0ac558d3b769fa61ab246dc241458bf6123f6ba42d093859b251057d8fb66a3e3fcbf3bdda335d22758b19)
(k2 6 14 0x1deab79a0a619c7274cd2f071c9df70b0f33d57d5b64a469db1b1f6ab99a5e5d8a6778fb8d92628dfe2ad066190571c645198671a171f)))))
(br 47
(br 145
(k2 6 13 0x1fa875d8a639ac4bf17e619768b175284c545a74265768317622d0e8191979ab41d592709aa4c91aa30bb79946a70bf4164a988bf8c8ed385de30cff35dd2ab)
(br 138
(br 150
(k2 3 4 0x55b34ad1d2b1186b9)
(br 141
(k2 5 8 0x233330ae8b3b441414819e67fab47695a991cec5)
(br 159
(k2 6 9 0x42a1ce243a14d6244de4ccc25505555932106ab468b961a8ced4886e15886248b63126671a26428ab7999c8c9e64edf64c5134645d4e6168b)
(br 33
(k2 5 11 0x10b3cc5da1c8993187a2f7543cf330dab95975c08692b249066ba3b6724aeae50d134ef0e8b)
(k2 6 11 0x3ec559f733177131570338c1cd569b142f31565d90e719e6538fc5094595937b48e93350544d0f8c92b50cc318689c2f0f4743d0153d3b3ecff28713276859fe3262719ba8f34ace33a62e8b)))))
(k2 6 14 0x2027db54ba90f033a4f366903418873564aa6c446aab46a90658bd4c5055ba6068cbb4f11564c9aa43c49d56571d493a64e620311a791170a4a2c4d53b57b3863e354e130e26fd)))
(br 81
(br 69
(k2 3 2 0x2b4b97797eab)
(br 42
(k2 5 9 0x469bc8a9f8d22acae2ad3e3351a2b73fba866a04a196a0c71)
(k2 6 11 0x56a4ed2984465e6185db6928a251db5d08f30d5cae92738883ab9574092424972668cd12cb41578c9861299dd41562ba0cd2328e2205261ad1e11a9f3a877aacbf2e4df3f)))
(k2 6 12 0x1da79b5ccb206e966873509013a5faab1167e9da33aec5094ec5070b2cbf3bcd77687a2e8e97eac40e6f34f8cb7091627d3643ced61ae47f8558b946ac455a06617689f265e63b592ad))))))))
(br 64
(br 98
(br 82
(k2 5 10 0xbb2270514f612eca1829728d03ca9e0a89a745ca1c73c74cd)
(k2 6 11 0xf69b73ae45da84c119a70afc2ecbb46c5466a85234f982f30a146b5470a649d1428e89312e3cc749f70915468ff4153a11546c4c9d2fdaaa7))
(br 92
(br 82
(k2 6 12 0x4e51a42bd4e14043c89b112da2c51a80c5479a2ab09ea0ed741e51a2d0b146d352511a1dc20a3c58a9ebe0d525194d724aa1ba9854963afd)
(br 102
(k2 5 11 0x33c8d50bcc9b19f0b13eff21eed04191ecf7db9c71ac4a3136589ea4693e97)
(k2 6 10 0x3043ca5d8657d6257d9e1963afd1427e8fd26a3292d34b49431533ced4d8fd7387ea5d622c5423f52f1fae94753e20cc33cced12225ac49f7a89b1d29f2c62a8d081b9cbf76a2a75)))
(br 80
(br 138
(k2 4 8 0x28ad7356da8d3a5011fa74a0a852e2cd10ea5)
(br 82
(k2 6 18 0x3c98697aea89c94b12268d24b095e56d1fb611635535446c147e9567daaab0986cd1092c59a709e2b09aa4d061c4dea659772d04b956a09e5fa82a9b01)
(k2 6 11 0x7f55c2419aab2c51b051ae3512519afb3bc66ba4befd17ed519a3f4cd1fef519475588f56a8d553a5c256ab6685f468cd4b9ea6a90c16309668f28d4eaac7524a857a9aa3d5463d54e5da02cf)))
(br 116
(k2 6 13 0x1eb1d09f5391d479ae5fac4305ea91126777a935aea71946b9868f1c5624d93e20ac110709474fd29af555a347a8ed609d45fb3426c712fd5699)
(br 140
(k2 6 13 0x7fc149b494e219f4b7a97eab25ddaa6a463d4be8a8e20f64b9eaed33c6bc551a23446bd60a3d53a3d5aab105fbb4d74744d4551a35d228293ac907aaacb14ea4a8a9aa968cac1)
(br 122
(br 56
(k2 5 8 0x18267aacd530cbf28c267056088f4b8979499eb119ecd)
(k2 6 10 0xcd294b11951d4a52e3293a29d9e1f73320b5f52d845865ac112e274b1b08a7678cf328afd84b152ea41863ca6d4b0116229c61a3cab528a52fe7e2ad9e41))
(k2 6 14 0x4d9627b1dac133c5184d3d94a5fa760a2e9053a89b8a84d7e9921c4bf4285f935ab0108e9563b99653a950517ed50a352a46027691a65)))))))
(br 24
(br 82
(br 80
(br 102
(k2 6 14 0x425257e9fa871e9c20d60a228932b58a7913445944459540e4c53c974912aa8d055398ba4391b15)
(br 60
(k2 6 12 0x21c5d45d0f7aa1282a032d20296dd412d164f936195260ae65af83d20932fd1752edb44cabe3ccfd809aa1011e8bb2d7a8579284cabefd3161244d25406eaad)
(br 70
(k2 5 9 0x21c2ba2e26489dc7310e378e63d4c52ecbc45a2ab11f6719eb050ae5d62682905628b17890e7f)
(br 72
(k2 3 5 0x329fd5a26a1d05)
(br 58
(k2 6 8 0x7a962438bb2d25b1524d2d2e91e3fadb0513647880a6ce32ac4dbd50ead162558e624d764c8589cd1efd)
(k2 6 11 0x5d3f43543d438cf4ed553fa1c4f5683d2b47f588498281cc77709df2d2e82ec4c8995c57d722ba1c43bc4a09045dc15fa65))))))
(br 92
(br 120
(k2 5 9 0x5b754b45d23696794c42d5352d174f246cbc1947b7e84fbf4973ca8c7e9c68a91d45deab1)
(k2 6 10 0x39cff39e5a289a44bc8c18a974ec3c610c54ba750f175ea919017393140484cb4f556845d0dfa7925a4e95a7980879c04e7348c21fa799883cbf49d58bec4be223ca2a08efb589fa3fdea8d))
(br 86
(br 138
(k2 5 8 0x3f91b411a4a0de443cc49899a588654c579439d448982b09636d0c2488d301)
(br 128
(k2 6 12 0x64a3d4675146910ba73cbc22d46899041e864994a220a1c1418eafa6aa5c62a2eea2398a879f68fa5c8fa1c47cc54b8dc8ea2e5a26ca322dfa1d53e79)
(k2 6 12 0x7aac51d1832531612a0aa22082c47992d05fb791a546438873c8fd6698a3ee4a3f5ea0f37d9cefd314a239e3a64cc496858a2630dd55f45dfa39e4b61)))
(br 98
(k2 6 11 0x2025d1048744c530bb012748d3ca2627497236fa3fd9aa713a5391a651363cd4e5f22abc86a9e49996a9a4b49a404ba8eaec40dce8f)
(k2 6 9 0x96a26c332ca3478fd539947fa0a6571b0c58482b11624d1c2cb47855a74fd53bd47a8ab594ab3cbd4a72023caecca0f2f5929829b)))))
(br 86
(br 103
(br 125
(k2 6 12 0xb143956398b12ea44f310e38a6c9f1622c513158ae55a668d2268aa0c4d8e6419d48988f669e633556c91237e9369687ee152d564d584ac299)
(k2 6 12 0x9b3a47e90ee7809e71320337156a709b326027f99b2b10f2519274c7c649d276c648c8972348ca0e2625a8d5d8f32361e245564748381bd43d51946962b9))
(br 96
(k2 5 8 0x3b445b9c84ba4f57697e46aac21d13799de8e9dac911a122e9474f5558cb459c6b1)
(br 75
(br 138
(k2 6 10 0x84a648d4fc8b0b1349e6c9286623365a32487808ed749d44fd56653140e28b26d0e468fe2356b4b47da5a6323ce6d5)
(br 116
(k2 3 3 0xb12ac81bb499)
(k2 6 13 0x40480a33452123aa8b1d2123d0ff6a9569d5d50935435196328e9192c53aa2bb4405418ea332d1aa84b14769567f8ed4e8ff5884fbce5a3cc870f2ab3edaaf50791d4a89c46a9933184a3acd)))
(br 47
(k2 6 12 0xffbaa66b11ce2bcc41a66258a443d4f29d106754fd571d131262f34fc7fba5fa96a642adea80b547ea02c910e3b5627f8a1798e92c5ce156ef2fd016a8d74059315)
(br 40
(k2 6 11 0x1252e47f99a509722c64afd1da7fba47487fbb56250a63190734c8ea8b1a6628343c64459ccb88a446a8498de5225c843d0531628b13b5d31510e648eb01)
(k2 5 8 0x284324c238a64653249998942588ed748c9809d438942589728d))))))
(br 78
(br 92
(k2 6 11 0x196799ce87065284e7708bafd19e73a3433c914692e4f8fd30d2f2d4dc19673195e5c2232e127d82f509f235fa4892eb10f55899e33d1946b34235967e97e779237992d7a88cb0e1e3be06ed)
(br 88
(k2 5 9 0xfd38432c64bf329426b9963b897478cb3d87567bd4328e37a99625d7e4d)
(br 97
(k2 4 8 0x6690e82bd501335ea8f90e8ca029b28ce3)
(br 85
(k2 6 9 0x82b2c82a9cd565b5e0a7d9de20e03190ea8398866cc54e47cfb67982f514b808e22e6ac9e4877aa6c7ea468ca0a608d5305ea3ed9ea118230602305ea284c128a46bf)
(k2 5 11 0x991c6c926c80a4c8d509dabf20a7b33c316463d99ea314e9f)))))
(br 70
(br 92
(k2 6 13 0x8ca268ea2a4bb3c7aa7c9793ef309167b343f536e709f25ce22889bb89e22454e60bb476ac4b085da699a0cafd918fd8a982a11ce6092ec5)
(br 122
(k2 5 9 0x4b45da0d424db3c41b347105da859e66a442fca7589ecc5)
(k2 6 11 0xe2f344daa6498258c6431515389836d0a76298264994b68a76296260d84388cd62d5488ac2648e25893428976414430514170a67b3453b16320a8c24a2425fb23aa9032ad82a1)))
(br 98
(k2 5 9 0x9f2fcf31764d3565a66a842659aa717666a44c113eb9)
(br 50
(k2 4 10 0x2ac7a7ebd455b856d5093653898bb522d5)
(k2 6 13 0x3d4e2a16a9225d06b92274a4cc91d298a644c9d57e26c754d97e53a645d1348884ccc511465d23a4f2710aa2e9cc6f1c532439223ca8438942f5558104cb3a942f549450955621629128572cd)))))))
(br 34
(br 86
(br 103
(br 125
(k2 5 10 0xcd4ad9a7ecc567091949aa7fbd44b5eb4b125849eab10d584c64425fa9699ae909b899d301)
(k2 6 14 0x47ce94ac244b65da3441c3dea7ea067992f1329c25c832edea7ea3685a6c439763990674a0679c043fdd25299a4d9eaab09b73a2691a32819e61ea9b4052eb9))
(br 82
(k2 6 15 0xb142bf47e99439dfb25324410a42156234d841e69192a8446ae46ad54c508598c74428f34b52e4689b508a3558916abd442941244a14b4ba1225dac8afb9cd53246610e8b2148301)
(br 96
(k2 5 9 0xb13bcf51eb31212e955bb4e325ef3156e7202c9)
(br 75
(br 132
(k2 6 12 0x6926461105191c4809f67aa44d7284c517e89ab3552ea7aabe4c9c6b10cb978d65f975588714ad9a3262731)
(k2 6 11 0x1fef5404691c4a3ac8ba3d56258a622e9c4992847a3d47e9c59a3f4c2430d2325fa209724c942588b176a7443dea428e230cc458ae4308f389d84f57e8f58c8f51c65a264d5326028b))
(br 47
(k2 6 12 0x1233a5fe81a162448d8ebb55b1da3fd564c5e673992fd0ff76a6281c6479a3a6abd429d137f8fd859eb3f1aa64c0448d0b559634d)
(k2 5 10 0x3f51909985ac438e62f3354c924506a321c611c556739aa648ff35c712e51aed))))))
(br 98
(br 82
(k2 6 12 0x8d22c29e02c29ea5d26e5a80cb5762eeba1cf018e94e469014e9e450860c04a19689a4e91a8709d438e1234e7116f33cae47da8ccd)
(br 106
(k2 3 4 0x2fe128ea029914e91)
(k2 6 15 0x405098cc553e749094c9ea8d0e7469744c9cf1d1a427dce4c9d45d9e64cc44136e72ed1a7f9330b1422853e4c8992754f050bb7394e9314e2ed423c8f64397e608cd4893a2228093e3ca7572e1)))
(br 92
(br 82
(k2 6 12 0x80a144d5741e61e9787978845bc54644dcf1d0e13ccca970f6a71dcf212e771e49f2749b34832bec573c50e1163cbc49b428771951afd06546a0315)
(br 102
(k2 6 11 0x58c55113a43ec6ae70e9445f6cf01d58858bee2242ccb76c6439d6276cc4235ce4f9e67680ea359e05071a5d624653e274a2509345889b22d9e3dbd44f99e2e8f725)
(br 70
(k2 6 11 0x6bc64cb3bce92c225d62ba8fb55622445614189f26dd23a5e2fd0bf3a5db1d286a145c513c59e4f9da29d623dbd44f96212eb12fdda3b5d315)
(k2 6 13 0x2c4a726ced13627ddabeabaa6c94651742fdda73aaa3d9af0f439cefd465c21e48cbb53e3b476ac64a44cb167a7433c78962fd428caf507b4d8ed4e8852759e2753f1d1db15))))
(br 80
(br 102
(k2 6 10 0x3ed2525c659dee133ca54c44c4aa2e89a123389464a4954b09262123750d51b191542ad844dc2c547f9ce4cba46a8b14a458a9c2144d9e33ca29f88530d2ef5)
(br 78
(k2 5 10 0x924b90a21523aaac23ee4b051ab0110b31156cf20ac1)
(br 106
(k2 5 12 0x23243994711fc831541271320cf2389741d0b5ea26cb501)
(k2 6 13 0x3a509584af90699c65595152d82a340838caaa71a3f054b51a92d34194f23b8794bc872454a8c8cf2ad34ba0cf10aa5304bb4d0e85a3a9131135d962cf08344d9f170baf31565dc151af5))))
(br 116
(k2 6 14 0x14eb1305828d488b184bb52d11b1d20b151825d13efd11d4158246bd43d562650bf46982244bf76936751fa53a6413629dfe9939c81bb4489c42646a8d55986cd)
(br 122
(k2 6 11 0x1566a8f2a712d3c9953644d4e3f482a505d5393453bb4bf428cab10cf3050a488ca711d435ccf2fd628d131558e26793325d5f35d62cd)
(br 152
(k2 5 7 0x1de92c6491769fa71274a51fa5f826a745fc755701)
(br 140
(k2 6 12 0xb11c2c2aaca34887958a4acd304d5091414c9558a7589828a9aa6519a4b92260a14274ca3c90b01)
(k2 6 11 0x10a1759a6a9fb255548d16213f4d9324557e48aac4da9602539344daeca72fc52a0aab1d45fb544eb044e94a918091a65)))))))))
(br 14
(br 82
(br 80
(br 102
(k2 5 11 0x4d155313cdde7daf279263293841dcf2fd1c76d0f282d8453b1515)
(br 126
(k2 6 9 0x5115cba994411743ba1458bc47f8e157cf12c662506027903cc04873295a478ee99079c1a0a32a2761)
(k2 6 14 0x80c54f15b44398a849628d35446bd41bc67226fb338b622cde39a1c809762a21d137a8f522d62109aeb14f2455aaad18a18b133ed1a175eb05)))
(br 92
(br 120
(k2 4 7 0xff3197ab2fd18671976b10f22ea8c3ca5e8d)
(k2 6 11 0x5f47508eb9c97568514ed047e90e9b136971fa8ea2e1e21e979b91326cfd7398a404f53f5f67902ac0451ba862a1c793d53a3d49a2e8589e63a650c5889628ea122c5ea8d))
(br 86
(br 128
(k2 5 6 0xea439443d489a4a21e9321a5934126d137391f4c5563fda51ddf610b1d036fd27d9279)
(k2 6 12 0x4a499ac4bcbf4a0c742c43ed634112369b0c54474f30910f7a9fb511ea505fa5108db09eac13ca8234abe7a9252b879628794c83d4be798e9411d62a162628f475306123cd9331))
(br 71
(k2 4 7 0x33daf0543cf15898a41582f5)
(br 98
(k2 5 8 0x1fcbb469a439e3a4699a412376113b01538ca79080bcce13c8de4ba648093a73a3a46936c1)
(k2 6 10 0x34a6c4ea3efd4d8bab68ee2ecab3bccb8e8a321c5d6b994410c17f882962fb1f64120ad71e455c7d4e23a791443f4f2f130536f5))))))
(br 96
(br 86
(k2 6 11 0xed116e70ba28bb4f24551a3d4ea3d47522a8d438ed3d57eab0ab3a8e976b3c768ed07976bd465bfcef559c6b11e680a3a4d9dac9)
(br 78
(k2 6 9 0x3b4ed5fbd51a3a986b92842857e77b5439d72c51729f0f5559aa679924ca26a70f565876a0af51957eb1)
(k2 5 10 0x4745098a8c85a413147ab54b98ea152d15658bb4779d24f96282a322fd422e58a285aa8d)))
(br 103
(br 92
(k2 6 9 0xc311a4e9f68d21d06f5186ed16122d1a58b3476aec4688d489515888398a02ad4b6267d88d568ad92a2a7e99a30dda9b)
(br 116
(k2 5 7 0x50bd4fd3b4991424c986cd11a9b4d9465d9f63ecab28d62fb89bd4fd3b499b0a02ad)
(br 122
(k2 6 10 0x9d186b14e9aa46946106854b5764a4b166a841f69128556a723206e26ac9299cbce1ebb2ac89cdc6aa268d94962fba89032570faf857ce2d51d4b198858c3e3a4b448b5602ad)
(br 140
(k2 4 5 0x2c556a1669ab314055a24576fb)
(br 86
(br 143
(k2 4 5 0x39cfd89bed1d20298c54ed)
(k2 6 15 0x66ab680cc4a7545372032b0c980a632520248e631322a1e60291122455014d91566901a8a84648c947499809db6d21242513989235513184a4a2ae2ab104d923133f5f6669db61))
(k2 3 4 0x80c249d40542fb))))))
(br 75
(br 69
(k2 6 14 0x192a10c34e91ab926446a7cab1721d5ea508a14f992b11844112c871929b3a9156a99a0c8712483a944494e9152c4fd184309d48ea350a3ccd57a98aad)
(br 79
(k2 6 13 0x38ae4ab35ca314df6918d781851b5de63ce6e35e56324f3718d738c8d1c67939996ad14b19b2b569ae719966198a83)
(br 59
(k2 6 10 0x3d1628086ead1c4b90e2ad46942314ad4c8ad3a90c588852b51a828ca629e44c91a3360a7a899628eb0915a5c9629d)
(br 49
(k2 6 13 0x3cc4ce73fd239d86b79a8c5887953a4c64b8cc30a338e762ddec73986226ad4397e539c69b09d424a76a972414d558bec3d54e8f8ad779362b6022b473748fb4651f999056b8e93bcd791986ab)
(br 78
(k2 6 8 0xa275194a11d4adbfac4588fb569e47d8fb559c4b17a8f2629560be7514485568bf2acad38da470962b9)
(k2 6 12 0x991aa711d41223aa1c3ab255a1d5421f6d531532314cb090ca668ea628755690c851eb1d2c4e7264c956843936fd30cb9428851eaad668b1828853289924d8a79))))))
(br 47
(br 152
(k2 6 14 0x3844898a5c98626592a32c46a99aab0cb26c712fd561c56230cb120d724c98a9d1038e9d2ff45d568590e879e62adaa1aa875f887738fd43c32d56ff39d6240592ad)
(br 138
(k2 5 8 0xb9584911728d122389925cc6501146c511a91558c5505aa58519388912ae026494142d62ad)
(k2 6 9 0x4cb14bf2ac62ba47497e53ac4465624e97e4c9c414e714e9222c5d262c942c5466191a4894eb9066bf474c76aa1d2fdbc8fdb08d71db1d9287fbb632ad)))
(br 40
(br 145
(br 86
(k2 5 14 0x12524a75264839890e21d423b8ff3abf448c74768d4d53142ac64284aa62ba411b192868315)
(br 98
(k2 4 5 0xe1274a72845094e9f1e699)
(k2 6 17 0x990b932835d1955a0c4fac4792645c9fce29d262e90b16690e41afa555743d4b44d38838bf505464834e8cd30922a11228c9427497421dfa769d27511541542748e93b6a246572465e28d)))
(br 58
(k2 4 7 0x10e418c2324614597274ab48d)
(k2 6 12 0x22d2d1aa0d4ed354730aa875689a1a58a32a4427942334c5194910c548ab4f18c962445d25ca3445a3280ab2555699a0aaad15a5d3b70a2b49a4c4ca5c866c64b93c51a71)))
(k2 6 11 0x2c4fd5b55d1752d3898aa11163a8c239c73a85624f9da1d592404baad1fa768e25c99406524c24c3335421c851a2cc518aad30845a84e9388a11c5728d)))))))
(br 59
(br 82
(br 92
(k2 5 8 0x98a3e629e44753b551161949d4b9013acb47a8a28d10a3c82e9e45a4755d2691af111a7e8f2a1)
(br 80
(k2 6 9 0x3345db14f519b252e9eb5d5b47a8f26a98a66cb4789763f8564cbf4425254d9e64057626dea265faad1ea628f52e8ca8d)
(br 128
(k2 6 9 0x3c45d3247a98b2d0b408d3438d86fd07962a74619324d0d23ec73cb4f28788728c739e48f92d8ea5efa1e43ca6592ad)
(k2 6 10 0x161266fd4b4828e9e2f515a3d6c32501e5eb1d2655b310fb4c5eab08824d0b17a8829296f988a26520a20abb446c2336621eb315691b4c582c5))))
(br 96
(k2 5 6 0x6ab144eac47694ee917e46a84679c261ae422de681996ad)
(br 103
(k2 6 10 0x335865da8410ef55d91e39ab43d513568ad44dd261a6c26d5aa71326a9763ac04aca1efd3d62643cf1a18bb3389b74846962f58c8a196a02b9)
(br 75
(k2 6 11 0x990996aafcc917e912748d0669d5926a9ce46ab47fbece740d0b518f62b51671ac4739fe799c2b910a46936c3)
(br 61
(k2 5 9 0x19a9953b14912e45ca7451b0cbb11946893215ea3f48d5c88d3a8b94e9aa3d59ab1)
(br 47
(br 97
(k2 1 0 0xb9)
(br 115
(k2 3 3 0x24687234b1)
(br 127
(k2 4 6 0xd56595a539f6b1262c5162b9)
(br 159
(k2 5 7 0x246bb20c91a1d6b246378fcb595c669225c9370b)
(k2 6 11 0x23499162c964bf47eb84c59190bad9aa871235694e21d7648eb6f30e13b6466a9234c9623f162264769fa70ac46bc148d919922b5e66f0d742cb938646bbad648de74d)))))
(k2 4 6 0x7ea84c5146875891aad12556a442b562a7)))))))
(br 69
(br 86
(br 82
(br 122
(k2 3 3 0x21e7fc752d)
(k2 6 11 0x3ec98a02f339c328658abed22808b1404ea2b2a680c943abf44b60226f318a8525ca7216379406131d131b69fa1fb75b09319298a3f63a3f672326024107dc2e628e8719e76f809fa99))
(br 96
(k2 4 5 0x3a5013d455bfc64bcc44d0ee7)
(br 75
(k2 5 8 0x989e4b9264469561fad74c98430d8443993011aa43992a11f6318e63aa2648dc6b1)
(br 33
(k2 6 9 0x2fa36463a8a2b1039c551a3a88d289840a3153a8b12f8ca0cafd455333122a4cc04184652f865288f2a1)
(br 47
(k2 6 10 0x21eed1fef511b0b0ef588ff3d5daab3cc46b9c405569891ad52ea73956629aa871ae8ea46c91de80a62769fe7484c4ca61405fa99)
(k2 5 7 0x32a45da3aaac8a91585829c8dda73ac44555658b544d8a16b99ac9))))))
(br 80
(br 70
(k2 6 12 0x4297c28b34d531462972194a31532994ae2e87e2687e95d15288d47e82d2e49a288bb4d19a7ab3c3ccde6786f0cecf418d73f0cd454c2288bb324ca3d59e4318a195723c5eaa52daaa98a5b4bac1)
(br 78
(k2 5 9 0x732333c15ca26f20a7f1c24297c2ad0a5d20c418fe910ca6b)
(k2 6 10 0x48ca2678be3ca143cc251518a3c9aa66cb470880a960a969ea4b5aa42ce14282bb84cd629747a85d4285d5295f669554c852bcd013345d3c8788ae4ca145d1fc9afd)))
(br 92
(k2 6 8 0x234e13b4971a4657091a9d358be4191e4bb3c46a9c30cce5d89d48891668eab11624d788b14b8fb898512c51a23a7ebc49d5182d234f2a5)
(br 98
(k2 4 8 0x6a8f2a5235e6a72647d9c2bf07979aece7)
(k2 6 12 0x4b936a52ac8791d66a3aab1628d1e54e1057e4d8269a426ac479234917889d41bd42c4ea1db1d3350a335322c448a9c4d264c146ba44e8a19eac329cab5289d5f86ac04bf4c59265)))))
(br 49
(br 86
(br 96
(k2 4 9 0x10329dd2779626597eab1971338cf3)
(br 128
(k2 5 8 0x6e9917ccf488794e8974cb54559d44db24969aa8e8ab64a5ea5)
(br 88
(k2 5 10 0x6a992fb5ad4b1ce6b32ccf0a64b88e2149a424fb35cca2faace31da8b9ce67956bb)
(br 72
(k2 6 11 0x3d4be3fe2a139ceab0be8ab5417daa8708d7a9d28488d8e8ba3a5dacf1ea2ae124250e9712e991fe0a6ff7d99e425e6a5)
(br 32
(k2 4 8 0x19276aaa3aa827f4ccc49d)
(k2 6 12 0x46944ab076aacd528c8c2888421e33150a54299210a512acc267a5c87324f225ca54c8238e4ea12e9932443312328a94a0d3310a57a9e4290f234c643cb24a25ce0425e823f4f361))))))
(br 92
(k2 6 10 0x42b0c8d3ed9e2358633dda70a6c46982618f53ed9e384c33da744b91e14c653d546b10b1469c2a71e2468fb7a9c61952e3ed36a5)
(br 98
(k2 5 8 0x26cbf0f63849b2fd3249a9c1fec27a9ec3c9269b5391e6aa945393ac1)
(br 50
(k2 6 9 0x1daed428e94694eb117e7ec04558ab2c5ea33e4a91a748e93ac91615388faaa9b8089d929552c2b129d1e0f27ec044d98a942c53a5389d649ab19)
(br 116
(k2 4 8 0x8d29c8f2683542ac441244991565f946cd)
(k2 6 13 0x2744da94274c1208521a84135ec20886a8f2fd6210439a9cd7404cb2029b528912d226a948598bd413485274917ad540694e934857ac640f147ac49120ac17aa3325))))))
(br 29
(br 86
(br 67
(br 77
(k2 4 7 0x1e4670ea41284ca3386c3ace4559a4cb)
(br 98
(k2 4 5 0xd52946a9e46a9a475176e7)
(br 65
(k2 3 5 0x19e2b8d255464d5)
(k2 6 13 0x1a4391fc5533d291047f3bd56478e671976246ab2b8589928c954793bd47750bb3f8725187f38cd68c8b11fc9a778a3274a52a91f5f02abee16749ea156023064e1dacb77ccc2a8ca99))))
(br 85
(k2 5 7 0x858aa4cd36790d6750794899c65a0277923748cd799fc10e2a0fe91679823053683)
(k2 6 11 0xa319e9b1d56264a5c5d1a4910fe6f898f27190a659762ed2251a9426ccf3f94e4ba647984d9931d6786f33e1609b679d45d1a4b11bc6b73a3c25d323ecc91d49b6784d99a75738d283)))
(br 98
(k2 6 11 0x5052f50b84b912679a9c3d4f3709269d14e2fd3a608a75db545cb9c4db9d3a60976174795389d168650ca9d968f3304bb1e8e78e99aa5)
(br 80
(br 126
(k2 6 11 0x4e9e4491844d0f26a974cd08732932a5030c943558461c054a7a9d44c8f20cef15290f4b95f4ea141d53a42944194cf15)
(k2 6 11 0x2adaa5d19e4db3c851c25d7a8cfa68f5609053d64a416469d05d7a85d8a85d82a94354e12e906288c21e54a136a54c4974290545532cd))
(br 92
(k2 6 9 0x21c3aa3c970ba708fd438fd58a14ed09761a4648d3f7e9950e25cc3305ea4744db9c3dbed4a26c7b20d9e9d0832c53a429cecd)
(br 50
(k2 6 13 0x3fc78bf4f26ba9455bb42954ed532c4bafc589da91202c913653ade74a64558a0c154e6597e9d1564893283)
(br 20
(k2 5 11 0x58982c1474913341aa65d2851553d4827517e9d041275eb1918274c04a5)
(br 38
(k2 5 7 0x13a4b99af51014d91ea5085274977ac64428f2808c32510a2a8c2348eae9)
(k2 6 11 0x82b05da4ca142fc354cb34668c12aba4cd4293a52bd458842ac4824e88f52de43f50a06a99668589d43a9a42aa4460ba5eb610ed304cd274691e5eb191827494b01))))))))
(br 96
(k2 6 12 0x105106768eae94c44e904235dab9274e13b513428ba3c8ef3a91d52bd4162851d4a57a905749432508f52a3a4e97253b14848455d27a9deab81858bb596719e6ad)
(br 82
(br 92
(k2 5 8 0x2c5e228a343f8e63aa85371426f0f14394e79146e7)
(k2 6 13 0x24cf29b1348f14ec50797e8fd58882193318aac2245eaad0ba33cb4511513399433dd4e68d829956671cd0a1ce122acde3bc4338cfe0c52fbd4fd0a6f12aa6511cf2a1))
(br 103
(br 116
(k2 5 8 0xf555a0aa126cbb14eb10fb4dae419c8d7d93184a2e2c65aad)
(k2 6 8 0x136b94c46aa272521331284b1162fd7dab54e56a62308fb29d621369d29d7219d065d595270ba42b8542f511a284a726df616284a344d93a4694e499e5eb19))
(br 61
(k2 4 6 0xb961a6cbb172b1264a6a7426dd2ab)
(br 138
(k2 6 10 0x19ae916319142588c248ab461ae424cea569d42fa34d5314fe5b54d1d2ed474ad42c6c354ca2358b090f146856a65064983f9945d5082fba4a13acb4589422e4509448c9851a15a8d34876ba53243)
(br 166
(k2 4 5 0x8321e166a9622c58630dfe5f)
(br 145
(k2 6 12 0x1569128c56b1455ac4464ca9d1463f8d5234ad4190ea11068d21c7f32ca3509762ad0308755bf443a8d5a6284192213aac3342d7e5f07f19c509cd56a7)
(k2 5 10 0x4b194551d52258942ab15ac9162c30c5669da3f47956a36870a142a3a7691b56a2299))))))))))))))))))
(br 79
(br 74
(br 96
(br 86
(k2 5 7 0x1367fc05e7151d2eb20270c9475b2c25dfe7996270a32f5)
(br 78
(k2 4 7 0x29dea5a9deeb1ea9330ccb222b9)
(br 70
(k2 6 9 0x87a23012023bd7230dd3150bb35c5dbbde6c516aef315720cada2aa131908cbce0277b54809d26b83c89240ba53d35d4b05)
(br 54
(br 150
(k2 5 11 0x26d4a4cbd52b20ac51eab9192ef162e93547ac6420ab2b5)
(k2 6 11 0x2843cc8cff50a6ef51eb1939c33ce17ac94c91013a5192336d7fa7a35c73a9c37bfce629c809d220deaa54651f05159829d28c8b192ad443d06ae992d5))
(k2 6 9 0x62bbd193c9fe52a1e5d96250bd482962e91237aa3216b112958a3d4a735c7fc049fc660a106f50a17a9d32b1057a9d2d71eaef96d04a1464c52d5151ea5ac6c8dc167a5d)))))
(br 103
(br 125
(br 92
(br 155
(k2 3 4 0x734450146d15)
(k2 6 13 0x1114bc2bc6d27506202494688d50a1c10e53b389c19e9e4788e3711542e9e45656879ea6aa5b67275752b54b4bcb5456329725e0e641a5d15a78ce53c87bf91e57096b56227ea1659e32e7))
(k2 6 11 0x43c05924dab4a12ec65a94385425694aaf0bb8cbd464a9c82942738e124448bd4bb2749b2bd561ed2eb10552b453c65d61ccad70915988e12b48343942b5))
(br 101
(k2 6 11 0x23276a361d71970a070542c43d5682bf52b0eb82a1e7ebc441519859d68d9e276ba42c60a97a56938acd0c55cc4f18792343cf14b5faf5)
(br 116
(k2 6 12 0x859ef7f9192e739dc1de57732ff5b1862570b5ca0c4d91ca19868b9d76708361cdc50e174f25661a16ada9e8f156a7)
(k2 6 11 0xf28f15e25caf2ec9b6196256bd49588f5dd0c47b0c95bac47bcc2bc971e52d95a0e0239c7ac3d194d880bce6eb91563ae02a7))))
(br 82
(br 93
(br 70
(k2 6 12 0x53445722c94e7a853534f350bec26c535389b14df65352d628a7179eb0127a7a9e245d0f356027714e0e65d3b839a84fb298872cb8c88b2c405e61a4f3889ea3ce16ef)
(br 100
(k2 4 7 0x4f62afb40436bc5251331b67b051f6d5)
(br 115
(k2 5 8 0x4d8eefb29d011f73d1f72b040bedfa9ea845c9d279)
(br 35
(k2 5 9 0x3d496bfcd54152d3c8493a5426d1427fcf495934789de659f65d)
(k2 6 12 0x3ec9b29c7f9f63ce123ecf3859238b90b45d621dd86a10e653bcc751ff2742d172c4c350c3c1dcfb49c670ba3da9ccb5087b050673687679)))))
(br 97
(br 130
(k2 5 8 0x7fa5cc24b897508af808f2e307965a8c308927f1d291)
(br 100
(k2 2 1 0x405c6eb)
(k2 6 14 0x20480cb5113b911205c6970cb919e42364737247551d34b2466f25680a4640a0c314fd4dc7646cb63a5963a50185a8442d4221665a5c5b1428d237378b8c741202758eb3f596628837a891479370f)))
(br 92
(k2 5 10 0x5735497969cea31faa13c48d1fe2aa37fa468da2e20e16588f179b5c25d9679)
(br 98
(k2 6 11 0x7fbeca3418a3718c63ed0b28cef2363fdf651e166ab8ce623483498a120596af102309f67f15e91)
(k2 6 15 0x40c14e12859675a163fdf6205ae4b5e6af39c284b648ac44055a7199666b2464a9c649de7d962d5)))))
(br 75
(br 101
(k2 6 11 0x9d3d461a167694245dc2af216a30818ba1655cad17212f521719768ed468e188ae438572c511970ab4569dec9)
(br 97
(br 113
(k2 6 9 0x172531dc570b5858e2318ec1de16af1fe634ccc65915c761788d58ca6ab2163f4633cd7257863558ac45d2b318b53b85eeb)
(k2 5 10 0x17241ba4c53d47617274c2c565a877759572b1561de162ae564ae2ad7))
(br 98
(k2 3 4 0x1c6af2d5031c2d7)
(br 100
(k2 5 6 0x859d6d74ad192b4e705455ae4399ae31562ad6aef)
(k2 6 15 0xef0ab96a46fb4dc778d72b2bc77146835c942d51deb50ab445fe061359f688ae4a16a96ae31115a84465aab3cc4091a76c54e15cb5c0da464c23cb54693b48d5c96a6bab41edf6719de455aeb1)))))
(br 61
(br 93
(k2 6 10 0x172779598a4add27ac9c2e54249d9233b2c659df4706ee316a64a1ce716a1e6ef21301212e33990e285ea2a9d6a7)
(br 92
(k2 6 15 0x9d35ca30e366aac5d119386227524e70a04668a13c46b0bcb513a5ab8daef307f8593a6bac4a9a4a669af414cd562ae5a32e3241a1e5a885c65e235d46ed1f6238ce438eed5146e7)
(br 90
(k2 6 11 0xfb26df680a622764ad74641a5aee31256bb346ba8488ba41195385af37f9c2669053fc40a227b9a44eb85aec5)
(br 81
(k2 1 0 0xd7)
(br 98
(k2 3 3 0x2146d3349d)
(br 102
(k2 2 1 0x3b4f7)
(br 106
(k2 2 2 0xab42491)
(br 101
(k2 6 13 0xd737a147696220d274e85889e9d43aac7690b76d656f558de91192122ab8496c38e0a788de55a5a6d06348a4eab16c2ad3b05588b1788de6716f19c9d56556a71da790b6379fc1fc42a1d62a1)
(k2 5 8 0x2746d6ba33053ecd738ceb4e9221af251de91465daab1014660b15)))))))))
(br 54
(br 117
(br 93
(k2 5 10 0x88a0a414d24465ab5105719dec91c6b12225cc947db545cbd4ed)
(k2 6 15 0x27596b1196ed0834eabcf529cd50fb98c54e14b519405924e8f257ab4cd15e7a9226b8cb4e891559111e59ab90fb40471c15927695e9299a53ad447a56579721d271ad60238dea2e596c3))
(br 145
(br 101
(k2 6 15 0x508fe5d95ea13a87258bb4691da991daf10b1559e3050ab50a343355648972c31ae2aad7a1a5a4b64e33c2c10efb849aec9)
(br 93
(k2 4 5 0x7fa4efb172f51fe7aa9c1790e3b94ee3)
(k2 6 13 0x30c30dc62d5e65395e6b05cb5ce36195f0b0d671bec35d2b41a3681a167d96c26bdcc72b3d4ad6b8d771871a0ca62b4f525699b8cd619ae38c8c9538fd77884b24d7415f6ab)))
(br 159
(br 93
(k2 5 12 0x98a7aa7a4e3bbec7dc64e91f642e9f431f65ca3c4cdfea71177fb8c82a32f5)
(k2 6 13 0x2bc8d2e4cd798af2e5c2589aa9b0fb578af82b14cd799da6aa0c1d4836293a6a9c66ba4c3ed8aa71c610ed75caac5586b98c937d9634ed0971b242d5316b9720b54db5e6e58541719eac3))
(br 138
(br 33
(k2 6 12 0x789fe98b2c2c6329b1af2b1e67ecf4ad0a779b1423cd729de681c0476a0685a0a2ed62e90cb5c962798cb55876ae576ef0cd468ba4c8ab8ba162ae0a4dc8716ad761992e3)
(br 173
(br 93
(k2 4 7 0x4163299a4efb3bc559f6e315e96c04ed)
(k2 6 9 0x13264a5a3910657922691865c9d4799118d842833c51b1e25b8591b3cdf76b5595ac324d6a3fd9a2a8cb338b996a3c66992558476184e32cce24d4e7918ae7))
(br 19
(k2 6 9 0x32572e7668de9b62bcc238d655b0d56618ae3597633176559ae6196c30d0a33976468e2532adae425c696909618c32a8a1c6cb69732d5d8e7579cc2ed1e399c63cd4e2edce3ccae385e293)
(br 201
(k2 6 10 0x9b61976e90e995962e93f572cb1de4db142ede610e9b6192b30ca70116a77cf462a56a7a7a5c99642592fb19a64ab48294f7985dc0455cddfe648af21612e3)
(k2 6 12 0x2accb16355aeaa3c65430cf876593784ad7031975320240543559968cccc40666a1aeccb50cab8c93653a7a989ae40dde71c6c2c4bb8296a5c98a24592fb)))))
(br 33
(k2 6 9 0x2d606d555c443d5571724ec93c466a967bc6432455b0ccb9b8ed7f9ab09809de669aa95a3219d8a2b5eb0f119769697a8f5c090b78a222acadcdc58c6455996c98486b9df113a6eb1b)
(br 173
(k2 6 9 0x1ab4b49d253b48dbd47bc047fac6b99e7190c985841d0d96355f62e5e632537618b973c248da32f1)
(br 201
(k2 6 11 0xc955c6d0b3ee5679a1ea19fabb0f264b2c889968ba0c46d76539f6859e69311b658ab889760e6ab32e17530ab4dcfb6594e5a99262c0c9ba86659eac3)
(k2 6 10 0x46d92ab24c7f95a937dac641b2c44636bb12765d4c5a95687b0c46e6ea191197a1e928cb8bc0c1d5564d89b3ec8daece6176c5798b129d2638596156e11a499354a13258627))))))))
(br 117
(br 26
(k2 6 14 0x5752d335154f5313845ca748c99aad23264c94e93c50122e6ba4a5cbb4769ae969625395e6193305)
(br 12
(br 101
(k2 4 4 0x3c507053ed1976a0ac9102a89e28d)
(k2 6 11 0x22aad2ad1915b013bc8c9aeb91012b5193ecef64ad4749ae7ab34468e34056a7a946558e33a686c31aa618c35aabc7a88ca1c2f1ddc622ef5478b58092d749debb))
(br 33
(br 107
(k2 4 7 0xed819da8aa02c916af33c41e3254059305)
(br 116
(k2 4 5 0x30ce344586b516ab118705)
(br 71
(k2 5 6 0x2e4ef32455b345d9c6a7256559eac317258986cb)
(br 53
(k2 5 10 0x14e8ba4a4c5eaa1925b3b2c84cac64c04abacee319a6a992ef)
(k2 6 9 0x8b94e794c64ab39eacb0b17a94e92d0c70a126aa2285bbc618ef64c045548332dde0b839aed4e32ca74c54319a6a95aef28677bd48e2ee0a6199ae324acb13671bd470a2e85bbece59)))))
(k2 6 14 0x3d5768f1aca3b8c2f176471767711aa7176ef1c2cb172d71013855a999aa2acad2c53a46a5a35c8f8a9334b49d82b247fa22799eacd0749ddc6478e35c996c3))))
(br 128
(k2 5 7 0x172bb0f32ed1ac55ccf5fe61a5a70ad446b24ad)
(br 140
(k2 6 9 0x7fcb54315ce32bc2dd2568575c9df470e396a86749de87196930cb3a68e71a3c9b2b4b959ce35586295ecb38e6e672861ccbb214799e943468cd498c2a7)
(br 116
(k2 4 7 0x1039bbb4b54b4f12124dc1531)
(k2 6 11 0x11b3c47fcdc5ad843fa629eae464ab459e6e849fb413fc45d1b111e6f13267a56b8c0bb439aee329de69ba62c50c53368295866d05da4b4edb68ed9885abb56240d0f70870c467aef)))))))))))
(br 44
(br 86
(br 132
(br 112
(k2 5 9 0xc96492e75becd535c92b3c325dec10ff97946cb1decd)
(br 96
(k2 5 6 0x1de873dc43a94529749e9ea97996ed1563a94ae9)
(k2 6 12 0x7945cab648b96a8a3629d34133ccd0976498a19697988978a8970c855b24b9678eb4c702369c424a7699b31354f234aa2410109b497544a564b42296cba087db259e25ca53fd8aa1)))
(br 140
(k2 6 11 0x3fcef769df15354b533c45592609c2d70b57091a6a86aac592fb10b77b341b5c266b141fec110ecf1f76719ef75898a40cff66bd476962e9)
(br 138
(k2 6 11 0x2e4d732ca1324429c6609fe208c2e35c98a42c9ebcd3777d0458ce4989632b0e781a16e90d5589924f58a3266232cff61682b15e458db4c52633dba82e6dab1316722c5d2fb)
(br 126
(k2 5 6 0x38caf32464b5d0b7193a4bb2c6591ecf1e52e4bc3d4a42df67391ab9)
(k2 6 10 0x98bb4ef1038ea2e7b9f685c944694248d41559674bc7fb2c873361e25f0f7dbd47fa72ab3bcf53de3a7da06e926e779ee1438da3a32e82ff25f51283177aa172d)))))
(br 98
(br 82
(br 83
(k2 5 9 0xcb3047b20c731969d3343f21d057d9c24148720de63ec9d649968b0a12e8c92350ebb)
(br 65
(k2 5 11 0x754b93a8099240b0c1ecee335c6c14451d454ba438a64f5ea74abc9e9d2b91723a91aa3)
(k2 6 11 0x13626d0173aec5d8ee8d0f348d1aaf186970da5d8d246b2425cba459744113c9ebdcda2046d96833a2c813dc871dd1a4259aa106d3fd424b9cec1043a34ee4d89e74946b9)))
(br 96
(k2 5 6 0xf788b9c5a9ce81509ce5c95ed5048a9de64ec1439d221b50ae1)
(br 75
(k2 5 12 0x3b96a275066b917658cb46ba48720d72c316a6b19a64a850515e659225cb8441b9c4891aa3)
(br 61
(k2 6 14 0xba813499a4dad429d426d32ca30da2e96aaf06d50a7a96aec1cecd3a502709aab915e9e9725a9c4509d49e8739b55e3557291)
(br 54
(br 138
(k2 6 14 0x48bfc48a34857f8f384a9c7fad4a1384cd32c0dd1a5aa7ed7106c310e2859a359d25aabc4f4cd2ed1a349c25a942b9)
(k2 6 12 0x9146d22bb324489c475176851929d202918ff48cf35393f6aa344db0c8487fa35373549d284e39fabc26c8d20e7eb508898674a367e6a9c2b9))
(br 40
(k2 6 13 0x418d6338fe739d24f5aa8d15e509c40651a811425d08d53942851f6275c651922539961c6539aa8d5d941544e75cc8c64a02504f1799c2b5)
(k2 5 7 0x3fabcd28d28c19d1abb1251a6688a40ae4234cd40ad429d0e7494685)))))))
(br 92
(br 102
(k2 6 13 0x79cdd234ad37889faaaaa2928f33553d84b8c889fa495dacb10248c849fb0fb892258ac24b6a2f5091285e6589aad0ac2ef1426b9de8a9c68487988cc444556245ce1d48d409119696ae9)
(br 90
(br 81
(k2 3 5 0xba52c749d3ed0b)
(br 151
(k2 5 11 0xc1144355416a9e539809e28d11a9d1ec406aa92a0476ba46b9e697)
(br 179
(k2 5 8 0x22e93c5ca5c752d42cf3013a438cff3a5313cadb15)
(br 186
(k2 3 6 0x43d1da5c04ed3c4e9)
(br 193
(k2 5 10 0x4748acf56111f1780a3a4f6a2793b4f111a7f9dae9)
(k2 6 11 0x23b3d2351d3c9d296c04ed3c474870a3ab6a7a4ec04f32511a4051b411b4f2208ed748e9b6901d68e927c541e4e98a9e28e88d0e19e85160ac2793a6039f))))))
(br 82
(br 138
(k2 4 7 0x3bcf2e39ec3c4d13d3689aa127b2309afb)
(br 80
(k2 4 6 0xf51744bc0cf2978b15d90efd)
(k2 6 11 0x1f621dea791ea830bb3d5016a93a8d0cb20e1e7d90991a5c418da4c61e91c0d2f3c8f5968790f2bea0c41cb43ccf52e4047acbc91ba51afd1fa4f4fd28e0274b9c4b4cf3cd2e2c4793be1e28dcf1d)))
(br 126
(br 106
(k2 4 7 0x20288a34a32aab105d46a04878cf7d9e4a1)
(k2 6 10 0xf29733c58bd4749c66b8d73d3a52e91a2a25e22289e48a3a491b3d6719f2f7aa3497b3ce90d2c37a9c2589da929b419e8ba2a91cf43c99f2f4696255))
(br 106
(k2 6 11 0x6d235f65560692c44ed08d7f9f71506d25e8d7da6292c241e4a16065e58a7ab0a72f52228a915819eaef1f6369ce22b3d4bd1a23479878e74094301)
(k2 6 12 0x3a50f4f491c259e9e9d31748d1d619237fa34469d4e12c425e7577a5a1d66240e4a235d21d497a345065e60c24b13a5eaed0f23a51b15))))))
(br 80
(br 122
(k2 6 10 0x19e60a14af354799168d26d1b618c36795ea5109419561d9decd19e52ac419f05468f27690552962bb)
(br 128
(k2 6 9 0x92b0cfd61c5cd529cab1926aabc3586794a8d828f2bb05dc14d54682ecf436c148293460a1d4b151c21b4d5414a59e8713065a294bab5)
(br 113
(k2 6 12 0x12319a64c24b53552d58430cd53267a1933166c544259b190ff43d9a96a368cd54f10bb4197653a95092acb52c4c99ea322d47eac59b05)
(br 125
(k2 5 11 0x70bc50524a24cdb195aaec5d96b150bb82a14cb14afd1fa42b244660a8d16ad5)
(br 119
(k2 5 10 0xfd3b53678a12959fb312167ed847ea1258d5476962659926ac643b582f70e16594e5a9e6cd)
(k2 6 13 0xf14259e929192ed0a416c2494da2c59aaa85dcbe62494859590546bb44d9e2fd20a589051faa53dc76aad86295821db25464ab15ec94c476ac59ad7))))))
(br 116
(br 90
(k2 5 9 0x3b586411a44daec42d14304d2d70c14d8c141976a514a8a9da6ba9ccd)
(k2 6 12 0x2c45d92e478c34192f46d366d176fd29c60a0e0a196c323ca73eccf468a72c48f20cc173a94084d047222902ab39c409e50a58bb44d996cd))
(br 122
(br 96
(k2 5 11 0x12f1ee43a155696a6d2346406d4d9e48f529621968555c14d720a9704dc14cb5293a7b95e83)
(k2 6 12 0x7d91a4b906af2ad054eb2ce141483659de2153623dae6a8659dd9e20cfb57a941253563223305b0a635f09b32e33335895ecd0829627721d364891ebb))
(br 128
(br 90
(br 83
(k2 5 6 0x20bdc331ac46a4a3263a790a5609ae6797435d929d)
(k2 6 15 0x32464cf441174c13dc51b5ca530d3d7188d358e32e8c33acf27ba3c23cc96b8ef4f1e6619c73721e7bcac42daefb19247bbc358829dd3739cf21adae475ee9b))
(k2 6 13 0xcb4eabc32cd54eaacbb073992a76a9ae65a2ac11821748727b157f9e487b0446b9d4e20aa739c2508571a1c82b05366b89d35506136e30f741936d761861936539c664c14f728d1e07751b2d5ea5))
(k2 6 12 0x2d4c91ae76b046a96ae31ae8323ccf2ec8eb056a6a8c34e8b54149d71c6423298a9ce335d6a27ab564bec5891acb))))))))
(br 54
(br 86
(br 101
(br 112
(k2 5 10 0x3fc7fb3487419424d9324b8fe43aac8cae47e9629d22e7a9fe7ea3a18e366b)
(k2 6 12 0x55c54e33ecfb2acfd589061c6a53ed421faab349013d532ff0589e4fd7f9331708558c74589d68e9eacf07dcf62a8c91d809de4058a405fac9))
(br 103
(k2 6 10 0x1072b24ca1bac77256f51eb371d67a9e6a70c180a6c8dba4ab43ae52e20cf21cd0a4e84650ee14556a20d5e50858c5592fb)
(br 85
(k2 6 13 0x70bdd237d9c31d7bb2464d2c5d10164ad47bb5442592790876a9c2b9192719f65ccf40f264c24e17d982b10fb3f592479167b96ad710b424ff71a4a38cb97ea327a9c2cd)
(br 107
(k2 5 7 0x2e52d28438542c518afb30470ad4708c13863a3ae2a24dfac9)
(k2 6 11 0xc518af3304e11c2b513ae71c6d514179a023a98270ae462b253a70a36275ce859e67f8a13a9325cbec39d8a8e8836a96a58843906fb38c52c74cd64852b147ab05e6a7)))))
(br 92
(br 102
(br 80
(k2 5 8 0xfd3f50940bcc40c2c7ab3ce7262b8892b2e82ed1fa6b9de3f5c6b1)
(k2 6 10 0x25daeed8c9ea1dccb4b8ab37a44914d891558de4b9070f39cb886a946823fc915c632b096118875c650f39e228d22a88a323ca62b50a26b32c8f35d564b9ce1aa1d31484bd51a38d6a81))
(br 116
(br 82
(k2 6 12 0x3c48ba36ff78b0c7fa8462c447891b0b1424bac4445fefb2027ea6e495f645deacf1f633cbb4db9c8b9ce859feb5)
(k2 6 11 0xc35ac45151d442496bfc62c05868d47422bf43894240bd445484b051a212a142e824b9ce5abb4216cb3edfa3ab3cb1))
(br 88
(k2 6 16 0x97294f11413c93696c24e12db152134d465aa1c4e314c4d7ebec3edaa7ebbc22d42cb1155d9d4d714a9d1aaed)
(br 151
(br 53
(br 70
(k2 6 14 0x30d434acfb0e3597aa223d50220632114474d8711c865bd4a235c9733d1717a2c62877aa9363163222e7b7d119408d528a22e30391aa22609d42e9ea7e9daa1)
(k2 6 15 0xa10f25db856a082796aa2a7e9ea76a04205428b21cf1125475153d4ea49daa910a29d1e66799697))
(br 60
(k2 6 9 0xe35296aa104d7d9423f9244d1eca7238d52346a9b03f92d865d8472d8a5509dc7093a7a9116a9da4451a386b271)
(br 39
(k2 4 5 0x16a81176a721c9b30dae7194e1c5368d)
(br 46
(k2 6 10 0x1ec25a35865d8b6274f677142a70d415cbb3b8f62852e2353a0a29d3f8c34894c3eca17891940959488a160891988d5274b52362271)
(k2 5 7 0x12c5b29cb52089a2348e3a9029b1eb5914511469027111a97)))))
(br 158
(br 60
(k2 6 10 0x1098bbf47a9a452c44e1404ef315293a47c747a95443c80a854b250927ec5421ea5445152360277ad47a996ed)
(br 53
(k2 6 11 0xc5212c54662280a342858ae14951d01146c54506128e93af511a2344ebce2240542b503946922ed)
(k2 6 12 0x3144056a3f5ce4ba947118b191c4b5238513b8d77e8fd1c5ea8d11a8a96a6914a62b8462a44469eaed)))
(br 165
(br 60
(k2 6 11 0xd526c6aad475a172d256fd35656bb2d6324d93a529fafb0824d8e76a9f63ee33251191d5da52b2c7e9aa5a9da8c9dc405aa769faef)
(k2 6 8 0xa732cd72d5ae5399677156ef0ef969fecb35dda235aa2ecd732d8b190d510420ad632fb0a5929f65a91b46a329b))
(k2 5 8 0x8b93701203431014d9af2522a87bec43e4a8dbd61e98a4e9690f9290f3b9ea3d6474f)))))))
(br 98
(br 83
(br 101
(k2 3 4 0x1018db24e93c4a1)
(br 121
(k2 6 10 0x244468ba1aca22085d5acbc4f11a23622789ce5a8828708f1cd1e529fe5d5091a7888b2348cc6cc1408fb1ec8b0a4e72353b05101263194190550923469cef7)
(k2 6 10 0x24c7b909414d720a937db249b0ff14d4abb232bb46c9326dfe26e0640e624459ae707dcbd76a59ee21d0649848bed36d5)))
(br 93
(k2 6 10 0xe11fe97a445292f5097438cf5175b4d6738cc536035911a9793c8089a3d51e4791c7713536325963d4e271a1c32d36508811ce93a851b7d8f13b8cb478ff32dc7050a526dce6196ae9)
(br 87
(br 80
(k2 6 11 0xe68d9cefb30c26d02f3119206363ee037d1e665dbc799966195c42df67a87384a2b5308326de626e164058665bfc455e6919097fa32e3)
(br 56
(k2 5 11 0x61c45c67fab28d11ad5384469ea811aa9110695b9c48b24b5)
(br 65
(k2 6 13 0x82a95c6399c2809a4d51d4b52029d3048c82260892464ba134d609e2ea346a81049092408bc531e6e3469826a8ea61)
(k2 6 10 0x2b8d66aa449d04ebed96414650135b24404e7408eeb51aa409ce9b00ea959639d3632c9b9b9de8d))))
(br 97
(k2 6 12 0x2347149482b8c82a7482a8498c0471a02811750b418d7268a620cee3de02404cd958f5658a1244cd479053c4911228f205d2092d73a4419fcf733536a5)
(k2 5 7 0xe13bbcc6b5aa4a80a6c46b2c719c452ad487335e664996830ff04f70ad5ae3599aa1)))))
(br 80
(br 90
(k2 6 13 0x1367dc944d3bd4abb1f6f3176ed0a3c65f6809e6e10cd7fa9c6bb0441936af20a415d226e4a9391b2370b6b896c04f12a855389c2c30e1294837da4e66986cf)
(br 102
(br 100
(k2 3 5 0x42d033f4e33bcaf)
(br 88
(k2 5 9 0x3bd36d7134ab8590282a062adfa7fb2c6b9dea70f742632416468b8cb859dee3)
(k2 6 12 0xcb0cb718e39baac9bba424dc674a0cf51167190d253a4cf1ac7fbd50620cd726c9a3cdde1ff2304d408928330c82b8c38e164365abca7)))
(br 82
(br 130
(k2 6 12 0x136cf12726df6538eebb0a674d85fe408ffa793647b2c7f9175da767995ee30a75d9c267bd4588ff60b5c405f6c92122b3016b89b7a99611a46d37593f5d24f446ba49b3dcfd136f5a0992c3)
(k2 6 10 0x61adb2f2bcb6cde5e1e582f552c9ec94618f2fd0fd4dd86455ce929177a982e918667bdc1faff42d966488e2699eb1))
(br 70
(k2 6 11 0x1925d9873d5547faeccbc0901245870528274aaa30ccb82e54579016192260db426d9661d642be0b0919674bb42ee7e678bb8294ef5)
(k2 6 9 0xaf65c9461b5d191eef53a4778ef8c959749eabb0c3768c31c2bb828bb7a8ed415820e248bb4d753a141facb1ccbb4299eb1)))))
(br 56
(br 101
(k2 5 12 0x1e517b3a02af4c41560b19304ed214a732446aecb1)
(br 83
(k2 5 10 0x1aa7a9da558f23b50ac123446b2474ac41cc2ab05d6156411dd0e4c4d54d8c9405aeb5)
(k2 6 8 0x13cc93048f055a34856087ab55769b2c45d8c326cbb7188730c60a6dae30cf764986154e182b5c9b418c3105d2b5)))
(br 116
(br 38
(k2 4 9 0xc3659a50647a94a7214912644294eb1)
(k2 6 12 0xc126ca733430460b9d4e6599e136cb2d58626d5e294cf2d5624119e0927f34a945ab04616189bb054e4095e1aa0c20a60a94cd1da5291130cf2b5182912097629))
(k2 6 12 0x816494a4d30441883528d648986559ea419ea8352a32af2acbb2c49acb020e0aa560922668ab1c6559de61ad4f52ec9a8f034c04b520299156cd244b14649a9b06aa0a528f2c1335eaa7)))))))
(br 14
(br 96
(br 116
(br 98
(k2 2 2 0x5da950b)
(br 142
(k2 4 7 0x8d56c2d1aed3dc8511aa54042e556f5)
(k2 6 11 0x105253abb4a5214b5115469051054a7a875284ea5cc25052d450905db5f073d7c26ebf03559d685ab43d59e1ea56a848d2d5da7f95c1dc712851a7a8775295aaf)))
(br 122
(br 80
(k2 5 10 0x7bab24ca5a754f44f4ab053542eb14aea94425daad)
(k2 6 10 0xcb2e50f0c6711368523e1e3a9e5e68196230e3a7987a7a7bcdc658f32d0f30525a4264629cc52960a276327ba0c3595a10a3cab51e29c42a3cad6589d29c8f2b4f741858ab48f4d972ab))
(br 128
(k2 6 10 0xd59ea842760a714b4bb3cd8a6b8e265a34414c54e9041eeff629ab1d07729ad4eeaca1c794686aa1c5d9e87939e3a3153ab91e63cc1a5ff4b3c8795288d5650e156f37b8ab1e592ad)
(br 119
(k2 5 9 0x21e98bb54264a33094b440d09438ed978a1a5eed8596315070aae124ec94628bb11)
(k2 6 9 0x2adda7fb2c65cac23ae762942a71d67112565ae43ddc28aa848ca0c8aa5c8cad5e63dc8d8290575882ad64ad7)))))
(br 103
(br 116
(k2 6 11 0x589fa48a149914e4799650a94509968d07752abc5299676aec47b348e91a8aa027d9fa7a88d66ae45c956429466695ead)
(br 122
(k2 6 10 0x3ed5a919d6b125626d564794ac356ab255a7a828389e4ad3c5620e2ab61b2c41509464f119aa158a9c4054226aed2329df6239f697234f19788d3eeb23ed1e50e7a1753d2c542585095459ab9)
(br 128
(k2 6 8 0x32ca5354b50a15aa9c1e63a20cfb5a9fa25e5d4f5aab90d54388d2ea1d723587dae4ab3c8b57b946ad)
(k2 6 10 0x20a42636ed235253c45cbf44e8b5294d5509360e15a9c54e1115acb5152c2fd5c8b93f64a1fe36919313864b091fb0b1ab190e2b516158843d648398c555afb))))
(br 82
(br 80
(br 46
(k2 6 12 0x3ec66c2cef314e330ce6418ee2ecce3159a053189cc39924671dd5e20ac342a34808ef7aa2a7505da14ee418eafd1ae5d94e6595e7a99a91)
(br 58
(k2 4 10 0xf762a2aad2d4b92ec7ab0c7a8f56d1fb4d)
(br 51
(k2 5 9 0x457e8f24919a5115491214209224d2b429853414a22282994425808811a90a2149a8d)
(k2 6 13 0x1051363795a3bce9669023fa14409dc399ea1be0278906550de570de298b6350923d0e48142bf40e665b34aa334b62c55a790aa3ca446184914c6197685378ee1767728877354ae8d))))
(br 86
(k2 6 10 0x10f1e5fecb1fe85bece735509429c2808824c5013cb240f682c50a23cae42e4a23c9ce629d41a479216028d)
(br 92
(br 70
(k2 5 11 0x631dc1a58a772e9372f1013c65e390a24f0a2e9111438c374924186e93b94e790f281)
(k2 6 12 0x57418bacb479063c8aaf10f34103520cd2228ba510ba2d0a24d079659ae62a748e93a751d23ca82810794ea3ab5))
(br 98
(k2 6 11 0x3dc61ba51a29d3a66a04489d45d32423c80c158679c060a5d111b0b34a3419ce15ea34159211a5d5d9362ec19cee3fa344716c2ea0c7bb254e69)
(k2 6 12 0x20cb130c5d9ea4051a6491cfb65832e02776b8811eec3334b5325062ed4e30d1e4d0d47384d4799a414b123c9711efb29d9618673c74cd2d536e9)))))
(br 75
(br 86
(k2 6 13 0x23a851aee3215ae749decd1ae7599b151d4f51156bad4af0e246ae41f6b9388c2d50732bcc26bb1410a874bc79648717699a38572cb)
(br 80
(k2 6 13 0x10b6ba027a85d628b571b0c5a9eed53243ab2c2bcc5264bacd1da1dab5314ba708c36aae461a1438d9ab1)
(k2 6 12 0xb52049941b0c8328e0220dde2d483268af35b1461bd42446293a774055e41b2c2bcee6599a6bba44e84eaad96710a33a58a768e93885d1c4916a8a366851a04715a8cb4e85a98a5d1c29d0d506b9)))
(br 117
(br 26
(k2 6 12 0xf566ac456abd013a4712acd5196c31193d53a2e9aa20d5a274916688323d1a334a74dae4354ba3a90abb10a3c9da6a99a4e91ac9)
(br 40
(k2 6 10 0x649c438a34d53a4f5334cb2d6028c9ae4559a749ea6aab44f56a6a96250d9a38596335ae3fdd2b9)
(br 12
(k2 6 9 0x6a986714047a8e258b2c46dea9b0bb5aba432562308c9808c95a8e26aab451bbd1e9788f988ed6b85d7d89d1d4ad26d62235d2b9)
(br 33
(k2 6 11 0xb513a26d6a265ea5391e14eab749343c88f209d2b10d621479648e3479d26b9aa10a611e56aad1ea8f2d466b5ce9408cd589aa2c55a0f28f2c4554e82389a749e51ab9)
(k2 6 9 0x1eacb1365ac05464d9ae38ae43b936e90d2e92ecf2398ee38a9c5a8bb539ac20af5589195a89fa4ea33ccc35c8ab414b174a3c2c5aa55b24b935ebe4c8d78e871578aab2596ad)))))
(br 40
(br 145
(br 98
(k2 6 12 0x5c94ebb1097da0c1a592e31e2cb42c84c150f4551942682d89222a28338d422aa9fa0c53aeee2988832ede2f31e2e7)
(k2 6 11 0xa17fbd596ad14258abcb5414509eaf30a15aaec74b9c5794e5696ad5050b35e63a5191e6f54694e41b35313eca36a8cd35491275620e9abaad27859ceb915ac9))
(br 98
(k2 5 9 0xbcc1602738ba464af2e6ea7486b28d3d6aa3423622235aa508b52e9d24d106ad)
(k2 6 12 0x185172d5464e90b546c14fd0d42363274b345ce74324a3989aa46501659015a879669d2ad1fe8d5c99258922508aa2ea0a7e880a34cd174b1245ab3d)))
(br 80
(k2 6 11 0x1e28c9fae32b5374c45a90a56873668c2d708ca34817990578b141e4b96695a3356a2c5761030b3858aef0ba4285d8291a2b4f30120a469ce0c33a903612c5dae9)
(k2 6 12 0xc90d640abd1a5197622c8153881648a72050ac508d269e462a021e592ad08565ac43c83a502ed3a94e1855a26c8f1d51a3348d1e506b9))))))))
(br 64
(br 98
(br 102
(k2 4 6 0x24a71ad4cb929ae779057aabce912b8a9eab9)
(br 78
(k2 5 9 0x41bcd26f54186b659c632ceeaf30c1cca245996a71064656ac120a5390ea5)
(br 70
(k2 6 9 0x137015d438e2a609ee6b1f671a327a84f73c145d8a12ee0aff528f761992330c34762a4b9ee608c13d60a5d106619727398239d4ee9)
(k2 6 13 0x14e30d6a851d41a87e388a524877068c32d2455e1d31d284a55d8833254e1421ae5e74cb496a5d724d14225e435a84296b4d2e4f63c51d919822d4b94b9aa3a5ce5d))))
(br 92
(br 70
(br 116
(k2 4 7 0x45d9efd3b422b3412c543ca9422ddac1)
(br 46
(k2 5 8 0x513cd011ea50b3c67de467b3426a334b19ef53b4b525cc19799b6d)
(k2 6 11 0x770144d0d63504381a6c45c513c86b12835608ce7909b755b4f57989b1dc6b1367aa2ca1678202251e5aa5145c672f07a9f66b9793c142d57a822bcb0a3d6dacd)))
(br 102
(k2 6 10 0x3f8a17aa160ef254dcf523847779749b0f7256b8ee7a8f54d8cf478eb658a1779547a841ba64675a2a75)
(k2 6 12 0x474a224b694b5fa3f5425a82d3ca9475174232eb518c17499e2865e5abb51d23d191acfb2e9421de7d934ed05d97ab2f5968791c4edae8f5a68a140561135557e96ad5)))
(br 80
(br 82
(k2 6 11 0x7b9d5d246b0c2b8e961b346199acf29c1e3257491abb19a619764d0ef66a9a5dac4809767acb4b5)
(k2 6 12 0x2c475214b50d5334f532e465a944429aa468d419ac9429763356a6a9ecaf85ba58680992589f65d96a539190eb0565b3c186d776a0a1d435748ed414e926882a360315))
(br 56
(k2 6 14 0xc10c1928c18cad5ae20a9c305ae7714ee311a9b12553bec6a9325a93b0116a27eb592a024693260a3c29d82f5058bd50a14661bd4c12c53a41602cb1fa7690546932e9)
(br 140
(k2 4 9 0x85354c320acb7a986649aa4d30476ba4b5)
(br 116
(k2 6 12 0x4d3f5862699e41bf49b13596a6a949914ac1182ed186106c130ca726c6a8d0ea6599e4109b5595ecd)
(k2 6 13 0x6595e55a0ac93543b9865da941ae4126d9a2c2b1162a520d2e3c91e298d641904a709aab13b01658529349d61982f5)))))))
(br 34
(br 80
(br 70
(k2 6 11 0x62a2a4557241576ff22aab1573d1564d3162a78972431ce0a2c539c358a89c0aab97a8491460a568f566b3c2e5016286a55855ba5da56b043d45d19cee3f8c23799aa5)
(br 86
(k2 5 9 0x33c67658ab678ee8510a970d50feab678873fd2e7112e4c974679d43d5dac1)
(br 102
(k2 6 10 0x16a7b3a47b8aa647ab3c464f29709a510f29122a84a94295961ed566184d4156a2c5ea85067a65ea1e62a5290a1e64a55)
(br 118
(k2 6 13 0x1e4ab3064a49632748c32edea33d1b9e8c17f9e28509115cff429723c9345d9fe5a8cf32cc12ed5635de23a48710ecb10e9b20d72750ef11d1942856389743bd192e90ad5)
(br 30
(k2 4 8 0x295826197642bd5152d44c8eac5)
(k2 6 12 0x42a9407996bd5016a8a58a852a1499a6855829740e396a2f01268ba6b9f73d4b4e98a85d38d2d8286197296936ba406aab50be894b5574e2488b53aa9ac50b53d9aa4294a2d))))))
(br 86
(br 96
(k2 5 8 0x1e65a91a64b5c21d1a35992cb0e2ab10a7396a8087164a9d0a469563b5d258842aacd26494a9b)
(br 103
(k2 6 11 0x465eb4310e1aa7126446cbcd67bc042d4b9809ea2accb4acb9b4901648b98ccc42c59755162e910e5c89e871c33d0b580977064be56325ee1568521c73274975889d16285539d2fb)
(br 82
(k2 5 8 0xd251334cb21596848aab1174405926298430a34b9)
(br 75
(k2 6 9 0x71ac4ef314712bc85b5d5662a024251d71b24212c53893ad50d73891ab906b3253a5c9563853176a56cb)
(k2 5 9 0xe91fef51d33926258c947fc65511ea5c8ed3ed96cb384fb4646bbb4ef4059211671325aaeb)))))
(br 92
(br 70
(br 102
(k2 4 5 0xe93b9d2144a69131511)
(br 60
(k2 5 7 0x1711459efd0c1aa89ab52aaa51d2ed1517eab2f5)
(br 46
(k2 5 9 0x12e1185e7319c6f20c9e9243a4e26290e771826b)
(br 39
(k2 5 6 0x1fa8a96ae9071748c58cdd4455d3593accf388522c2cf268ab3d)
(br 158
(k2 6 11 0x1cc671354335c4b8c4253893a6b0ff1aca2331d61ad2e390a21455e5aba4679d291039944831ddd2491fe55)
(br 165
(k2 4 5 0xfb388a2e93a9d5d237c0438a026b0d719)
(k2 6 8 0xed33cc138ba4ff2947eb9dd251031389ac7498a19c8738cbce9b0dd4979d22eb2f3a4cf388a53fca23304d20226bf5d23a58a3a41c5fb552ab613165e25)))))))
(br 72
(k2 5 10 0x518f27484d66866b9cee335ea753f41e4ee9d354c5)
(k2 6 12 0x871063c83ca0c972e8c23a45a26a94710e909b013ec8e9da833c92eb523276a0ce3134f225c79104834387911c7b1bcb520cee2a80d463419e46b2e8870d5253a8f11bd169d)))
(br 98
(br 82
(k2 5 8 0xa5061e88b268774e9a439dd2513b9ea20a44335226109a9b)
(br 72
(k2 4 7 0x144439c51a4eabc38b0448d1aa711a3d9829b)
(k2 6 12 0x269843cd825130cc925c07b64a9cb514ec11dcd29d1d41752e3494e26c8329d1530853984a2136b56084d26ce95d8831dd3110546992464bc251d3d4bb28d1a538f623a974547b5a884bcd8271)))
(br 56
(k2 6 15 0x8287976b04512ed4e619ae64a14991d45594e8d20c268e33ed4e30460a9c83779016b8c174ad419efd3b5624c876a15823051acb)
(br 116
(k2 6 14 0x82c133cbb2148d55855ad4820c355c2c763d68a248417fa6c4db8c4d986d71da469224c9623ed4acb19a469326b1865aa0c6694a659624d)
(k2 6 11 0x1bd62609dc6b15661976e335e02405f64c5de1dc3eceeb114b0116252c94809ad963345aa6e3216ad730ca509d65abcf54193407919e85355624694a4d305eaa7)))))))
(br 56
(br 96
(k2 6 10 0x212c523ab53dc569d4929ea74bb4234d67bb54a7829422855a3bd1a23b015a9013d5ab5920a768d7314ef4696a6922a8e9da5087a2d51a6ab240f4393242d23675568f74ea0ae1)
(br 103
(k2 6 13 0x7dab450b0ca70f31d3d55a769221d5423d4ad46992234f561b2c23542bb0f52e87ebd519468aca345d155961753ab9202569722b64a30cb950ad4e9)
(br 75
(k2 6 14 0x234b5619f63a9ae38d3221d4648b142bd6aa11c238d926a96a51ab45793acb15a619aa6baac5095a4e98a2756a1aba13b5592693d1f6779c6569ea8704d6a9e41a98a359751ab9)
(k2 6 10 0x79274cb13a7689d5a8327a9ac7946ae47aa642691ac91aa7d96a6b83265ab42d5422449d1aa4ead44e95572649ec32cc34e8274f29ebad236a8eb3a8b98a98a35))))
(br 80
(br 58
(k2 6 12 0x4b4fd61a5a588fd5d982175056292d3149aa50bb8a99e60a342e8ef3144d3a69a1ead42b9de30441465563056a32dae7a89b5dbb4629c6558ff385965a88f2ad9e74962ad)
(br 60
(k2 6 7 0x32c5d1aa66b3c6a9ed9e3da022e95ab519a6aa5c1695a0c29b1e9060e4ba3f472859743bd9a672b4eea5)
(br 38
(br 61
(k2 1 0 0x5d)
(br 70
(k2 6 12 0xbb2bd4a6f1442955e8317662a1225f7930d1657d644158a2fb0152d044390182e8452d862a7315e5d906288ce43cfc35b3c314a22a9fc4254a7e8fb584c58a9418c99f23)
(k2 4 7 0x1fd8a2e95a871bc5524473)))
(br 46
(k2 6 14 0xef1054558a9901c94c6b48bf47a96a5694a6a954628e6af2ec14ce68b21c61528ce478b93599e20a57a9457b3ccd3b86b18a529cc5794a6f8a8d74accb3bc629ad828d)
(br 82
(k2 5 9 0x1dcd719ca6308ee19c731850e4149e0d480954617b8af3159a8d)
(br 30
(k2 5 8 0x7a94559304aa8d2641cd1a48b34848c2c511eb5)
(br 76
(k2 4 7 0x8b2bcc5288aa6099e8d067954c216ab4b5)
(k2 6 14 0x535ea669aa56905aaa13510ab410772988e2d20a6ab3ca233c28b346a0d62d33c86354c20a282b14ad354553b58220c828a2530c22ab342e4bb2a8628ab01608c21542a6b0a2358aa34b5))))))))
(br 86
(br 60
(br 88
(k2 5 8 0x5d0d6a23a87752875b8de466d047a8447ed841357221d963d59e1ad2f19)
(k2 6 11 0x32497294d5144cb325f66799a5a9d2145ea5c8b930cc4289d35105ca959e1f671a95923a82d134cf2e56a1f68aae4a533cb527a67a3dab01))
(br 70
(k2 6 11 0x4041550e404d6c1465014f4f7304c2c92e4991de4f4878089e3083254b0151aea6905a9ac6918439eb2c128e022033d8c9446b9de33c51b14cb06b4b96ab9808c5404cba0825d725ac06a25d)
(br 58
(k2 6 11 0xe938cef35cfb20270962cb07733d624ca5c66abc669847799e74a026bad448ca22652e73b1427487418976b8eb35d1ec1)
(k2 6 11 0x512d4b12ac609dcb5498a54b87f4d93214a3bb251e28982550a69749515314b5439a426ecf3f92e3247326497348c9459843098a202a51ab14cb324c134819301529a4c1184aa2d49a4c53a83))))
(br 92
(br 48
(k2 3 5 0x5a94a5d0b47093455)
(br 60
(br 106
(k2 4 9 0xe1146223b89a406a248a3446b3446a945d)
(k2 6 15 0x5d5a99b113b44b4a24eb841accd1aac4246fd25e35175ea12a2209b113ad6a8d07f20dd2293ec618d4318ecba1dc4a239361dd1a1689d208cf3f54ea5))
(br 70
(br 52
(k2 5 10 0x10114e023592f2f202511fa4ba2a8722a5290f1110e4067ac100a4f1d6cd)
(br 36
(k2 4 8 0x35452873145513ccd0d443a224d)
(br 67
(k2 5 7 0x2d8e61cd063f853338d502bcd8b871aa291e69d20cd651)
(k2 6 12 0x314ee314916694467d54f36ba3280cf4174534b1fa2ebd46a8d4a20f528cbeb22a21ce2241945611559a02511e552890605174721d6444cf97ab2a593d489449a6b))))
(k2 5 9 0x46447974de4b8831f974f32e93aa3528e12d4a52a89d589a44d106488489545d23c834e89a51))))
(br 98
(br 40
(k2 6 10 0x7499a14a944d8a8528c91b608832eca77394a35184538a414b05fe202616aa34b5025348ba9d1317999299)
(br 82
(k2 6 14 0xc33a85da9ca64d8ee612741a8c3398ea748a4f119a74abd31404c14185d23c535388d4d81ea0c8d3b88d08b2bd065391e5d11acd088499dc7f209a41e88d3346a334ea91)
(k2 5 10 0x24421c54c1132609d49b34869538af2699224932106af39d821ad2e8d1829d)))
(br 116
(k2 6 11 0x348921831d3a85a186837e8832e9a4911a87e906cb29cf2a50eaed15616a57a64a520922cd075455054c9fa7a9da5287548898ad4f24d)
(k2 6 10 0x35411a9b5a8834e9e44d9d447a94910659d51e4e84792ecb528b14e96252b2cc319a6199e8f14abb268a50c352956cb33452b0506f509d3344d2edeaa7)))))))))))))
(br 119
(br 121
(br 93
(br 82
(k2 6 12 0x4bd277d96a5d29f0f0a789d9c29cb92e8ef4b0fb4b4bb5914e97cf43ee5e3d92fc491785894d3e963ee7a29f318e9e47da8c18d011fa34c97da5a18e1e236fb498c93d90f3ecf238d421cd5695)
(br 100
(k2 3 6 0xa72bced534c12d4fd)
(k2 6 10 0x234de0dee15a91b87a4cfb9ea1e3ed5a4a54246cc19690fb7ac246d6a43cf5555c69924e282b9264c10b98aab67a2b45f3b4ae34a163da56b2183274fc93c6d0b45e9645d46ab)))
(br 87
(br 102
(k2 5 9 0x10b91a17413eca0bf485ca4a0c2533177e8998a992528a0bd5da32612a11ea32612711f6e1)
(br 100
(k2 6 9 0x27b11354a149456bb45095afd247192823894b809093858a790ad4688d508ad348ed284f6294594f711297016283da3c9748cad306823f5aa87)
(br 96
(k2 5 10 0x8780d2d592033d12a5d3d449c9596a330925a8ca2a792825649596a323cc2c465aa9196b13)
(k2 6 13 0x3ec23a9c8d49df607b43bed06a53542362ab92168aa5c80aac7d811593aae02d55cad3411139398a7dc8c27e2ae2b015c9f688ad4a08b93ed46256ceac8b928d6aa5a26d7))))
(br 85
(br 96
(k2 6 8 0x172af906592b47a9b5015c90976879285ea21d0621cd553d2c98bd697012b50e21d421b67a40d6429e963546d38e7a4f49e21d026b)
(br 106
(k2 6 11 0x13106d8d94610d2a28c6d27e95188a32a887cf42cd2ca325c70a54f216cdaa3ace870ae792633d57d1d28d16b9)
(k2 6 10 0x4249e86d4ac54a326efd4743486da0d067a57438ad3c8769b4971a52a3b53d3f5652284267aed59ca53d96785b247e9251411436584a06ed1aefd6491a326174b)))
(br 83
(br 96
(k2 5 8 0x202d522aa510e4a9ec876a8a53cc3c6aad4285da4ba643b53ac9)
(br 98
(k2 6 10 0x2468d2468706abed0e7b1aa7da4c3da640f7114066291b249d195f6239159188d5091528484b2464a468d4588da2d2610e91a2e1e1175f21d06a5)
(k2 5 9 0x8b7ebec52ab464ad49326448cfb7da862a3ee328b2d47dc6c2ec3c45a5d72d5)))
(k2 6 11 0x3244a982b528445582a516acd04266efb528cd4c85ac9d176a94aaa942a0a5a91b150e4b8c56b82d5aea5086a10877da6e918b58c87b0f287508c545b540c479475aa66a5d72a3)))))
(br 100
(br 85
(br 86
(k2 5 8 0x20691bf47ebed0b0b18e887609fa708a53064b094aa1696a2e368a56a8c63de3b01)
(br 74
(k2 6 15 0xd52de929aa1e9ec9ebac465da9ea5c9ec9e628b93d8ca170943d03769e257622809b476824bad3a4b8dab51ab2d25aa5)
(br 80
(k2 5 10 0x48c98c257e2fceab3ab22631948dee4c562ed294d5)
(br 44
(k2 5 8 0x9e9aa7ba5a1e4f73563a3057f01212ed1ee6a9da9296271)
(br 38
(k2 5 9 0x3b447c754a7e89b6ac047693c42dda6a9c4808e32524a81)
(k2 6 12 0x1fa7ba94798e8d6a589d5fc0427efd1317bc74bf809b43693c7bbb44054e4397e8b16a80a04428ed5aa5a42cb51ef014b4da23b016a842bb64a405fa71))))))
(br 73
(br 133
(k2 6 15 0x5daee98a951d44c9156cbf0dacd1ee5dcfc62bac3ba6c6595ad70a12457e971ae3157e56aaa92a02af)
(br 139
(k2 5 8 0x99a945ac755afd4dc8352b2c21cbf2d59657a5d13056b1612eb)
(br 151
(k2 6 11 0x1113f51b202888a5438ea4b9d612ebf6ae0c4cbb626bf8e9096592e758a74d9ae5d852a9c9726daa25ddb5f2374d)
(k2 6 11 0x424f70b12edd6a9931a1c3c8ca1f3314f034b52584a3244d0376b122623dbb6524fd1a2fdaa294bb2bcb118ab53f622109c0ab484c6475b14a51d70121e80cc63b3b))))
(br 133
(k2 6 10 0xc1849ae5797ecb1f68b0af8b94a5aaaebb0f75f9625a8972d4b123c47a94bf658b144d766f19a768c5529364e9294642ba94a13a87e28b143dc7ea3cec995788c92a508df3b4a5627b)
(br 139
(k2 6 11 0x1092d506af3f54a495825f92791871c250147421d5afd4bb2d13202405094754a609fabb071b161289a22eb)
(br 145
(k2 5 8 0xc53b4f1142fd1f6818a77da5e89c6525709e287)
(k2 6 12 0x12ab53f54e4798a4b97f112bced20284a36cb19a384bb2fd8a29dda60881d356223689afc8ca5c3f57f11136d71363da3640df63ece671a9d0f2f))))))
(br 106
(br 95
(br 85
(br 54
(k2 6 9 0x173155553f232c1127aa9eb231727a9c343053cb2b921caf71d9c93a76465c280bec4aa327a8915c8c0a450f2c49638d0b808713050731)
(br 44
(k2 6 13 0x2742ea44955c9ea8c9c3230f59189c8b9172f94e7b8d442cbf7709d98d342f9e35b0872fcfc2e891ae51a284be11ab9489624755b150a1438ae2e54e58a467b9ec809ea969dac1)
(k2 6 11 0x1acaaa872345443e47313ed0eafa46244a760a6e8b9ee12280a625694480b048e8b22e4589e4397c22e02489ec4c506214f68795a48d0b1ed2295)))
(br 73
(k2 6 12 0x44d139dc7497c6c89d4e7ea69b43ecdb47206431479f9ec476069728f1510e15e87143b8a523110f4f15e43ad6ee15ccda3856b3436a1ece334ee3c5ef0b)
(k2 6 11 0x10338c9b97a8e870f5256fd7187b7d8f781c8c09caf4b8ce202e320c9b43ace9fa1d2361c6737871a1e8e3c5ee20c6b2bc2c216b93d47aa1dc717)))
(br 85
(br 88
(k2 6 12 0x2448ea5d3746487818568db038a88c916ad445f63ad237a879475fab908b1fae31c74310e4bc0d1b5c92631c3cb5)
(br 92
(br 74
(k2 5 6 0xc2ad43cf25686d458e340c5f012028887235a4425e02af)
(k2 6 11 0x9111148cf4818f251c04404fb3cab44f51e575d4f238c81d2d0e42d5e2b5462033d8e9642b52e9ba2e40ca595caf38d0e2bd460f227cf63a8b15a1ea592b46b20701a5835d2d2252ece6d))
(k2 5 6 0x2ba06a143d2dea809c650bdc7ba9c4d89b8091f3d)))
(br 96
(k2 4 5 0x3d64642d5ee311957a6d03)
(br 87
(k2 5 10 0x38c336321ed9b19509e21d6f162c2c75a17230c575c5c316769308785a02b5)
(br 77
(k2 4 6 0xfb2694f015ccbc21c775cc2c93)
(br 90
(k2 3 5 0x2e63a56a8c53a0c93)
(br 92
(k2 6 11 0x97234f6e3246fb2b5013c85d474ad8c90b218aa25e5a24542a3117285467da3c2965ea77da16918de4ac915091e8792e8b)
(k2 5 8 0x8587ab16464550b385197dab462bf4a33ee46a38c5978c5568eb222fb1f7532b48dcbd26a7))))))))
(br 112
(br 85
(br 95
(k2 5 9 0x10f48cb184a1e96a3a80ab424719404da2f8f6953b515)
(k2 6 10 0x819193dd1f7a8b575b04fb405ea769622c56a4255a2d4d63ed46bb1ee539728ac8c0da975691b2b5ea10f7aa1582304ad4e9253b52a095a0a02f552881a55012162acb))
(br 73
(k2 6 10 0x315434cc43ece4ceea4659afb4f4f719a7dc0c44d7628741658bb2fe3643dd7170fb538b52bd9a6b8368f6fb46d7e25d53294a16593f3ae3a2fd7698c3c87c9d173dceb44d033ed633b)
(br 67
(k2 6 11 0x5195ec529df66b8a35c9825fc8c9b0cd7da068aa1280b2c53beca3b0936172fb6b8b0a5d2318afb658fb5f8659f7012fd39a2911788bf8dcbc0c575996a32fd3397a0747)
(br 61
(k2 5 9 0xc553c0c65bd4a344cf7232fb28cd75c9626085ca5d965d8f54057f2f24f3b)
(k2 6 10 0xa532c9946ca344c87bacb12ed133ae2e17d153ac97518eba38a32ecb54088322c8ac8c8f26c919e2a35291348e766f)))))
(br 118
(br 85
(br 96
(k2 5 10 0x1ea6d2449998c0c4e5eb0f1eb2d1ea85bdc4ed73290cb9da16506364551b8190f3a6a709)
(br 93
(k2 5 7 0x2169890b8ca1e7ec5485cfc959ea7ea16519067b)
(br 101
(k2 6 11 0x1037a92a2fd421d4be1b5724b96b311093de627ed6c4190b39a067b2164ddea8c9fa8b95e6bc8c2e485b5ec2b695a849419892351e3315)
(k2 6 10 0x24640e3a579237aa12bf46c755f9b46ba542051b1d5c86bae55e4c843afd620916bae55b0b11eb5))))
(br 73
(k2 6 11 0xcd5fa846597e9b17ea329c46596ad46c33616af19a8ea1eb521e5555aa0a6e5ac0c4ee4e4fd316b90b8aa2ebb)
(k2 6 11 0x94a8502bf17e91b2d3129c9d17e50ab44b50b50a1ebb1d2b509b216bb50996c105fb2e2e2ee662ee2617f1332c8b0f6bb85a4617f231eccb1970b818276df192ec50ae546b1)))
(br 102
(k2 4 6 0x35e1e9b464970b98aabc40a12a3)
(k2 6 13 0x23a5fa22e90ad8ec644663b0914af115a95a09f6aea9a74a1eb689188d50597611736d52836e751d5b70a1768f2526d0dab98c82569b192356a476631524a8c9e29d)))))))
(br 129
(br 54
(br 85
(br 125
(br 100
(k2 4 7 0x20b05848a79d8ad708bf75c643362270cc501)
(br 95
(k2 4 8 0xb2a1315af9d6a7b9d0520af720b23)
(br 92
(k2 5 8 0xcf3562a849fa9729c7aa2a7ed64baab2565c273a1c84873b3c4ad19a3b5622ac8a0b5646cd)
(k2 6 12 0x115539c5253f4cb233235696acd4444a99a7b853bac56b34a1254cb58b3c5ac14232cd4255a4a9ead5))))
(br 113
(k2 6 16 0x5d6829fa12cd21c95354f71fab11631127e6aad4465417b962c10cd4385cac682aa8cd8c92ac1c2c5c9ea8e9d6bf22a8ca02c91965f99305)
(br 122
(br 95
(k2 5 11 0x55d37aaaf250c8c47b047bc74305ab1730d3108fe06824c6aa94a12ed)
(br 96
(k2 6 12 0x4d94f4353d3d4394bc19e421e9670a3c3894a5d27a6314e6b12bb4a82508e18cbdc288a53c91da09435910f4d89b19441529da508ea538cb29d3b05)
(br 123
(k2 2 2 0xa132ccf)
(br 86
(k2 3 3 0x52a46b91aacf)
(k2 6 12 0x1ac9b23e47cad4f12a3599b3709d9ea964a99acb11e5391dc3d2c953c848e528cd8c67668a0c3c658ed6699e792c6559e8679db4b355254f6121d68f4ac67a9d16197238dae49b99705)))))
(br 128
(k2 6 12 0x73a6d2b29c9ba6dab4321c835c9375385391ee7a793795d2c738c1182ada193661a569bcf4568ad929aaf708f5553f47daaa6a624c5fa8a91575afc4c5fa8e99e708e1b0aa6cb)
(br 92
(k2 5 9 0x11d47d154c430ced98bf48fb3cacb847ecacff0e75f99b19)
(br 143
(k2 5 9 0x50531475057695598a54654e498ac2a17e8e156a32cb)
(k2 6 12 0x11ea7bdc7ba852526efd5548c95b432327fcf49cbb47e882d0c50dd69f94f8ab9c66bde32bf26e29eed464fd5fd964668632d4f311193dd9632d4f2b)))))))
(br 83
(br 103
(k2 6 9 0x2c56250b34b18c92afb109659faad1da8cb04142c14e9fe94bd50111f43e26459228f41a34a51d7112c5f63ece7809014ad1947de6b9)
(br 115
(br 100
(k2 4 6 0x7366bed315fa331331443c04f3)
(k2 6 13 0x1f9552b52626cc682afd9a48c44ff49a7626c938989b40a6224d05405d6234cd3db142027b20d1a79ae42b5625a972871053a44ec05716290e7995a5aa946295a5c856a1d7e4454a29602c1))
(br 121
(k2 5 10 0x324648c93d8aec68fc5724d1a97b1464ad4528a58292680a3ac13b464a0299)
(br 100
(k2 5 10 0x415474bccd7d9ee7ea4c82a0287052c05271d196ed08ca62a7a2d0e6b90723)
(k2 6 10 0x276bf22287b152321ec1098c3cf2ad10574ad54aff1da9912f82876c3c91b5cad4450e142cd2fd26284cb19ad74c4c12b46bba46bae5feb1)))))
(br 95
(br 88
(br 73
(k2 5 6 0x2b4e33ec8a8d782c64739db3d1aee91224255a415af25)
(k2 6 11 0x1c6648ad758ad48a1e38dae870c935d0e2e61e50b0e4a56bed058c9422b5d23f4ed988e738c9189a3a21d0b3b57226313256e961a2c7b867474ed32c996190b43a764adce9b))
(br 86
(k2 6 11 0x39e37016aaa694a76274d573a1d1d0e71cd921f6870fdaa3553239e529309338d9222d323550e24dce65c5c43893649330b10164a3a75)
(br 80
(br 97
(k2 6 11 0x1ee8b12d4d1ac731322268b828eb1509945cc4459dc4551a23c9d214ea409329b2364d91e4c8764a7464dcd69310b3a9264c98a97)
(k2 5 7 0x469c4cd4992ec94599a8d84a4ce65c91e454934c536e7049b359299))
(k2 6 8 0x21c85b0d1d2744d9aa61b9c4693a6abb4769268b84dc051d73a0a749c4610c3412048ea630161ad4c9))))
(br 97
(br 92
(br 75
(k2 6 10 0xa54e92d362f89ba75963f5ae4cd4733cce23d0b51ccf45c3c4e9ae809d2b509d3d59674a566bc8c95936e7)
(k2 6 10 0x1d20ccd63da853732cd71dd4245d3791a2c3b626e7046c3d3a275ce8709d12b3a90450cf41d0ea771d2a547ad48787f2027728e3599e6e43d4b43880a5731262e94fdce9b))
(br 90
(k2 6 7 0x5654262c953150a0a9298b1f3162a7b9da6bc4c1e4eb6296154d970118542e4b5945daf152844dc1477494ea54e02e9)
(br 78
(k2 4 7 0x65a26a51c495116a120ad711af5)
(br 107
(k2 6 13 0x46ba44e445a34c98292e22d8b3726cfd41445a4c4dd36c121497508679188292a8b137633061ea5)
(br 96
(k2 4 5 0x2548294ae940542829964591ef5)
(br 82
(br 101
(k2 5 7 0x18d428d3b9477e8c68b2de7b20a9b0f53dc392366e97)
(k2 6 9 0x13682ba47a8f58989b95a2632a6c8d3b89b8fa841d5ce3a60a4aa3c74c044588f406561ec478928b0bc4b8ee264063e43ce722233c1536c5))
(k2 4 7 0x1d2e93ba628f882ba536951c47490a6692ea1)))))))
(br 101
(br 77
(k2 6 10 0x304b92d48dc155371c2d2f21673378d751c3bcbcf631ac42d43fdae33c15628726e2c60aed0c63d90ee1)
(k2 6 16 0xb54451d414f522d3a50b3c5096a4cbb4c9192c516a8293270b04a9bf4f570a3a88a2e3da165aa0a2d4285723060aff42d1e6490525d8aa50872e5c237ab4b1))
(k2 6 12 0x829c25ac95371c562465055f5e629542c10a158b3452b3c0d580b3cc93352662ab42d4ad254f54059e64a5c083a18a5a0d2f7d916404eb3ee5604975a1e7b39e26cf3152eb9))))))
(br 74
(br 98
(br 78
(k2 5 10 0xa30e14056a2d622405111a57240b0e029887291834a9dc288869848a33ad7e204bf50b24d5)
(br 102
(k2 5 8 0x14d5acc4a542484ba4eb262889fe79887c4dc3150c388c942d58719)
(br 70
(k2 6 10 0x1452fcd2398bf61a8c5aa6ca1304738e734992a712e4094225ce6404f2404fe51982a51364b9aeb9)
(k2 6 9 0xf7519425f8e15384592ea730d4a14ee13dd1b5a972c316a53b9c88b541432b848a19897988a967a5d))))
(br 65
(br 95
(k2 5 10 0xed0d5ce2ae223260a768ed21bac334e7226ed988ab42eaa6b97cc1182d519297)
(br 85
(k2 6 11 0xf65699ecb2850122265ba4e335432cae17e8e573fcb1c5c8bbad1e3a53d10a430be6b45c91a2f59338cf1f6cd7389143ae43dd5a668ad7d8e1508f7659dac9)
(br 107
(k2 3 5 0x42d8266a6ccb1c2b9)
(k2 6 13 0x6792eb509d2950e27a3ca95fa408a176a5c4ead59e23d16b9196e13052e4c9aa6696a64916ad16a7aa4c0fd528f6575c932569962b59e0d2209c2ad64a8c708cb3ece3649aa668cb5c9829b))))
(br 76
(br 86
(k2 5 8 0x4c4d54062a6a99ac9116b133c26cfe45b2c8bac243a02b5)
(br 100
(k2 4 7 0x1117da2a769ae80cc48d)
(k2 6 13 0x1c6673ec87bec7b315845fbd4e91053f61f5506738e1e749eb470fd6196a60c04405fa339eb3914211a8b588ab2fd9a2fd4623582750c17abcc5f986235825283d5a861ad4bf268bf7e99ad7)))
(br 153
(br 96
(k2 5 10 0x52a0a8d3d471cf42357e61b55055fa3219ef553a22197055a972809aa9d1628a9c649a4aad)
(br 123
(k2 5 6 0xc332602f58ca5c4b97ccb44d8666a94a18f57da22cf1f723)
(br 159
(k2 6 11 0x15656a02c928eb1192d535c8c96a569aecd27a7ec04ad6a8e3a38ab798ab679aeb922a859562ae464992375afc4da26c3)
(br 168
(k2 6 9 0x27a74c3d057ac7c9e9fb1327a8fc5c89c446a9fa749ea4bcaca78c33269a75c0448e9eaf95f718e7a59773d6a725)
(br 78
(br 186
(k2 4 8 0xc9759c2cd246fd223253b4abc04356034d)
(br 166
(k2 2 2 0x13940511)
(br 194
(k2 3 3 0x4e4fd66501)
(k2 6 10 0x2eecb3ec65c8c679865f12e7d9cea386a7b0f5495593031967e8480a228cbac7a9d675c44ebd0c6467ddf03113ad0146467ddeba19e899f7a13d8eb19e5b632bbe852e9194133dfb99))))
(k2 6 13 0x2e44297ed5172cf1c27690acb22a429dac9256cd0433d88a82569c2768b97e911928752b5d20bf8abf54d15aeb809e427afd495193a4ed404f2186649e4852e62a55))))))
(br 175
(br 43
(br 85
(k2 5 8 0x67a3c239eb43232fb47ae44ad86e912e9599e87992cb1d6bf222e3)
(k2 6 11 0xd647b3c67ac465b0465ad4d710e7ea84973a59621ca1358c92d5af1374b9d192d495c048cbd45ab5d1ec31d26ba4c4b8977591e355c6658c149afc35cd53d96a2e52e659923257e2e5235299ea3))
(br 32
(br 107
(k2 5 10 0x1971722f0944461c4c87d3497162eb1fe61cac9ec54519867bb0723)
(br 125
(k2 4 5 0x1ceeb2954a649d6ab17265b3cbf)
(br 80
(k2 5 8 0x232cb0ec472e4465ea3d5fa3fa3c32d9e3b9467ac4c60afc64a32e3)
(k2 6 13 0x80afcad1dc4bb8c438cb4d9c612ecb21d5632ccf3b89339ceb4556150443a5d7f430b98996a659057a90571a832b44d4f49537464bf404ad38ef22fc92c04adaa873a56bf202cf15667b2e868f))))
(br 21
(br 103
(k2 4 5 0x44d0ecb287014ac3799647bec3d52677)
(br 96
(k2 5 11 0x32d1e74996a68cb9e89e32cde414f56b8872eb0c49a2e4388b73afc6ba4aad)
(k2 6 10 0x43b0cd7519365c99632d2b619aeeb0d7619572314f35c3fcad862e5462d5923ece3559ec32b5ccb6195a6a99a49501648a35ca941fce7759c67b926bf)))
(br 103
(k2 5 6 0xf515a5591efb0d6569f71346c913394743aae4152ecb)
(br 96
(k2 4 8 0x11cd7589729d2d44ed347aab48d)
(k2 6 12 0x156b5156c31573f28c65ac46bae43591cbf39e3217ee7898e795887918ab33874b2e2e45daeeb0e33ad133a62e5a6565a62238d132fd119f8ad2d511a68f53a64697))))))
(br 186
(br 32
(br 118
(k2 2 1 0x246cb)
(br 126
(k2 5 6 0x7d956cb186bf052b11c280a22b91d58643d7230dae6697ea1)
(br 102
(k2 5 12 0x810cb38dd68a8f639d56a697c19d567b1d6d57d9af110f61ed9309232cf262a5232e1)
(k2 6 12 0xd52e94a4ec443255a15aeb4c4c1ae8a53567aa6c04649ab095067a5cac2268ad1e6028c8adb685d2b43a0f2ad6356d3245a0caadaea9b15))))
(br 43
(br 126
(k2 5 9 0x186e944cfb35c5ca8e30dae95b2ca70cb17ac45cb8c3362a4b9015c9aebf)
(k2 6 13 0xe94648d52a6270a32848c180cf43551b4d17e9d4944059235cba74ad417ea77d9965a911718ab5c9ae1cebf17ec32e62a708c339dd2cd0cb1de4a5fa3e74a2aed))
(br 138
(k2 6 11 0x2e451c62c92fcb9338e32e461849fc8da946260852b051a7e9cc5694e79585aeb97e95a296dea98fb39d4d8d9c68b1d25cbb4649865f972a318646d615f9c65c95acd)
(br 126
(k2 4 6 0x19ecb0cf2b3edce6bae45c99eb1246bf)
(k2 6 12 0x5d125758c960ab48d18298a742126481b255691aa5192b53a44ea62275aaa68b94694b1113151d5673becd788a4630d4a465c20eac37491167b3449596425d2ed)))))
(br 95
(k2 5 7 0x2ac4e92eb17e99ac31ce8d2aa95a1e80982d521eed)
(br 97
(k2 6 10 0x89a9f0f4ad417a8852e6328f1ea6b1da7a9dc91a323fe563b66e89ba43f61e43dea3b8e9564eb958f53b4599cb2c4e9fad7)
(k2 6 13 0xf51facf494a519f15142ed202b53345ab5cd507ea3ccf558cb23dda8d67bd4cb1eaed4646590465b8d2e11ecf4e8ed35487234cf668f32ac7532d462c5aeb90976584ebd54ec1)))))))))
(br 64
(br 98
(br 83
(k2 6 9 0x11d13a8e9e613ae182a640f2f33fd3aa520a44e3a276da2eaba26b9c48c70b9cf34ea2ac91d3190c7011230573a2220241b9cf63dce7415e6475928d)
(k2 6 13 0x1e52e91a1e8d52a9a2359a4c88b335422eb0c9d082b5d4ac111d25ca127586b516a739aa4e992bf))
(br 92
(br 142
(k2 6 12 0x17739c8d09ab491a4296a9714a5f14f5fb54b51868d4b956529cf3f1565a8ba769aa4694ac117e959966bc8d15)
(br 102
(k2 5 13 0x748a2514546110d06495d63aeea5466639cf626cbf38e7eab0f675a8c919d6d51eacf)
(br 118
(k2 5 10 0x1374bc2ad82e915574afc7aa831f23582919625192e50b2caa87550c4c8997ed52aab5)
(br 90
(k2 2 1 0x12f55)
(br 46
(k2 4 5 0x10aaba28977e9428d1fad5)
(br 126
(br 70
(k2 5 6 0x2032f269ea79256a8ac4898b1acd8473986e923e919d355)
(k2 6 9 0x3a4a1143015f43580a9542918a19f99f251d22a2a53c8a550bd447cfb286fa3cb545850b691361f7513a4919c33f42885b486567d548094a709ae678cf7a95651))
(k2 5 7 0x1866a99ec68a74cd0af50f27aa945f96d1954b15)))))))
(br 80
(br 95
(k2 5 8 0x7abb592c34b8be878c36bc8c849da4bda43252e25daf3f1ce74a0315)
(br 97
(k2 6 12 0x3d4cf7aa6ebcac2b11ea7ea9458c4c256cb53d134dccee911a4e9966ac64a799ea6a2b011964ba8c52b5cb5)
(k2 6 9 0x65ad4659ed151255ab346ba5c3b56aa72946794a6b9aad7294f533d4724b0f669195a92535d92b1)))
(br 116
(k2 6 13 0x4291ac14793226536ab20a73cad4f1ce9b47d1335cb4a6e4db2c45dce7761a9423448b34ed55afca7091768ea32d4a5f865cac65a44d7196570ca65b051ab1)
(br 122
(br 88
(k2 6 12 0xab19acf295968f1946b21e770ed65856519869b19a61b5c479ae57048a359ea718665a331d10f609198e951769aebf)
(k2 6 11 0x8794e29e0a32b04bf759864d94e9b1c48f1958213ac1488bf66882afcc14c83b57e3d92e9d33d1a09d609654aab0c34c94aa3))
(br 44
(k2 6 10 0x465624653a5a9c424aeb8ea2a7e892ad54b0123dd7015f9017d8b5405056b875b5e4a4959619301294ed32db44e96260a0224b015a8cb610cb809f6405c63057f55)
(k2 6 12 0xcb2fc5a91a6a93a5ab5ca72fc6bc8ccf20ac1928b14049a404bf2acc1aa9c411a0745d5a9630513f80c74d538c643060a1c6d510165892bad7e17ec332cbab58e8a57e9da65)))))))
(br 69
(br 44
(br 98
(br 82
(k2 5 11 0xf76ba266589d3553643d72c3196c124c5ca8c3b9ae65ab424dc21373b738e7918c64bde6a7)
(k2 6 11 0x24d5ac91ed2342d0514e70bcc2fe2a3d992609265cb54eb475055395a3a8f6709aa64b9c4e97217d423d92ec3))
(br 142
(br 107
(k2 3 4 0x3251930cb9192bf)
(br 161
(k2 4 4 0xcf67b2c58c654f719eaab07349956bf)
(k2 6 9 0x3d4bf173011975f4655795887b2e9e8f2f25f99273c4c5f9ea46656334bf658a7384e789d54bc9568c8d5aa855d5592e38994f012969e568cb5fa3232d4f7a8ab959173fdc731)))
(br 65
(k2 5 10 0x4e992bf33d7e6699292a027d8f77a8bf74aaccb14a3850a348ea2953a76866aad3d3a51ab9)
(br 175
(br 43
(k2 5 8 0x659428cac4c12567d9c6ab0f6a348dfac3508e3558cf7d8e12752e2ad1ab9)
(br 32
(k2 6 8 0x3a4a149632748ec2fc76ad0c32c5463dd7f130fd5292556a32cb24a91cf54a4ea2a44dda2c59ab91fb01)
(br 21
(k2 6 10 0x2ac58a34ab2c57f151ec558f6b9196cf0b950962c118274a127e8e73046735e2aad1377b9ce23ccb26cce2c56f304ee33d72a5)
(k2 6 10 0x136b930448afc5f9c6ab19b190cd9ea127087b454977e8cd829daa106a21ac45c9462a2fe463ad23648eb659153b52e49582ad))))
(br 186
(br 43
(k2 5 13 0xab1e52e7d956329aa6690a4e9111451ab91963354e195231fc8d3ece15ca8453962c91dac1)
(br 32
(k2 6 8 0xfd5ca944ec14c33c93a82a847093a851724e96274b3474bb4648c98a941295fa798fd708bf3a5da32d62ad)
(br 86
(k2 5 7 0xa571b24cd1fecb1965f48c6491a589aabf0b18a8eac1)
(k2 6 13 0x80b5480942fd3b44eb34b91197d9865c8c36ba8674a342354e8b9e4519365c9d5d24787e278be80972378651ccd7338a7404d7a3a2e285ee30450ae4eea5))))
(k2 4 5 0x2ad3aa513ab12e4589968d14e619963ed72cd))))))
(br 14
(br 98
(br 82
(k2 5 9 0x4ec49738797992331a9cb932ca320a32a0232d4223cbe2172b3a4d732cee444c928536c3)
(k2 6 13 0x2fd1a4c9365f1224cbac64922569329d25c4ba8464b2c56b04234eb474c973a0a1948570a9c989d65092ec31aa3aa2e799c2b9))
(br 142
(br 107
(k2 4 3 0x2fd92a72e4ad64972a5)
(br 152
(k2 5 7 0x32cb95c99626a94bf3b57e808bf608bf7a8ab5c8ff45d96ad15a71972cd)
(k2 6 10 0x569ab192f238ce265c9460882b1294ad162714788cd55792f32335bd4354d70121e8ca265fae48c8cb2fdea32a0238cf51930132d5a1c6ab11c8f1828ac3c58afd7343)))
(br 76
(k2 6 11 0x20ac11347124675afc80a62ab1568297ee90911d487afc9b7aac5c661936519964b842a5d7e678ed608cf58a847aa0258876aacb13557e32daead)
(br 65
(k2 6 9 0xe33042955acb14a51ae433572cf08d7389d2b4debf1ce80afc60bd46a2e48e334c1478cd305424c4a13fc8f7186751cf729df6ab)
(br 175
(br 32
(k2 6 10 0x334b1284c147936a519a7120a929fa9d404214557e93a66ae45c9d2ed1fa80a2a455fe79901708bf495daad)
(br 43
(k2 4 6 0x2ac50b0464ac4c3509562ac79478ee35d46b9)
(br 21
(k2 6 12 0xc910d4221843568d580afc46b0c3f886b91f7770335925cafca323172cf17e202c92c62a5c98667cfc748b124cab5f8ed5c8929147556b044788d5089b2e4e31facb23cca32d5a15aa333ceea5)
(k2 6 10 0x609c41d4e24dac4651c66760a44d75f8bf5199632562a116260c9448a2e4b8ea799aeb905c944cd3262a2e4cd2fc5fc25d63ad962e52e23d82ad))))
(br 32
(k2 5 8 0x9d58c14b913aed1e4a124a850b9339aecd0750eab9a08c23890b39ced3c942ad)
(br 88
(k2 4 6 0x1d5f7238c982ad15c3a95ae315ae9)
(br 96
(k2 4 6 0x3b4b92fd4255a34468eaad1aa76a0a9d)
(br 10
(k2 5 7 0xb92345ca74cd156bf2e4ad8a85198834a748d2f99e2b)
(k2 6 11 0x11517e1748d172d58aa849d053c551a5f0d55fa6265ab542378a22e51a539562e55a3c8a166a945c8a580b3c6581a5fa3ca94851aa8d142ed5c8692853a2e4d73a59a57))))))))))
(br 34
(br 98
(k2 6 12 0x234be3d92e49996a126c5cb041dcd732de6879ce64a6c87ae48e93b5561982a509339d7e66936ad1927595a6a94a1dd72a30c924de60be3ad228d294f373852b24f682869294b94a5c2a7)
(br 65
(k2 6 11 0xa529d722e5f674aacd725c9b19ea30a57b946759365392ead1fecb056cc4ed55a2e2ae162b531738ab4c9aabf)
(br 142
(br 107
(k2 3 5 0xbf42cff3ccc3172a5)
(k2 6 9 0x17e714947a93d56c650111a558d6b915a3254e43d7229cb9558ab425195f8c9126bf35d0c4057e76afccb56a32404ad718c3304bf7a91338d192fd722b40e2c95faac4eb0c8f31))
(br 76
(k2 6 8 0xcd38aaca5087afdea4dac455c04bf3051a8a864afcb1668cd52901335aaa119a5f9624b9366b996ad)
(br 175
(br 32
(k2 5 8 0x9d21432a7572fd1daa1143050e11dca126d72a50a15f9622ad72cd0bf91982849d652a02ad)
(br 43
(k2 4 8 0x1564bae4b9668ca528658a8ed4e9aaa1156e3)
(br 21
(k2 6 12 0x559c4770e29b1ab011822199e71ae4608c15f8e952ab49ea345d8a99e2360a33d3a3d89d60826c554a213253555a4ac60c4ddaa1)
(k2 5 7 0x58ba5191631525d7e24582a11d64b9829b12e8c982929d6ad29e5f99e4b9aeb9))))
(br 186
(br 32
(k2 6 8 0x559625c8eacd1da1960a9d1014ebf53d5c9d2508ba4e99aa51fa3f592669da425423f5d232602ad)
(br 43
(k2 5 7 0x3cae45f38c7713b0114a35cc9669daa11014954a469aa65)
(k2 6 11 0x9e94e32a34e932a4a1a89aa511b190b1468b932a7407932bf49d1354a6ac0414eb93051a6a9c42a8d4b91351a528f2234ca175aa3a5da4ea843051a4e8ba308c1388c13a94aad)))
(k2 5 6 0xe95386750ac4539eac16689a3a9da4e8ab29ce31dd1ab9)))))))
(br 24
(br 98
(br 82
(k2 6 9 0x2dee73cc6335cb907964a8c53d3635c762e6562849b89b0c29c7928eba66d543250500d86978de919c2cb)
(k2 6 12 0xa10ad4997c49ab5924c93aeb0eb51a6c6ba5c56b04cb08d349c264a9c50a2a919d64bb0c3cd1ab9))
(br 86
(br 76
(k2 4 8 0x4ddea6a9923562658afc9b17ed7063769fecb)
(br 142
(k2 5 9 0xb187a82e344dcec9988d64c52624e86bf07955a3c70b5c64a6ccb)
(br 65
(k2 4 5 0x29452b9e166097e73aad425588e359f68d)
(br 175
(k2 6 12 0x70956331f6c91ce211cf2f0413a9138a8cb52ac42fe2a76a468d0435f94a91b5466a1337465132e62a709d244dda4259648dfa3064a15)
(k2 6 11 0x146558acc132cab649ce769016a9e41e62a20ac41e4ea24a75588547094a6a8bf3c8baa112315a74859ce559da17daa710a26094a8d)))))
(br 92
(br 70
(k2 6 9 0x15f20c679ac358d45fa32a72fc6b158ab2bd0ce22ad7c833382a1fa76d7cca29caea115648d9e97a22fb1192fe871d186d7)
(k2 6 13 0x834c4833ecab2854a58bf44e9347ec541a8ca1e49d7e85a26c74122651686a2a8a526b545553aed13acd))
(br 88
(k2 6 12 0x2651d22644dea8d33a7264a84475ea410c950db4132917ad843d4cb66a0a4e9ab191428ec94488eae9)
(br 95
(k2 6 9 0xeb6199228a74a7264d5286335224053a475ea26e634c8ed74aac19265334992342a80b55053b428a348293a6a91566d7c65a645627482a1)
(k2 6 10 0xc112e4d96f50b5c7ab2d8630c61975d23a474b0556a5055a0d754ea9c74b341c44e942655584eb5d86c9))))))
(br 98
(br 83
(k2 5 8 0x8094ae71e69314b11414799cee10a5799ec308f2c9)
(k2 6 13 0x39c2de47a94ba80a94992449b4688d8e847a959ac308f52a7452b04619424da16799c26bae4245ce649ae70936ad11d0b592294799928d0ee93568a548ceb619722e4f6a3))
(br 92
(br 142
(k2 5 7 0x61ac4719eaab2adc6898c36b97f0f2aa92c8c0eb5d7a9e66ba6319)
(br 65
(k2 4 6 0x28ab47527469294748ab7f9e66a99e8d)
(br 175
(k2 6 12 0x1fdab2346956510fe7b0ca3ba953f0d646b04439133f8bf2192e21e8e30dae150ab6ab8c7db3c334ea7694a2fd3a5050a10ae129542274d28c904274651a5fa135aa275da3a8ab468cf28d9a57)
(k2 6 10 0x46a3492853b4cd2444e91a691e44299a4e954559d43288d6b88d5085f35cce3c90f3b8552354e3f46aa3446b34559d47e9429d226ed2b875464652848375))))
(br 86
(br 101
(k2 5 6 0x64923769626f0ac4164865708ed4ca1c10ea350a1eff)
(br 95
(k2 6 10 0x23a8d1eaed0e973a0cc13c8eb808825088330b245059280a64488413990eb11923263a4c9da58c2c84a267aa3a3d6462ad06d5)
(k2 6 12 0x12f4051346476ba4b1182e326ca314efb155518a7358e3508e34da32454a714f237d8a54b87bc0556c9051c04b128592d51426094ed7)))
(br 80
(br 65
(k2 3 3 0x10a60aac8d)
(br 76
(k2 4 9 0x2fcc39599cf335c5297f0111ac1202c91aecb)
(k2 6 11 0x20ad7ba9eac32eacf10abab2c308ab32b242951a4eb04b165a02649f62adc66b8b1518cb679835f0cd289824285132c4d44d014689d2148224d2ebf)))
(br 50
(k2 5 9 0x26ccb3d4d75297ec31015f9569d29c266024e94ac9)
(k2 6 11 0x2949d474828f26d62538a75588cc75822c44c9da414148eb557e19aa716251b2c8cb04ae17eab29506f50f510aed609fa3051a122c36683b8d63aa34ed588ab1965fac458a949ae9))))))))))
(br 44
(br 83
(br 103
(k2 4 8 0x4391acb1ecf320cb924d01)
(k2 6 11 0x10ee1246ed14a41582629c276bfc5f98a932464cc9d54c5720d0ec914a62c8c7b174699487b319624a4e11c2c12fd264cc833f50e554bf4e60ae7080a94c96289d8c95af3))
(br 81
(br 82
(k2 6 11 0x9323c9716a8f3a906550c37e8aa6518a61bdc64a1461869629730918662a4461996648ad629e4589729d)
(k2 6 10 0x35456a1cb52b4c39890e4997c2b4be35142588555c8b9a8a127b0f75a99258a5c13ab5334ad649aa61972eb))
(br 95
(k2 5 8 0x10ec12364c5425aa4d23284b561a0a858a164a5c769626a8e6ad13aeb)
(br 73
(k2 4 8 0x50a349d354c9314ad33c8999eb5)
(br 67
(k2 4 4 0xb14ea6cb9142c31aead)
(br 77
(k2 6 12 0x58b2c254054a19d626ab0c65a74589d2cd186a10a561b14529927693ac1089b9d3761a1eb91e6ad)
(k2 6 14 0x47996c312e8f32c8d619c65a84b96ac31e57218c8f1cd9ea50cb244972e51eb10630e64bb3d969d0a513747a02b9315867d9c63fa841cd2ead16261a16799c232cb52e4b14bb5c42d9683)))))))
(br 14
(br 103
(k2 6 12 0x1cc8ca4cf51ea9716b0107375ae423c89a851f5cb0ca72355a6496a478f5464ad588ad3f873418a74397229586cb)
(br 97
(br 82
(k2 5 9 0x4bc04fd4bba47f1fe659729b20af51223260288b145a92e73a3c2e92e7ea0246a84a7a2693)
(k2 6 9 0x32d2b4b972bf136439263fd3685cfd7748d2eb50b94cd424b8b58e932c11363b582bb8c12d662a6895ae4bf91ac48f8a3358a365a56eb))
(br 95
(k2 5 9 0xa348cc13ac4390651bb425ecb60ac446d82931176094628b54235065191349b9c8ba1697)
(br 107
(k2 5 14 0x6326d4abba9a9f9469892eff0ff65926e120b230cb58c2c28d3a499298b9c6c9136f3)
(br 96
(k2 5 11 0x2b4b54990a65a9c8d16a58a3c2b5d23dca71ad968f91e8711e53b8c539ce831367992697)
(br 101
(k2 5 9 0x52a8dd65693652b24b90fb918ff26c6a21ac43ed0e758aea710e7f8a55aa3c97)
(k2 6 11 0xcd73b9d4a24e5e3aca546883918ff4c9923aca524de6c518a132b515ac929dd61d664b1646354c94b8c952a8c52ac473906315463a90e5899ab9)))))))
(br 24
(br 81
(br 117
(k2 6 10 0x13f2e4b51e49f972a514a1f69321c919f8f2ad27e324ad3c8795c8ea4fc7938933751c2ad315926694a538995f9729d1926a9964c9865f97309)
(br 82
(k2 5 10 0x3ec792c4d73d480b14cb3a46591e4db0c3c9d2b50f24e92eb9)
(k2 6 11 0x12265ac474a641e596c9569e45abde6210f234e89b32e9a9f8b9859f65f09b2856a2d59253883245727b0c52e8c9568ad768ed2c4ea1ae9928449ab56a97)))
(br 83
(br 121
(k2 4 7 0x4ecbd8af54051933c3050e3ca5eb9202c9)
(br 98
(k2 4 7 0x126e1359f67590170936e71c2991cec9)
(k2 6 13 0x101244509929d24c8d158ad9c8419584124cce284ae3f6037507b33687a1e5e498cb678873ae461ecfb73ccc0ecb17a99a509d25f982990cf64972498fb918eb7f97e83)))
(br 95
(k2 5 9 0x284990c975a747f23c9348d1739d3a46d264c887508d547b0435e168b8a12d58697)
(br 97
(k2 6 13 0x21c6b936508993aad4911425a93260a34469fa7a9da66ac4911ba5c79629fa2a8c6468973d92b3f862b9cc94d9131d29b4983ca5c8d28446a3d72a5)
(k2 6 13 0x17252b2cd5334c93141ed9e4db04295968f17212ecf1d2a51d6c965ad42749148c7f30596b108f6597260a1c23cfb56a4c295051370b38497659e626d92d7)))))
(br 34
(br 83
(br 121
(k2 5 8 0xbaf52b44e9ce759949d9b9378d9fec5182cf0c18098ab9)
(k2 6 11 0x2e46098aff0bf49bb47fac47fa1e8095a41a1c7f9c23d8871ed4a2c5db230e13da0a918c6c91534da0ab8b14cd4988d3d8ad5894a4a51340592314c970b9c398d63d9f64192680972cf))
(br 81
(br 78
(k2 4 8 0x5f2fca1122ad15a351ecb12e4a5)
(k2 6 11 0xa12b5929192658944214879189c56972eb1ec56a4a5ca942452e4754a799927905fb25d62652e6197225d623a4ad2e54a3dc244b9f625d9626e7e3154a918b5b0cf6f7))
(br 95
(k2 5 8 0xb15893248b0c83216738e6ad186a112e7f0c12b6363590b4b9f693)
(br 73
(k2 4 5 0x4dc4cd733c3ed9ead1ae5095ab1)
(br 103
(k2 4 7 0x2026b5ca3e2eab4997a9f65885cb0d4297)
(k2 6 11 0x16ab5659c6315824193a9718632cff03b7498a80b0d6a9b14a6b936a10c32953650ac43cd824b90ead0972d41752e7b21c4d92e916196248ca132c8752906385aeb9))))))
(br 83
(br 121
(k2 5 9 0x97ab5ea50b049793773a52eb17c911ccae4de367fb147ab3c50a022358ab9)
(br 103
(k2 4 8 0x6535af27d8ff75926ad285010d6b9)
(k2 6 11 0x9797248d0ee126d826596a708a55c87aa958aff1827f962ed10e246654ea6e71b24315fe64a22315c276a4c669d28097221c935f91162849b14b9708c54e60ae7)))
(br 81
(br 78
(k2 6 10 0x32c7b2e45cac42d4b93de4c658f65c8b958ddc5a9722fcbe2715a3dd34352025ca941e56a4c97e48972eb)
(br 123
(k2 5 7 0x65a96622e98a971f665ab465bb47dc8c629867b)
(k2 6 10 0xb1226b92fcb12e50a5a8a52e8b130cc93a8ad328c32e4ad48cfc134a23ad5a1a885354ad2f885314ad2e52e2b501314b9529e42e63a5f94a3369a2870b1d69312e6b4a55a3d5db09)))
(br 95
(k2 6 10 0x11ec112f46d822b61693182830e746d833f1965c907232d92d42498d6399067d9c665a5c6488d73986eb)
(br 97
(br 82
(k2 6 12 0x9b18ec68f0e474b344dc2c23c9b3389b3c90531bf44d9548e99ac511e4d8be669428d09b7f9aa25d72414e7478852f9ec3ad1e3a5362d4975c9fc3a626a7a6e7a98a93)
(k2 6 10 0x9b3dd6a479ec910b55088d4d8ea9716a7f16a509ae870ce1d2673d442ae52e26c8fb7a2eb116a9316a17542c1))
(k2 6 11 0x425062d602ad2e456972f543c9ae9464655898a3152e11ecf2c5721627b294b914a87a32ff4d81ad9e9720c75a1d5acb09b3fd1e3fd8291ac4479fe9925d96799c213a71a6d92d7)))))))))))))
(br 139
(br 74
(br 101
(br 127
(br 97
(k2 5 9 0x8cd0e8e55a3c8cabc8c9dc8ca44478ae3b99e246fd3d4232b077529ead70e314af5479af0f)
(br 88
(k2 6 10 0x1134ec298e6a139a0a50a1e32a4c2152624d16578e66f0eb49a868aad41995e45c8c48d9eab0499b60ae3)
(br 196
(k2 4 6 0xab369d655ae5d2c12859e88a3541)
(k2 6 16 0x5dc15e79409113c92255a6241623773490f284ab22a948714a931112aeee990da75bb449b8440a1ecf1153b51a4999e2269ba6377529c3ad2469894338d6f2df232e54a4de2b41))))
(br 126
(k2 6 11 0x899ae8fdbc55a56e917d48d565cc942c54a8a92e35e0a67cdc4b85cb0e4648d565f89d4b9628a94ac3a08972ad9e2732535d1328455ba60a51cd74ad159bd848f95a50dea51e6e2e65745)
(br 122
(k2 6 11 0xcf25cbf256ab164b12acb9619ae186a598c3c5891aed0ad87a628db8467bdc6b8cf35d6241947608a5133a8a82b18788d5057705)
(br 123
(k2 4 6 0x18b113350919e4bbb5099ea72a192792a3f05)
(br 135
(k2 2 1 0x26f05)
(br 136
(k2 3 5 0x22675a7a71a4b05)
(k2 6 14 0x4b4227374dcda4bc6475cf455ae5da4dd8a748ed3a636a28c97199b091d6b08eb92a3ea382354a651ddd2212425dac9514e98c8eb44c75c64b0d0e7211e9cac547718ed192e32857705)))))))
(br 95
(br 96
(k2 4 5 0x1ce6ac04bb4156270bd43d5c6f7)
(br 75
(k2 5 7 0x1eab131b8c8748c319c71338d0b7b9017e9ea3d48b3de963f656c3)
(br 54
(k2 6 9 0x1871385a26bb10185aac858bb89ced1b84a263de4a3de322ede27acc48fa566ba3685c5480a0a35de27ab8c82a12618c37e8d57b941465c723)
(k2 5 6 0x1e280cad1f0c380b8c78c65ef0b46cbf3128d2b46cab38cbf23))))
(br 107
(br 97
(br 47
(k2 6 11 0x5453187a82f526e87c5455bf47ecb47fc8c8ab242369ca2c7ab05235293a1c66d58947052023ce2a709d238e0ab5)
(k2 6 12 0x315053f455bd45ab8e027f8b5798ab7e8433fc5443a2b231765aa627722a3fe0a7ab040db3d8a8ee1b662919823f8d43b8b9458b61227722d06156fd3fcf52b88b2388343cc910cfe1fe46a5))
(br 96
(k2 2 2 0x58aecf3)
(br 93
(k2 6 10 0x34962ab20b053c6f63fe723d64620a8d20e22a520214a80b8dfe499631512555bac75c2c3ae56898b192a624c62aed)
(k2 6 11 0xf36495a3f572a32c47996a669da8d5dca0a4646bfcfd5c8a09e2631c5922125cbb505588b94048a96a8f192a514acd3f616ab16a3855ec5))))
(br 113
(br 97
(br 75
(k2 6 12 0x2350185837ad901958810ea943d54a88bac2ea16c114aa127443d093fe562da0a1b4f545a16b11920db05454f52c94347c6a4ad017487aa02334e51eab0f52c9e64196a285aa3fd8ab9)
(br 67
(k2 4 8 0x17c43e7b055895684bacc115715)
(br 71
(k2 5 9 0xa15dd7ceb2750f3041590575916a51d6b108118d6a2e8bb2d48b214ae2d6721546eab)
(k2 6 10 0xa108d304b53ba0cb105da85061e4c920cfea514a5ca026290174972a52c47ab04ee8b082a2cc9529625a97cab))))
(br 73
(k2 4 7 0x1d65a99a8ab24a5314c1)
(br 85
(k2 6 10 0x11a8d3d5096aae4551c423dd67a8eb6aa2a52aec66a0ab51730b24e4459a3dca584847c15d61c50ec9)
(k2 6 8 0x3acde2b4aec914ab910652bccd53fcfe3d5052c479b54ee4781954ac920c8294a41a3446ab50ebb))))
(br 137
(br 93
(k2 5 8 0x48dfe47847a84baf5131285398ca84ff3d498c24a1c66465aae423de6c5)
(br 97
(k2 6 10 0x79d6d2b07fbf656e925635bfdd2649e74b05bad8d645c04404d645850cad0679bd50b1e68588b8088322c7f1168f11e2b42c53958e72d4d6b9)
(k2 6 10 0x3053941a5620d1666883629ced518a637986aa0cd6af1826798a93064c658a808d5569ea29572a3)))
(br 143
(br 98
(k2 5 5 0x6f30d4530e56f380906b92bde247aec465e2eb)
(k2 6 10 0x12b4dd7d50461dcc95d6430ea28082edfab9788c37b8c348e0af539d76559fa919d67ba16ad080ccdeb191fa6190699a5611a6698682aae4642dd6e9))
(br 149
(br 65
(k2 6 13 0xb91cebb33c62c2c2958a7eb0c3cc57bad8a769ef1924e62c9435a8623eb29748caf33c3ff12bb1ff4135461bcd42186a13567a7bbd432556678f53fd76ad1373d456e465abfd86e9)
(br 116
(k2 5 9 0x7faad0b119479d4ab232917f8e75060225b099b8f542636c3)
(k2 6 11 0xaf0c6bb1373f43abfdeac30c62e49731586858c1798bb9899f010fd5598a7998a73a2a7ec0586568c55d862b0cf392830d7266a5c61cc4c12ec61b3c87badea8f)))
(k2 6 9 0x4fd8a5dbf632c58585cd8587013ce025da3656cf4406168dcc4182c58cc94618bb999e6f51726191b11e30d46f308f48badea11e25ceb6195f19628930f5a395aeb50d3b48dd337))))))))
(br 64
(br 98
(br 87
(br 73
(k2 5 11 0x4041d17a3c65468d688c64d710485afc80a4b271c2f5)
(br 97
(k2 6 11 0x48a3c8327477284474c2489dcff2448f468e7528494e87750874749e6899e24ae221ddfe7b8dc47e02899137aa4a9bdbc2f9226b)
(k2 6 11 0xc670992cb1070b1968b1971311f44daa20d137390144d923dd06899af2b584f51dd4af30eb649ac584ee3fe56386324057ebb)))
(br 82
(k2 6 9 0x107051e4194ce5da2c3c9dc235d25c99a609ae8f0da659ae8708d7bbd6276f0da89ae41b44a3cba47bb34376198297)
(k2 6 11 0x38c5cbd4f117f231733f17f155090b78caeb69fa5d232564bac3155a89d75b0c5a9d6609c2cb1152e436b0d42bb)))
(br 92
(br 82
(k2 6 11 0x36c8ccb96bd4e149479c4471c541dd1b01162898e751c7432a56143234b62643d2b4de0232c8f44c87b3cf32aca37a9aefd2027e89cbf50991a4a3f5ea5063a3f5cee9)
(br 80
(br 103
(k2 4 6 0x21280b0d0b22c76aeccb)
(br 159
(k2 4 7 0x89a8ce335c66aac55afc76a2abb1fe5a9eac3)
(br 138
(k2 3 3 0x2c2e938c469fb01)
(k2 6 10 0x3a4f53fc7ab0dfa355da66a5c7e92e7a88c9fa976a8d466996973548d7e897355da4317739d41919c228daa510c37f9e64b9da25dab4d0fd3a484c664692a9a2ac977a96a3d59a6d))))
(br 81
(k2 6 9 0x75b35233d497465d65f8eb2030b4b91f3ac8f2a9018a85566b541eb1d0f2fd4b99a850ed42e32b091580a4ab5)
(br 85
(br 70
(k2 6 12 0x8cd2c12e8fa5bd4283431fb677ab0acda09da7f941a192b7e982888fd455373d6c2256fd455118fa02e9232669eabf08f3f61e8ea2a7396a66a1759)
(k2 5 9 0x23c3351ef53350a36a5a970f266c751509142bf41d4f21d65a32a32ed202b5))
(k2 5 8 0x7a9ab2346435506e71d432e3ea1c0480c7d6a3546a2fce3588c374a5c16ac32bd2e5d9968f)))))
(br 80
(br 122
(k2 6 11 0x28cab33d2b2c48b4b9562154a518a52146b468a52bcda17b7892384cad0f4059ec31099192e80a1ebf)
(br 113
(k2 4 6 0xe95f97664c152d354cd)
(br 128
(k2 4 8 0x3f4ab32d052ecbf354b527e9d)
(k2 6 12 0xc319519424e13fced2461fa82d864a8ab5c929dc859c26ba332b0f16bdb408f95a72419aea5618a514a42586fd659da1872b66ba442519769237b8e94b9197890548e4abf))))
(br 95
(k2 6 10 0x5a9ee828b176c64519aa70cfd6a25e0b01137416327bc8c38d6a61a0b15048a360a66ba43b64a424af2c5d2c1559da6baae462890530cda2c69a3055e2c67e116b14b946f5)
(br 101
(br 56
(k2 6 10 0x1d63adda4164613aeb3b563190ed27632cf0b58cb049d609162c5264b861a755e2c59a2bd3251bd47e99f01)
(br 71
(k2 6 10 0x87bf50523ab526e234af2c60a1de5a30d334b656e910152b8c58a0a1956a4b9831920aa558842a95863852e2359e48836a3aa53b582294af4c99af5)
(br 116
(k2 4 10 0x2ac3babe0a9ba46a52449933446ac46b)
(k2 6 12 0xc32ac8d266866b94360bd480b8c3ddfa7aa4b2b0ab0f77aabd3a6496b1914a7aa0a76a324056a651da5a8c3119a1ace6babca37a89d29452ad452aee0277))))
(br 116
(k2 5 11 0x30433dea4e47a469ce35ce306f2b78b0cf752824586ab668669e2c34c8529daab30c46abd828f)
(k2 6 9 0x66c9465202c316282c64759daeb38a028a9825289d2ad2515652932bb202c3232c141b5c3050f464d758b0ccf186a32bd1ef5)))))))
(br 101
(br 97
(br 92
(k2 5 8 0x33a9452a5c2fc3c4b9e4831eabf28c4ac8d21dfa8098aa1)
(br 66
(k2 5 7 0x46ac5257e9d27ba843c91af513abf0eb649aea3)
(k2 6 13 0xa1274a319a7aabc1951ac5314e957a4a8a9ea5193a66982284e92270111af51066352dbc6688da4651dbd8a4adfa7080c474c9589ea275465798a6b)))
(br 88
(k2 6 11 0x43c7aa1eff08d7ac64ed1ea87cb42b49d2eddabf28e3d4e274c147ec4d15424ed3dd5a3fcad3dc6795a1e226ff38cfd5da843b55a7ba0a7ea4ac9)
(br 103
(k2 4 6 0x2bc8324cb948c50a8c8ea5ebb)
(br 100
(k2 6 11 0x2328991aed3150111976c147b98c44e5ee1212e3038a4d5a519324ea0a6094aeb12514a91c4d423894550602fd)
(br 112
(k2 5 10 0x4050e7a850a1dff4110f2f0974395c1334191946979bc2b8f591a5e31a943fe868d8d2932371d)
(k2 6 13 0xa13f4e9465fe7aa028d21e419da692132f282498a550c1474942829052fd26871da5fc7446c44143614c4e97698a99))))))
(br 95
(br 145
(k2 6 10 0xe9058ba5daab232a3494adc4c285dabb0c364b8c89ab484d8d0f6a856b556244cab768ed438d521dc238d86f5)
(br 96
(k2 5 10 0x216931070b55976a19742ecbb130b12eb8c38ef6471aa5da367315ae1)
(br 112
(k2 4 7 0x1ab139fa366d1871528c97)
(br 138
(k2 5 6 0x1fa78caca1a57374c4142c3bda770106aa34ad809e2e3)
(br 75
(k2 5 8 0x56c5f2bd3b4ad1312c5edc68717239893265427b8f55890ac3)
(br 57
(k2 3 5 0x15a58b8cbb4ed1b)
(br 54
(k2 6 11 0xf54ae82a1ac687aaf092baf11ef1b1018590b618bb42e267b87a9e244def7b7190b2ac8f3f126355c6174e3619317bd34b1a365d8ab2e8bb8988e27e6bdedc638defa7)
(k2 4 5 0x7b9e27adec7ac6ce387a3651a27a7))))))))
(br 107
(br 97
(k2 6 14 0x21d565d9b4c10bac523542329721047f23855a3cea3b87ea850a415132e506a513a5a53f52879cfd8aa6905609438ace43f5424e9cc3053ae1)
(br 96
(k2 2 2 0x79b24e1)
(br 93
(k2 4 5 0xff55b8d0b256e10ff70c4c50a2aed)
(br 87
(k2 5 12 0x22a52aace11d68d852c9672219014e4a246bad7756d4d2733f2f8eb4e4fd3ccda8a9c239b24b9)
(k2 6 11 0x4991aad0fd5ca954a4790e295723b5d24e60a272873255a11ab92169c88ea1216ad66874ae531398baab10975972c5)))))
(br 113
(br 97
(br 92
(k2 6 10 0x24652a3491bc4879e27914a91aac529cc8eac448c774694a398c143a84164f21cd2374a2647562970249b54a6a93b39)
(k2 6 12 0x634ba3c471dc5bd2e19b6f50ac4264a12349dc4aac468ee28473858c6284e2850aa478971dc8552a0c919ac0ee7aa35426aaec611fc974c4f10eea123d4a4e8d6c490ac5))
(br 98
(k2 4 6 0xa32ed1379992a524c97)
(br 93
(k2 5 9 0x9959d5aa5099b3cc46b172712ce830f34151a2e4fea10235aab920d4a770e68f)
(k2 6 10 0x1e6479067bb24a12c4f5569e6829aa1d6669c5194059226ecd21cc150875b2506ab043bcd014446ac2c6ace4b121288a2a569ea8ebfd56b9))))
(br 137
(br 93
(k2 4 7 0xff23d42f52851a41a322855e56ae4c5)
(br 97
(k2 6 7 0x13f48b148d5798aa130462a8c7ba853d40542f51dede5bd3947a944b94252c7ec8e725ee6e25e32b9)
(k2 5 13 0x1ea5288317e0258ab4cd18264a4679c251141491bdd8a315ea66879bd50150abc62ba479946b9)))
(br 149
(br 71
(k2 5 7 0x57972f33a4cf1623c99a1cce70b50a9539748a562b0c618f59e962bb)
(br 86
(k2 4 6 0x216c115e3cabe02f33acbb1926b)
(br 116
(k2 5 12 0x61aac4687f3d51a8315646bf586b946c5ca5c7e8a155c2c5cabc52b14849feeb)
(k2 6 9 0x30d4a55ae4629acf7162678294eeb92c49910aa53ba85863dc5d98925d86799dd5e3dd56f5048abd8a589562e4b13146f20d4319))))
(k2 6 10 0xeb48c419861cde68d93d91bd41feebb1a969da36e9404314bb27a7aa36c3187192030b479d3430c32b5d2315ea834054b50d3b46e6f5b)))))))))
(br 85
(br 138
(k2 6 11 0xd71e26bc2c6bc246199288b8c3c616679c688a3e8dba43a4cea1a3e5f99671bf55388902589e2508cf3cd724255a192cd8c95317f1120d0b3cd433c662fb041b3cbf7398671a1e43dc230de701)
(br 103
(k2 6 11 0x6699ae18c9119288db35d2fb3dcf11e2cb0e98cbb48788cbfd8643df693a3e47e467bbd42e6865694a3ecbb6a98643deb01)
(br 145
(k2 6 10 0x6bbc4f7286ff4b4749578fbf4a758d2d25d57879e67b9f6f526e4ddfe8790bab97e1f6c932cbf538ff1fe74bb5253d5ae26ebf355ef09)
(br 152
(br 75
(k2 4 7 0x424fb2130b2ab1f232f757cf118642e870f)
(br 47
(k2 5 9 0xe78fbf4ff1ab1152c78a4f451e242ec67ac3c78c648ca231b)
(br 61
(br 97
(k2 4 5 0x23eacb5c93c04bf17ee7)
(br 177
(k2 5 8 0x11e836597e6722c33106bb093c2d06af90dce7a90f7e9923ee22768cb859cc54d4e3790653)
(k2 6 12 0x1e433c2ce7531aef32162e5e7970e68dbeca9a36e12228ca37a31d27a9f79310b46ea6405e63cdc243037a0ea67994c46ea65fb2663)))
(br 54
(k2 6 11 0x356a6fb88a867f98c3ee86659ea530df5b216830b96abcc479ae70ab64057ec31432fce629906658fba99537a9e79321684901879018f91f658bf8c90f2edea43)
(k2 4 7 0x5da9c7920c3cb341d5168f1fa6f176f5)))))
(br 82
(k2 6 10 0x21efd24b091af11216cb222e94f62243e02569c266a4a74d342e5e670bd46ac2e02929ee79927849fe8d93d40525356235b)
(br 75
(k2 6 9 0xa8c3c79d6c7a9db192b63560256dfb0b2f2799d3090674b572a6cf52d464a6ba59a809ab112166aa223edcf69)
(k2 6 10 0x5cc2d0f217511dae14948cba43861e7fbd48ca1f1b0cd325f64b5e619d3d7e8e15fc4451dfa5399301)))))))
(br 97
(br 75
(br 121
(k2 4 5 0x1132d5013f5425aae4aaabc27632f5)
(br 103
(k2 4 5 0x43deaff445fe759d30142ccb)
(br 58
(k2 5 7 0x315153d4318dc7eafc48c6e6490173a942c5fa96a3355216ed)
(k2 6 10 0x4050f1faed3a4f521ec3a226bbfc5a8f560931529018a95fc190fb48e31c70f47dd64653747d151627f96b0fa698c8ca3e8cd1d3742c85c8d150fd1fc7e9a212ffaf85a1b))))
(br 115
(k2 5 9 0x1ff13464eb2e55b4e94a928c58ac04808eae923efd)
(br 107
(k2 6 11 0x10b3248d529728b1929b1e6b53fe5a769c2798f35a90f42eb2304b546813c3e86425928f1fa87a16bf)
(br 59
(br 155
(k2 4 7 0x1134252349c425feeb4451b08350992f3)
(k2 6 12 0x1094e63f195554b263412334f4b4284af304b18ca22ff03f543238592375850abde64250164d5c295925d90657c9c57e4eab95ebf12d20dfe939da89a16b5))
(br 147
(k2 6 12 0x67a0c7b50a85323fd6a266be3f69a2d59e708e14e86f2d4c916a831e56a379013cd429bd747ea02989017589152c3c172a18099674964ae8f1d216af3142e93b51e471fa41afc239015a97eaf)
(k2 6 10 0x50a628a8755d8ff5894a8f08aad65a7f1d6bf0bf8a9d6af15552879a951e4e8f323d424d8cb5a9094b5231eb1b19f1357867916a10fe284b945a0c47b247fad480afcaf37))))))
(br 103
(br 101
(k2 4 10 0x78c3cf551e3287a62ff49489bdd0b44515)
(br 125
(k2 6 12 0x1014550b5da8e7b95e22c4d98d2e19d0c26d2e2ce9b2bca619ccc4de2b230ad5da2a3552e579ea204b926ca52b59a64846abd6a8314726d3739d726496af3162799d645a46a7)
(k2 6 12 0x20c749ee79a6c66a2c79bacbb172304b92d62a39d76232ad42e4a1e6b92edab0125a3ae0260bccb12ee3278a4e92a468f815d06b3aed1325e1ef5)))
(br 121
(br 92
(k2 4 6 0x11a8373a22334eaaf384a5)
(br 87
(k2 6 12 0x142cd0f56094a46b54e7182e1091b54eb4686f0fd072d48c37bec4589c88a02e712d789aa6352880b9cd570b1460916990cd4c98ab5)
(k2 6 15 0x334a50a539daa18d4a4d8fe8d11a6a9ec424f15293a7911711628d54081ed8ad5708c54c835d093d822cf66d5286348936c538d920714698d5aa70564f6a725d0164932b5)))
(br 115
(br 112
(k2 4 5 0x14efb4051b24675afc7ba0313)
(br 157
(k2 5 10 0x1370f47c80d8ce6bb2034348c7bc4c7b97675afc1cd770b143455534d8af4597efb)
(k2 6 9 0x3eec7313048cc8d1315a6a95e64962eb0bb468bb2fdd63c5925885f9eceb7dd7d014458a568af334b95f9924087dbf56231474a2a62aed4a75)))
(br 127
(br 49
(k2 6 9 0x315d660abcfb0fb6aa6ced32c21ed54c902bb246bb468af4b936789d617711424f535ccd7d94123596a5)
(br 61
(k2 6 9 0x1c2cb3ed8aa52d49198ad73545ab3429d4a6ab0470ae41cd421faf148cf543d4a1e2a76a86723c5712396b5d62bb)
(k2 6 12 0x91aec53916265766d2027f132a75d9ae65891a9d31458cb47871a84f1246fb57a947194e971965399a49d475dbac52a467598220ce132d8a4b8e36a8cb44d3626dae6f)))
(br 133
(k2 6 12 0xa6a6cbb588fc3f5333c562769d43aa945f97654dda991cc9b2d4c1226bf3ec8b1fae3588d71ee78b2d926f04ba6ce35f976d5176202e3579926585da65da57)
(br 157
(k2 4 6 0xed6a9625f8d55d8f13ed922fdc27b)
(k2 6 13 0x354993ad4d5392e3c5961fad55fc8c758a7919235f9134d90965bb4809d71109d44d4e33aae9b3dcd7978fd6592f2fd5375b8470889abce132c75bb646649bc3b56347)))))))))))))))))

end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 111 (by decide) [154] [134, 104, 124, 144] (by decide) OMA.W315FirstRed.r_bits111 OMA.W315FirstRed.b_bits111
      OMA.W315FirstRed.closed111 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4) h3 h15
