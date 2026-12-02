import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1`

Every 2-colouring of `{0, ..., 216}` with no red 3-term and no blue 15-term arithmetic
progression, with `108` red, the next red cell at `111` and all cells strictly between blue,
has two red cells `217 - 2d`, `217 - d`. Further cells are fixed: `134` blue, `104` blue, `124` blue, `144` red.  We add a red cell `217` and refute the resulting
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

def rootR111 : Nat := 0x2000000000000000001000000009000000000000000000000000000
def rootB111 : Nat := 0x4010006100000000000000000000000000

lemma r_bits111 : ∀ x : Fin 218, Bit rootR111 x.val → x.val = 108 ∨ x.val = 111 ∨ x.val = 217 ∨ x.val ∈ ([144] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits111 : ∀ x : Fin 218, Bit rootB111 x.val → (108 < x.val ∧ x.val < 111) ∨ x.val ∈ ([134, 104, 124] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

/- The tree is partitioned into blocks of terminal colourings.
The kernel checks each bit-parallel contradiction in a separate auxiliary lemma. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem closed111 : ClosedState 218 (rootR111, rootB111) :=
(br 118
(br 122
(br 130
(br 143
(k2 6 9 0xa3ad656ea667a770f0dab38da864099a63b5c51c55b044d68ecf819ae83162558b35b8b3618c32cd522cd9e46d2af3)
(br 161
(br 50
(k2 5 8 0x9b609970335cbf528d2508a14699a305328b176589423ad7e67a54a2a52a09628d956b3)
(br 85
(k2 5 8 0x5f9368d10f33d4cab9aec30d758987831ae5d8c6c1a7d5381afe9da66519e63ae4f41)
(k2 6 12 0x142d723497a2d3665a2e4f8eb6b96687a2c952cc9f2ec75b5c6b97679a1e4fb68cf56d23516ae10375ab64fcdcb3a09cc6784f5aaae13d572c59632d8221c935f84fcdcf34a68281)))
(br 155
(br 107
(k2 4 6 0x5fd3e30c8cbfbccc313591d4c4f98f27)
(k2 6 12 0x206304c779d9cab2b64fbfd2f43c2c98303b38c1758b39e529cea6c61a0c87afc59d3e41b2c81861a94cf29de6304a514a6d5ac99878609e59da38f340e5230e7ea1))
(br 167
(k2 5 10 0x1f44fa72cb2850f157398d91ba391b97a462961e46deeb309aa3afc27e46878c31ecb32ae36d7)
(k2 6 9 0x11748ceb3cc659aeff0c72ed4e56d662c5971b2cea654d7e2ad960eb93d4daebe8abb08b340cbf32cd76383857f52b5ca14b68ea8a669f8f32ce975b0a7a9dce3725)))))
(br 135
(br 141
(br 96
(k2 5 7 0x3a47d224ab6453d3ca5a5aa6cb3616b24d6a2566da54d17928774d65a5c4599f67aa1)
(k2 6 12 0x2a59aeb06366acc59a26b5166d711f44cd7bb9d6c32872329ea18a3d6cd75286da9aca28cf559c98be48cf644cd7bb9471af1759aec6b8933ceb656d66c7))
(br 99
(k2 6 10 0xaead57ca777bcc276ab95acca1c748a982559668310659a86c31361e426cef4117f776099e30551598569366313433a962b03)
(br 106
(br 89
(k2 5 11 0x18c9b2dcb8b1c0de4779539104dcb964a10b15ba942856eb3aae5fc4c44eca9aa5b1914ebb)
(k2 6 10 0xeb25cab2ec8d2545950c5da462ed4a67ab42ae464bafc2de265598630d1345820d56c13c99a58860c0d7ea1))
(br 127
(k2 6 11 0x899666f67176a70c13e8ef7920c4d986891766194e9517667ab44ad7667a462d606e91e6a79232ee5629ca59b8f33b8c34d95119ccd3048b2ee26a11235d986d7)
(br 85
(br 169
(k2 6 10 0x1d275ace50afd2b2065096e74a6c4d97f1f0eba396eb31157494259976918b395a9c75852a548b5d96a5ba5666986d7)
(br 147
(k2 3 2 0x2a343182f3)
(br 155
(k2 4 8 0x77a95825bcf475afc8d08da3b0ccf)
(br 190
(k2 5 9 0x4ecd7475e66bbae764f6464762f4313da1acf4b46450e83251e71f)
(k2 6 11 0x20660976ad92c81b0c9a91aeb14379dfccf077c0d7fa1b065d92659cec77a86ad9672314a918a518d3b2f8a5498a735d7647cd73a445a848a3048b27c60bbc52a54f33d)))))
(k2 6 9 0x5fb0467a94a917eb10a959ad49692d89b346bb0c3cc53c0d8222b035f99e33cbf2ddd70330ceb334cf256b514ec1408cf2fcc34ac3c8c703294e737))))))
(br 137
(br 121
(br 90
(k2 4 6 0x1412cd028bca49fc6c4acdc4d93f4ad42ff)
(k2 6 12 0x9199ead25c891235da9c4ba6c94acc609668311f252b34b8f24aa4626d1b2d23e91917255fe19f23596c248d5f2d28ca733d4130daa1fecf1fec38c92d57e362c4c12de6ea1))
(br 142
(k2 6 9 0xff32d02505fe91ad51b3545acdca09fe22e6e91a5c102595992d3e8b3247436a94f50ef222e6ebf)
(br 149
(k2 6 11 0x165232d52329fc65fe5ad043fe834546c5bcdc4ddab5916b5316aa0ca4659764656661d4e7ba6f23)
(br 93
(k2 6 11 0xec4f2c2b8c5cc6a2c8b9538955d232cd153fd422cd7e5aca4254a17f8ee778bf2d5666522e918b3cd5418cb54466e31b0bbbfc572fc7fad65a6a9272c2a1c5c5fb5487918ff33d238ca377f)
(k2 4 7 0x304cba5a46659fe9b95c8c97e5999ed526f1b)))))
(br 129
(br 145
(k2 6 9 0x74cdd376597e8d2a4529353cd3c3cd1d3c8cb3113dafcac958ab658cb9b8cb61b845bd56539666a99a4757eef)
(br 155
(br 95
(k2 4 6 0xf2798bdfc31e5c4d63529)
(k2 6 11 0x1e59151cf35315a294977d2e29cd0475cf465a361dc5f13652add3d608ad17d3b7bad42eeab52a2a8d0b56198e658791dd822df2e971878a9d729077aac4fadc7760a520f29b0ef2b6199aa1))
(k2 6 12 0x32c2a6ab98b0ac11434c63abf0bbc6d6a3282967aab13662b318560a62cf3ac2d63ed554d771dd82266ab8a88fc551a23f153052e2ad6605960c74835f94775d0423f473cd2ba083bd83413c97ea1)))
(br 132
(br 145
(br 154
(k2 5 8 0x98dc4bb3ccd741aba5f996a2983bcd0d4f13eae9aec4b0aa29e737)
(k2 6 12 0x505564dd6250c6575514ae942575969baad293f8a14b471988509fe8a4dd1a6155da09378cd0c98a56a78ff650a9d752a4f9ef27))
(br 140
(k2 6 11 0x79b54eb2fd96f363ac23cefaba8f3b69176aab47996293a566a92a2c576ab256cd17e5da7eb0a84b291b1b)
(br 150
(k2 5 8 0x4d942f3256ef32ceb12b4d9de7b9d73716e77a7698c5c51dd71f)
(br 85
(k2 5 8 0x8dbae8f374ac4de56f3256f70f3a0c9c8fafc1ae653a56d9b9d717)
(k2 6 11 0x3ac30c619cc60c6c61a966ea1282799947998646d3f37504953bd426f077cad4b24d3b32e6e75a5c3ccc39ba0c27ef3294bb5092e8d)))))
(br 127
(br 140
(k2 6 13 0x15b3ce8229e8f2b12b79b5c30e569b0c395aac9314195aecadb2c31de655976c1ceca8a6a44a7f1b0cb35e76a312b5d99a6b9374ad861766b2d4e935d9723)
(k2 6 8 0x2474f3cc96a472b246cb4546188b1169b156a98e91565cdc48d966b9234c55b5d8d7285e71729e6bad696296b5988a7af93135ce157d4f918a92632d5ce571b))
(k2 0 0 0x0)))))))
(br 116
(br 127
(br 137
(k2 6 14 0x48cbb13f5dc64594a54d5422f52ed70764a912216b8b20b4ce35cea26d0617ad73295ab516b5d2852d26d86678b56588b5d92d5949b5b94148c5bcde8b2b12f1d246e71654b5415da070f)
(br 149
(br 101
(k2 4 6 0x13eab22c95182c7232bb12a23556b5)
(br 77
(k2 5 8 0x9898267aed3314a60c2c60c0c2b6a94192a56c955ab0c25586ada665f)
(k2 6 10 0x35c46523ad8d79bb0c41ab45e8ee3b2acd714a7d1ae41aa58623246aad8e9512a22ca1119968693394a3e9529541aec2f5566398703)))
(br 155
(k2 5 7 0x15691a6260c0c5eb5c919aec313991a8aa5a76cb)
(k2 6 12 0x91a54bd6b92353abeb5051b5e46ab24655b2c6bcb45396ae70e22365f15723266836b90f2a51d5dc8c9326cab538a78184fa84b565cf448ce248d064a8bb538c3b385da0c9330eb62bcb52ed9719))))
(br 129
(br 135
(k2 4 8 0xab53bbc53adcb39da94bf31ccd)
(br 149
(k2 6 11 0x4bc5aa6c95989828ab9c5a92e59d7c98986bf2525368a8d92960d049d91589a12d0967370bad158626f516694f62d3bb093baf8a2d95615d61323)
(k2 6 11 0x15113666cc45ad1465b0c3ec24608bf4dc9bc8e125053689ab466aaccba785155737bb8ab439094d9439d85ab9c77c8cb296b37988cb4dd874726e237314dd6a4c64626ec373a7739)))
(br 133
(br 85
(br 81
(k2 4 7 0x19abf20c89284ad3bc4fa32cb)
(br 70
(k2 5 8 0xbf53c66cecb7212c119aa532cb6b0c38906659df1d)
(k2 6 12 0x4ae1ea0a0d25106e713e9b32ca9a66a0e053f4495b8c851988bf7392e233735f62a4e54d8798414b6d4ed4592a669f941959cf111ae28b2b17f093092b32e9e779658c830d1c30d3e625862323)))
(k2 6 12 0xef136e71df23879425499a659ce5798224cbd5f8a10a1a3a56bf17f7d1766597f23a2a328111f48cef50491d0d6a46a4a56c61977654963235e1e47dcf1b))
(br 138
(k2 0 0 0x0)
(br 132
(br 141
(k2 6 11 0xff359ba8273a84ef26c4d5655099a56c645395a7382ee829ed95430f1868d0c1214cd388c7778cd6593752855234ad11d9e92656a14a0d154e635352952aab)
(k2 6 12 0x14325e48e5640a3f450f739e8b6112ba29ce87c4c919962e32344e6a32d4a1439abdd1361cdc9d99695b1c8b93e45d66739de87a3e45ce67918c7bb5c4ac3c8beb47bcfc46a964650d763dd86ab))
(k2 6 11 0x1aea295b13113459973714a7313e6baad234ddae89942969cf1b16a559ce96c7c2a459c4c9b619965f95a60c7491c5d19))))))
(br 119
(br 140
(br 106
(k2 4 6 0x2d69b98a762be7e19a98d86270b)
(k2 6 11 0x2c58e939770f45c63a76669236b92331d33989e641d9d1f2bcd74c4a355c2d1302bd2aa12c4ad558499662ede6ab2050a42cf344e6a3cc7b44c8927ab38d858aea9533459ab43ed958f09))
(br 146
(br 133
(k2 6 13 0x1472842554aa697e40a3655aeccd176cb262bf5081adfd1160cb43ccbf35e5b7d17e22a6114b115591160d04222ab70a2abba9e66c3c988a5cc496306ee308eec9)
(k2 5 10 0x52d8e93c3ccd3dca144cbf2bec90ab87c544ee6e64937988cd5f94189a1f03))
(br 152
(br 155
(k2 3 6 0x1dedaccaaf0345527)
(br 175
(k2 4 10 0xc98ba76978c995a965f9470948d13)
(br 150
(k2 5 10 0x51c639e65fac2a3558a331efe12b4d6a92ba1c2d1b06585c5cb09ef13)
(k2 6 13 0x1430b3cc0d1723156b53cc1de1640e469fb2485c7481956599e69ea471b1ae5159242d7e91df455bdd1745491c4c5fa3709))))
(br 158
(br 68
(k2 6 10 0x48c87a0640d6665a2e7b94584cdc132c11e6cd5a9931b17f0956a225a96e10b09609118b8c187992ab)
(k2 6 10 0x18252c0c48e06bba7f1d2366ac4c9bbdd172ea2aca5abf4560a7e3054a164979a90f505670921265852ace064fd4d56d1729f238d91b44d09b092e3d96652c248dbdc79c3c65c0d561f4c9335aa95))
(k2 5 7 0xa5d150b48d13246f7079d1613370738489dc4d3703)))))
(br 107
(br 140
(br 127
(br 81
(k2 4 5 0x1134c4f3455068999653c8c97225523b93eb5)
(k2 6 11 0x9dcc44fc8d1325c5d517155d96264845c555a30d6a8b9022ad8e2473554984504f2658792d6624d52332f0248cc689a7e7713b44c974fc4fc8c9faa50a22e8927d6b3d))
(br 120
(k2 3 4 0xeb46cf345d13)
(br 99
(k2 5 10 0x2ae8ac2d272172347c55c6c51c5c8ac3c82c24a9)
(br 141
(k2 6 12 0xeb92a5b5127ec0a7cb6a857f82a2684d849ca6aa0a8e612a33d27a4f4af5d6dacad34598b9c165e9ba16415ee2cd23a7a1e5062765)
(k2 6 7 0x24e8bc16ca3c9770b2170f21285bdc5b62e8596584d8482b2cebbf9237b90989a7a1e440c4de737)))))
(br 146
(br 130
(br 80
(k2 5 10 0x9a9fb341656655aecc385a4e5b8fea512a61966751d6bf27ec9)
(k2 6 12 0xbb5d5021a5e2308b231d59534f2a5334c90655d9661e255638ab61875aad925f90a5ea542fcf1598f1a68369654a1369d9e685d84592c33f4aac43cd66368857599a71))
(br 133
(br 135
(k2 5 10 0x156eb454bb26cbf759063acda24c8352d4c8de0c8a94ac718ec3)
(k2 6 12 0xc70bf7592a284f649e2aab18e5052754d574b0c31b07b3ae96c91525d94b771353144d42176a1398ab3c906638eb6487931d7f2d))
(k2 5 10 0x4cc96bcc79d04eb55c450f226549f4a525454bce2225f0f75861c3e3643e2af11d67995b17)))
(br 152
(br 127
(br 74
(k2 6 15 0x78b8470a9b851547098c5451b3fad45a9c2710678da5a9b0a6cb5231a92d614ef0b29b2d2466985af6b699289a6e70abe385e226e13652be9bc548988999d17918b59b9e335)
(k2 6 10 0x2dde25ea9497324b52dce178a964566e136f152a469a96aad09f4dc2cb130d4a5a8da2ee6a30cee3256e27e2ea1))
(br 138
(k2 0 0 0x0)
(br 133
(k2 6 8 0x4d4b55969b27184a9d3d5723246c95ad96462873652f2248f0e48efab9c6c5592ab281de9a4ca556a2558f2d)
(k2 5 11 0x143359b965b087baaea709246f12131f1e31d31c2cb234de1278c6c4d66e26a9591a5b17))))
(br 158
(br 137
(k2 6 13 0x11b152b2bc454bfd850b350a942a48b3dde2328b77f94a891423dcff448a11dad47b9427f953351239baa61fd235daa585246e117777152a51875b7f93b1ff23788e188854bfe1e46e1295)
(k2 6 16 0x10f2b6c1ae6a98b7a6952ff56c9b2acb6ace1e75a3e8e8e17985abce232b0e18895a50a3af725614f2b55a6e28e8fc6cff4dc50657854aa6b09))
(k2 4 10 0x24685c4e164b94aa7a6e8dbfd174551f2eb09)))))
(br 101
(br 140
(br 127
(k2 6 10 0xad99e75ab491c1434c549cb34953dd5a12ac9448ab215628ab0a20e6a27669324b15acc48b85dc8c7b3aca74f8b2a55752d65630caf262ad2ec9b23516424bb27d02a1)
(k2 6 13 0x9546ca3c5c9f5591b59c14416371f3ac8b90530aeb15b358489aa0b098d935414f33723684bdd1509ac266f1322e42562c70ad6393e28e9f29b170f2c755c2c85a6270a4e91a3e8d9d65aa26f1))
(br 146
(br 133
(k2 6 10 0x14113f152955b4a8a59689fc0aac8ba065f8ee64d148bc6c0b32b2b556c714a0f289296b651e9b05)
(k2 6 11 0x1e4eb0f33165d1364c0d113c4528550f2c92c475aed2a3acc93e8bb50c14619d670a4e9d9e28da2688cac24eeb0c2a98e159c6c41c7cf782a2b47))
(br 143
(k2 5 9 0x4acf127281cf49ba6285d1e065996a5f903a09ee8590b78ab426e78cc51b2133d4a902c9)
(br 74
(k2 5 10 0x78a866b5fec23c566ad27b2b1febb177792848d9922eca5b253d54456d5cafcadff31)
(k2 6 11 0x4dd3d0bb91a6f612c3233c5033dd5a8b0a122d439ea248d9e250a6c7f385fe8491d81a2f312047b8f756a06b3)))))
(br 158
(k2 6 13 0x45d0f17695d4cc34ed2987894c24ae4a606183036ac4d311d681c7c81c9440cb395a3b110b88c3649065ae3a8b0d53c59241afe7b2769b16691cae26f7)
(br 140
(br 133
(br 99
(k2 4 5 0x66a8d925e93358b84ada87092b723)
(br 106
(k2 5 9 0x519ec972268b11a3d9b445986255572b095a69dc66a271512a89a0517)
(k2 6 11 0x712844ab34a9116ad2c57d95977614a88b5688722c6d50a2e3355240984648833252a5d95aa31d699895ab4bd12b437095e12f2b51d8659626f1)))
(k2 6 11 0x14d5bd7d55895a46d5b28d59b88996661b54599d689cde6a255651aa4aa14bd0a14aa046acdec30918648dd64257648e8f05059c8d4384b1c3ae2a61a26f1))
(k2 6 13 0x2570314542d9221650b26a695a046abdd0f117355234a49bbdd0bb0ab40ef0ba2a4a87bc45691d0a19f8952f6870b4ede25c49b4a8ee789eec912785aec7ba172b4745dc5c56acdaa4ee0731))))))))
(br 122
(br 112
(br 86
(br 127
(br 69
(k2 6 11 0x14aa57d91291aec1660e7d88d3ee46cb1964197641d1a4b9ad967dd949728962789066a9f43c5967d92e55cc4355068992eb735c294b148c937d8972c4eea9956c1)
(br 79
(k2 5 11 0x1413060e9da36fb2765f53b60ad4d51f6b91570f2fa4c61e9d982cb1e6b7)
(k2 6 11 0x19689469aa5b88d5caa440d3651ad44d9529715e81a5a7ba0c3597665c5c25cb5609722bd06518f12368d11aaf20d96950f74aa36ab)))
(br 129
(br 85
(k2 5 8 0x65966672dca8b3c46a32f746c8b13e08b5529cc653a2cf721c38a5c93b59411b54ac1)
(k2 6 11 0x304cf30572a9a8a1ce4648cb97da5222d196aa0c8cafa1834133ca75c8cb2e66e505aa970fb67a468d9aa8d11b608aa33d72b5))
(br 137
(br 92
(k2 5 11 0x1acbb91ace8f9f6871965da467d9bc37cec2d576469aaf333cb7)
(br 106
(k2 5 6 0x16ef12cc8b78aec2ee4667a3479c3ca0a4d66918b351a0ebf)
(k2 6 12 0xb699ebbcb425a7faac8c45bec7105dade769190e50496889a0aed598b88945d16438b349d4cef5944ed1691a358a21d96f10b6afd6e959e71b1e22fd5337)))
(br 123
(k2 4 8 0x30694a3646656b694efb2ad17)
(br 131
(k2 5 13 0x19665a2cc12bd1ba28b38ec8c65a7c91b3c8da4c9b2468ba8c22c8791926fb)
(br 149
(k2 3 4 0x50d7697c3d23)
(br 135
(k2 6 11 0x4aafe8660a3eef35d1b2ad7e46d5277aec5da0c77a4c27a6c27c73a19317896f3c646295235c89348e3648ee6cb0a752ad69a89f6794332e5efb060a4eab779f653a6e2edaa156c15a96ef3)
(k2 5 8 0x4d5573b67db49dbcc8d89f2f26aa72769314f2313e609565991741))))))))
(br 142
(br 137
(br 90
(k2 5 10 0x2eca911ab91727754c5ccdc4c972b306959ca4779671b40c25d8a5c94e5f93b1ed4681)
(br 120
(k2 5 6 0x59aa96eb92346aaa426c936aacc1fef23891299)
(k2 6 10 0x53ae45d51a428c163a529712d4bcdc2ed36538973e8cb26d3229d8a0ba835b95554c3c468bb4cc93a18b22e5725bd0cb12a4aa91d0a24d6607149ac459a6481234a93e89b29cb32358abf)))
(br 129
(br 148
(k2 2 1 0x2ad4b)
(br 60
(k2 6 9 0xd51acd55c966ab2468d0b9a19ae838b12ac9998c3c87966c51ae598c753c142aefa6798a28c9f5ca36b5)
(k2 6 10 0x554355574122a83a344beab0548c3060a515046d414656055645523469348dad4608c12d6822ab3d4ae461ae4d9974359c2d55731878c9a6e0a63)))
(br 138
(k2 4 9 0x24723304794ee86304795daa648d8650de70f)
(br 131
(k2 5 10 0xcb65a46a3c6c9b0cb91d4c8d996b319e659268bd2c5b5518da97430b35acaca3)
(k2 6 13 0x286c1a8a729fc6d27236a799e989312634308da1b3d970f032ca7a3a2e1f231968da47334ac53936f30bfb7a6279bbc61a46f7)))))
(br 150
(br 135
(br 173
(k2 6 8 0x15954d554c482d3d7d98ade646ae566da57c41a8cecaed1ca9a468bb7846d458e4c9aa1337dababb41)
(br 168
(k2 5 8 0x2377719ed54c49352a6cab22697638b508d9e596a54f8a55d87d07dc2a62a517516c1)
(k2 6 10 0x155565825564648ebb47196cf4c45cd43a3d5c2259f894d54a61461ae4895de822af43506461fe91dc6aa3ec54edb7713bb6aaf932ab23506b255d55566636f)))
(br 137
(br 121
(k2 3 5 0x8d9febb30cd512ec7)
(br 93
(k2 6 12 0x2ceeab9234713549311a52a6c52b1452b045cad416566295164dac42cdaac4aa41b51235566548821b4e299)
(k2 6 14 0x136ff48c1ab291f5594d6aa59a0c4dd54a53141d5fd06368b24ad1a2113650d294d5078d0ce4ad077106aaa4b941878cad4a3d1552cd354192c4d5434a6aa3553675)))
(k2 6 13 0x4bd350d73890645d969b973511c55f1ae65dc56d17cb98dbfc97accef3dc24acba39069b87ba3665a7e860e2b1224c11fe22df68d8c544a46a51567fad5ae45d770506ba6d66a39f67ba5679a331f)))
(br 158
(br 70
(br 79
(k2 4 6 0x4550740c9dbecf345d41)
(k2 6 11 0x4a4a9c8d67057b2cce2d53619cab3ed172b0be918ab7ba72555395797261c1d173fca5458af2068b3fc81bde8e556a28322e8d848e2a36a2d174ed51899debb0b95d986f3))
(br 62
(k2 6 10 0x11345d071aa7fa5c4c9fe94a0c5faab37079918ffbeaaa4f92979a76fb032c6e2ea98a5c6cfb9d89546d5391903949feb51525a98aff12c5da9889aed076552b4e6460cb7fe568e5d652f1)
(br 54
(k2 6 11 0xab4dc7da36fb609562972229572790f2511917db14304fb5292e5f8a56293341172f1182c32e4c12e947928f217525304d75282ea54e2228a559552113b294a654e532b5)
(br 46
(k2 6 10 0x52ad4b25c8a5629e4710c57796660a2435cb35a94a990505232c9e54a789328b0973cb541566512e3d919419b86099e657d8619cc59c6ccf2acff182b95a8cb2e5e295)
(k2 5 10 0x997f8de799aa950abad1ab9512a4517d1a42a388f2d6ad4988556aa4b350657d8ab4496aa5)))))
(br 70
(br 182
(br 76
(k2 5 7 0x1c5793c43898aff0e24b04b38957590e24a97489)
(br 156
(k2 6 11 0x9b1fea92054340d553ecf37f94f2a4cfb5881a1ae42556a9da4c24e7697b145a90f41d155c86da0d644a543092a1d0559092a92057226cc2a5)
(br 66
(k2 6 16 0x9f29d8a5d996559362d57e56652710f338976b118a8b97f915e45a9465f96431d3653a942c94aa927619ca0aa30f4ccc3d8894dd50643f3a30cea266ff5d8a531de6b9)
(br 26
(k2 4 9 0x33c539761e79aab75124b12a4a5)
(k2 6 11 0x1893c4fb41576626562e48f9f67187d6479a1f511072ed2b3ccbaced044ac7127f12798a0bceea2ec9345063b3a61654b92d4e35514fba8b97d9625c98a829c6b26246d2492fb2aa25d6abb1)))))
(br 170
(k2 6 8 0x1235aa525c9c4a9838a0e523fc8322aa0bcd722c97299dd499cfe468513f10a91d05455cb54a094e2bd965f9e699)
(k2 5 9 0x13b08b59541899f6a2aec50e2a3feb6b8919b2945a8bccacaaf435951f9da4e9baa30f)))
(br 174
(br 62
(br 96
(k2 5 8 0x2d6a7130eea9c0cfb4aa3240a467d89745bfc5fb544b97ec7)
(br 123
(k2 4 7 0xb762ce4a92c4b530c61b5cbf)
(br 168
(k2 5 8 0x22f5b5dc7b0f30f25eb643eee2a56aa51378298a7da244ed5987a2f31)
(k2 6 13 0x5bc99c8cb31337fcc499e5c91a67795947fd1c78aab1508aafde262883528a54ba2c2cacd8f25355626197e628a54492a5a882d55324bc63cccabcec91bfd3145497d56ea79))))
(br 96
(k2 6 10 0x55d05565ccdd1316b232fc48d374be06fb09b5a956ff13b5ac5c4da6e40d3e2d5fe3fd2610b0355c64419aa7fa06ff3ed8d5fd714f8bf2ccea3fca54dca9a6e791cdae3fd7705)
(br 123
(k2 5 8 0x5c98afb5c96ab5c0d725a9ae7d9e45c98aa528f17136ff2726199f13)
(br 87
(k2 4 9 0x2e5533fd3750c91cacef3cc9bc5d15)
(k2 6 8 0x232a0a2ab9172a521ed55c8d56296a35532790b36a98a5a8c52e54b6510254d6a2d4c57f916214a0a5489a46b5295726a92ad56a42d556593fcaca82b9204f375)))))
(k2 0 0 0x0)))))))
(br 106
(br 142
(br 95
(br 76
(k2 6 9 0xef2042cd5697d3c16a4d058da0e89a062ad8723081c89862b6462028b16814a79de2b4e23113d3e98a80af218e62f7)
(k2 6 11 0x38cb3304b76096261a6caf172ab16e55a9c91a8c4db14398609cc39c9ca3429074c5ee62a4c4b88b24d4eab946ad))
(br 120
(k2 6 11 0x2cc2ce027fa9430d5214ac3a196f13089aa566ef0da3485b9b5522ece23ea9c202a530d6681339ee599de3b906678bb538fa99113164ef5985933cbb4dac42ec9389a021c50144d6ead)
(br 85
(k2 6 12 0x91bbd724193659123a7a7a3bc3cae44ca9e1e95acc2cc045493252acc77ac4cf38c59ab61f310c725e068da2e6b06b81bdc4c9434d8a75895305)
(br 130
(k2 5 9 0x136aeb15559baa44cacc1b55262a9c29c9b54a1426566265061acb35398a40b049b94eb1)
(br 135
(br 60
(k2 5 7 0x2b62677accbb116b114a2669e39a4c59a7c3f87f20d3e27ce2b9)
(k2 6 11 0x2ed444f932c11312889f174528b286b59772d0996091696c4c52d54a738cb94b4b3588292c68297054c1cef4185d9b85d899626f14a4c8a75889729572650b3758c1a5a5a265764b47b1952e41))
(k2 5 10 0x40e4681a0cbfc1c81bbc7fa9c4ee46679e6b925691cdc81bdc98c5d01))))))
(br 102
(br 159
(br 130
(k2 6 13 0x9f2cc27d5f014645f5989ba1855938f338a8432832a84b37993e368b34dceaa908b5093675a0c15241a85865198e5ba3457a643ad3e1064fa85662ce02a7142bf)
(br 95
(k2 3 4 0x2b50148c91c4d07)
(k2 6 9 0x14344c46a27552ce6aaa92e80907190899feb92a6aa6508fc65725693648d666f11750d1f4ba322362683cb47f93789a2cf33ae2e47e82599465788353c4e468d8ff33d3b48d178ca02a1)))
(br 148
(k2 6 14 0x166ab44c81b3c97206bf2c2b2e1d425f93781903cca5b23103a0a5b1f27aa2c5c89c6c2c499aa91a2ce5a2366b090a1968c32ce4620d7e48d5a30d2395c1c7993218ef32cc8dce5420caa11655305)
(br 137
(k2 6 9 0x8b82ebce5aa120eff19f19166bf0bf4a91650cbf2e51a2fd660d695abd4122e4ca2d8657598fe6797e2bd4e512822348357a5aca8d54323)
(br 49
(k2 6 10 0x59c3cca558b3878b946c5c4252f41053c3d2f2f3fc5996253c14838ad59afc555c6989de83957958b7c3d0738e8723)
(br 38
(br 170
(k2 5 9 0x14187a128c957234bc4652eff24687a3220e1225dff351625994f050569c48591972bf)
(k2 6 10 0xf384cb5412125fc8c9ac6481aac4b6b2be92db5c3c87a4643e5a8c899a09fe830518c88ba0a4a5067a504cb8117e5896b4db0305))
(k2 6 10 0x45d0f20e87cb44b66259afd411179aa8b193fc4d9670525e4bd1b878bfa98b9a0a65728d1669721f2d464af41e461069f7f83aaa4652360b55))))))
(br 150
(br 127
(k2 6 10 0x2ec9b46c7759ca884fb0d362e58b072573728c4d89b28656f31734ae328790f91a0ae309adbe9e99a7a18b3dc89ee18b895857d4d6464d6ab13)
(br 130
(br 161
(k2 6 11 0x161c6ac2c4afb832c3571e775307711e6b8d1450ac24fa8a4ae641b5762c383b584c9b4f22ed741677927eb61652a928992094341)
(k2 6 9 0x4ddd6eba89c63ace3d29514f91b3aebf470c520e0e1e64a0bb1f4aaec2ce8ea09517194f91a770f26ef3))
(br 135
(br 145
(k2 6 11 0x13dabab662aba5b94377d045d46fae95dabe24a1a629dab75f4d453d42ad8b7988a7a87129ad643beeb55)
(k2 6 14 0x4bd7157c3ae872fc5a26bbd0497d64acd4c2cde73b1d64fcd489a3e779c697e9ca8a8297e449893da98e3b59839b93d546362b6ef9dc5d4f))
(br 137
(k2 6 10 0x322ac95a2eec34f171509745285093d412ecbb174ac8c846a32a12ebccaba56f7166315762de862b4a1a571a2ccc59584a51ab72b307aa841aaf5519c754ad4245de723)
(br 123
(k2 3 6 0x95c8d072ad1b4bd17)
(k2 6 12 0x95a868cbcd350e38fca41e632c652e38d069ba3f1705bb8e8679a2e59c8c39a46b5a96a1a76bf11751d8659a56284b961d0cafb143faccafaa419d77972878928eef918c30c3a395a5dc5dd707))))))
(br 158
(br 70
(br 82
(k2 5 7 0x43d01246855d42dcb942a8442aac2dc3d50d0430cc23e98b37)
(br 40
(k2 5 13 0x21c8b618ee4f95627c7722d5e22d9ea126454aec9b1065da0250afc48d3e3b8f2c5)
(k2 6 11 0xc2c32fd42252c5ba90a8b1429f13e508bf27c6a818ee991464c8c557bbc2857e5da545c4e23ad7150ae40e542a9)))
(br 62
(br 120
(k2 3 4 0x89ca4c33157d)
(k2 6 12 0x5b97ecab12afc5cff1039baab290c11fd2730d423144bade0622c83aed7f23050d1d824edfea984cdf459a945ba862e594ffaaafb5b50d4752d4f2eb5f2bf952eb5d2eb650a72fefacad56470f))
(br 46
(br 80
(k2 5 10 0x2530345d0ab71c445d6e38a7c9f98667a2c45d164fb1422d8a504c560a02389e495)
(k2 6 10 0x9194b034dc22ef341e4648e6e97079349621625f582b30f2b93150a2c52a5c9828527cb12ac5ca94418c1294b13cd6679a0c3cf1))
(k2 6 13 0x1e22a95659894cf304ca17e55c6a644a87a2aac4ba9e22aaa423e654ba954511748d562cd0628283144651bc53966ab1de2a9e61e45c91b044ca46514a57e30cff4a5e285))))
(br 86
(br 174
(br 145
(k2 6 13 0x312b7975b2c4d872e435c2866a98a0e14f25d59e2acb333c3ca3935a7ac2aaa6f030f289bdc2de265f92eaf2825049aa82793f83c9febe2fe4e5b98a564e309)
(k2 6 9 0x5cc24b979a0289cdd2f2eab338e5e45a8479c392f504eb848cf12abb22c3cae5e70f117adaee98afc5d62e579eef11137892e67a6eff))
(br 198
(br 127
(k2 6 9 0xc0d14c50f5624cd54b2d54a234e4453e6b790c72ecc5a2e244bdc4a2955509e361246266aa3e92e31d425571739)
(br 149
(k2 6 11 0x33d4533eea94a865967256494959a3dd543aac8c48ecb3b29eacaaa67a8a94cbcb294255a46f32cb25)
(k2 6 11 0x93a2eeb22e67cd475ddc9aa5eb321ea54fc33e6e8988b5bc4cf740e4648de2247618b9232b2aacd51f167515d61f83247070458fb5562e46978ab48d0f79839bce3e3ad8aa7)))
(br 190
(br 162
(k2 6 13 0xa3194655f2aeae9b9e2ccc5c3ae062ce2683d049a8f15b89e25de73b226a727627a7e53957799095d8f3a0884c650341eab232aa80cbc5551991a6e48d2e509e2ff)
(br 42
(k2 6 10 0x1670f09b67a82f310f33de6b893c9aae335546ae1666fa096ebac5c7999ea715ba0ac2ac96579c8c9899eff)
(k2 6 9 0x5c66b1b10f9ad448dbfca8d048dc9453a83093dc2627d28941308712e84f84b2f2832325e91cfeaa8b891a3355505334edff75)))
(br 162
(br 148
(k2 5 10 0xb751cad425397f2366c56d2b91a5c46a464b93248d434122684d2c59aac91a2ef1)
(k2 6 12 0xa093f9aa8f173feae9f9fe95a06d4b36a3c8c46a82f308d91a0e48d7e788f180aeca3a3697a328195b7fd54a0a6e33c45bcc99919237897e5862f13))
(br 170
(k2 6 10 0x54571505092c43aae479a087579a6b3533cf30f279d04ff288ff146e23c4bf4c9b41323cafc84aacf136ca43cccf2dd5336965978799b52fa09291b4751e457a643d9189f22dfe25)
(br 154
(k2 6 8 0x5533d2938a84549b632bf9e61b61e247a52329188eae464a17f9e45f84f29cb92a9fe8d06d2d972155512bef21b4822ec7b41)
(k2 6 9 0x11391d6531263531561e3ce3281a7f2f0f1919b444d664fe462ce0683d0448e0e48d3789ca41ae82ff)))))))
(br 174
(br 62
(br 130
(k2 4 6 0xb1316865dc8c589327925c58baca1)
(br 145
(k2 5 9 0x22e93aec4c92a50afc93b043dc4cbf609627ba1eef041c4d42beaaa58adcc48754caaa78ab2c5)
(k2 6 10 0x5542fb2f45e6ea130717a8aa63ce7614b17c393b45eea16679654635665f0f1d689bc4988c57892eff)))
(br 130
(k2 5 9 0x2869b2bceb6296e33aa46091657aec608c15d8bb10a544a97e255763060238a64306869398a79)
(br 120
(k2 3 4 0x116a53dc87b14a9)
(br 160
(k2 5 8 0xab60902650b2953144121e2ecb255a94aac24818797e558bf608bb44c52314f2b9)
(k2 6 9 0x45cc8a5ebf12e4acab3c8bb5f87928c8c424629e43ce2451273755c7230f1e684c8c84c3d0144cff9a90f97b2b55)))))
(br 162
(k2 5 10 0x14191a057263bcc78dc4bf1439195678a32bb17679aa480a842fca120f7991a5e16ea17f95355)
(br 186
(k2 4 6 0x91bcd3f55d5723a09032870f97d5455)
(br 170
(k2 5 10 0x27ea129497ae54127de6282a17f89fb5abeac92fa987327d332652f9aa140d6b92fd0a44d4323)
(k2 6 13 0x15450ae25cbcd0f2fcbb297794285da16c219e9b29cbf2a4a12a94356f1a15480a86cb3525f591429aa828ca1f51))))))))))
(br 130
(br 102
(br 159
(br 88
(k2 5 7 0x45a6c92acd472bed721454a645090a1e6a19283b4c92e9f)
(k2 6 11 0xf34c9664fa04409367d8b759c6c4f966e331c5796eff20e3bce5553cd1f45dc627e362728dd5525236b32489caa48d63b0c204b3509fe5398ecf))
(br 148
(k2 6 10 0xb55886a3e98b61236a91748501896361459529906196e81a67222e8ab2dec242904aa86714453c6e7220c6a585393fdae1d73748d5b47c639668f97de6a1)
(br 49
(k2 6 11 0x1d65baa454aac8d1d6c515662a5c8da64132cb75a66b1071a1858d0d962c6321f75553c8c599f646936cf1863993e6399e33d0230dff07)
(br 170
(k2 6 11 0x2ad5e27d865b95299055aa4b710a048d932510714ca34759864cb14a10655396609945a6c59c9d1926b3ab1)
(k2 6 10 0x5a9675b2250f20d393cd2e25cb7ad9322144dac6291b5984cac4c5268a9136a2eb13258a3262c8c618c327c852d4995ac9a7fc1c1029b2684d53942cf)))))
(br 142
(br 155
(br 84
(k2 5 7 0xfac350cbf246a1b2c3ea9c429365f933551fec5)
(k2 6 10 0x10a5aa7c5ac3d3b2dd3e3ab0426cc14f94e65a942dd1b4fb140f2b5234b72653e2054a6d0c55b8fa30cd732c61b154a3151a2863e91a7158a2c93927528c1b696e5898ac7))
(br 161
(br 128
(k2 4 8 0x11738cf341c9dc6c60cb55d1331cd6557)
(k2 6 14 0x40c2ad5281afc8938cb3106d71c6c533c33e1eab54cf14d96641838b5c83b78b333e527182f8e28516eb55f8b71029497c4d27ca520d8b6d15687a5e719d651e362ae4e2ad8533e2e38e46cb))
(br 98
(k2 5 7 0x1550723640dfe3fd3e54bfc7338d862dd1bbb8c12dd8f4f)
(k2 6 10 0x1e73f51c71ccd4a67ac4a546c6d232d56e9fadd5529582183512dce293d3c0cb52a34b7a79364cd4f2ce4f6717e17c83a794f5393653d2365aa415561cfd4b4b4afce636b3a4707))))
(br 150
(br 70
(br 76
(k2 5 12 0x5fa6cbf5b52a3b96eb114279936c32c245b2c5da7c4a956b50e6c5202a9)
(k2 6 12 0x294c72dcbb508a14480c576a14a989ce8c4aedc65a974ac89f5658a6268a5c6ea406a27114347d8663861a560216ea12545bb14a5142f34f89533c9b4045bb14922857761))
(br 62
(br 168
(k2 6 12 0x28f07589596196f250c71dd95afa8f1b92925518cac96a631c4906a942c5d630ca3839c424abb5296a295522dce2351422cd4a5d)
(br 161
(k2 5 8 0x16278901a2de44bf065fe46a9e2480e64514ba38dc491d5dae5c57630de6c195780865acccb61)
(k2 6 10 0x30e9eb716f4b26c52aa5755c414ac5b0e5c2df135926f4515b92a0ea7ae24c859c96ba9b86294b0127cd723675adc9bbcec35f)))
(br 98
(k2 5 8 0x65b0440a6eeb60aea38adcb0934990c4aa4eaba94a12532c3)
(br 82
(br 46
(k2 5 8 0x182d711269225662ccc14a9fc494c751182cb106b7166a1)
(br 38
(k2 6 13 0x35c59b0d51179a18c4c049f2eec25d579a098660bcc892ecb0dfc44d048fc3c6096701b6892db479d8589ac8929a4b1081638834ab06a29b2c23f8492653735)
(br 54
(k2 6 11 0x30d36950c34da84af2ccb5286cf0cab70ca54a6acb19e26c7f618cb5496e490a120e6a5b8255ae2cb2d912d4810b29f0734fa8536c1)
(k2 6 8 0x30c9b2cd7626d8e2ed521367961c9463a4a5db5c30e4acb083658ee73678597db22950f24a9029f4d96ec1))))
(br 84
(k2 4 4 0x712c5324a95992a6a6d)
(br 88
(k2 5 10 0xb094792b0ac49614c9344ddfe40b053630497388fe95)
(k2 6 11 0x9a9b4c8712eb047f3056d156994d8ba1665d26ebe27cc32acda1b46915699204205665d15640a56861865d26c61934e2b5038b0d822ecfe7513f2ed3eb7)))))))
(br 174
(br 62
(br 82
(k2 5 7 0x15ba896ec7081b1ceec315163d4c4cd8691bc47d899b0d5b9b8fb48d96ff)
(k2 6 10 0x50966bb152792ee46c19233d9231e52e54c7759b0c5dbac1c6bb2653e9796a13e996295561adc91865bacbf318f627d23aa8f11349959878acc8526576144b30f4f2b1))
(br 82
(br 120
(k2 2 1 0x3dcc3)
(br 127
(k2 4 8 0x35cfb32c60d6c6bbcccb3eda9adb2ea3a6737)
(k2 6 10 0x1a4fb33cab4d88230f222acc350cdc2a5578b8ba463d9329793e0fe4134d844de82979944bd9e814d99e5095e6b96649c9b2a59629d76628412858753)))
(br 98
(k2 4 5 0x24de289166751129f1e2a924e81)
(br 90
(k2 6 12 0x134b599e4f9aef709aaf04d886d6c12eeab4dd823070a3055e4ba46224956798c2052357e04618c1265562ad9e2cdc6409e4559c6bb)
(k2 6 11 0x3045492ac31825ba7c3fd3760a6440b04bb2245d112992550aab0f32ad8225477619d438d7661a84509022e912348eacf)))))
(br 70
(br 76
(k2 4 7 0x30d8a4fbac2ad3e89202759ec971630717ea9)
(br 66
(k2 5 9 0xc781936b520ca7186a902953f3f61903294ab29d9ea1142809525aaec50956bf176b1)
(br 56
(k2 5 8 0x9f56602879e6b516a3153eaa92a6d13f2bcdaa12beb113e50a528796375)
(k2 6 10 0x316ea5d46d528bb4a857976ac9b5451559d509742c4a1abc28492b72d41ab1c4a885e61d73b41d2a49508522694f3f14347c933511f4a885763160361))))
(k2 0 0 0x0))))))
(br 121
(br 142
(br 135
(br 60
(k2 5 7 0x16f59d76b95998f1326f3138c55e76ef4ba6e6e899de2e5666395d22b6b22b59545c743)
(br 88
(k2 5 9 0x2268d4dcef11ae318eb32aaa0ae431d1a5d9945995a5daac26ce2b5)
(k2 6 11 0x15550d414b51b1c7232966f2d463ced36639725995631d062cd1b53943778ab30dc64f09e8d8b290582719559ecdc44d66a1a6e31dde305c659c25d8e55d0d3119f375691b4f4bbd445ab05725d)))
(br 90
(k2 6 12 0xaf35d1326ce3618ff45d768a92d80cfc4057689ddc5dc8c408539377f4f881259435c89b59a4ec1206cf)
(k2 6 11 0x60a57374bc9b9593755a46555517189b4acab6bbfcaa9ff1b2024de5b17247150ab95a87032ae38c53a04c72cc59b0cb933d2f13)))
(br 148
(br 125
(k2 5 8 0x14ac79398e4b97291c4cd713744ea2a1a6a7fb3c5b67f15)
(br 145
(k2 6 9 0x1165da348d89a368a9fe81ab45dcf4d70b92a4ab172b14b8ad2acb538d320d6974692708d45d0ca93bd42cd)
(br 150
(k2 5 8 0x2e82eace269715b55e2663b2313226ef2ea842ebfc599029fad445eb673)
(k2 6 12 0x22f414545552ba08cd2d6869ec0ca0a2e54c4c528b97798f5b186eb84831cbb099f99e8f8cd30ca5819035a8eb33e2737))))
(br 154
(br 70
(br 97
(k2 5 6 0x33d0f31e26a156d368fa5c89a5b3f27e5c93750b8ceb)
(k2 6 15 0xad2c2d0a732f59450dc572c497156b3ca924c4a9429925aa514aab226295f6a1a3e2553229d5277899718a54d9391c4855c896cfc28a952328d42bb))
(br 158
(k2 5 9 0x2846d2ccbb30d429530499b2986304c31e8a1c4a944c9a44d142cd)
(br 82
(k2 5 8 0xad4b582579664cd8f2f25a5d98e7b0c12b5fe8d8ad285724b58e9f21e2865ac3)
(k2 6 9 0x13961a8442df4b913f410a15059a60d741c59a5c9427513e6195695050d859a549832d0da9696625576619b54226a1ebb285414bc9f35d5a1238d8fb7fabc832ad9a99))))
(br 160
(br 70
(br 102
(k2 4 6 0x26d0a2e962b92278927ea104aabcff4494299)
(k2 6 11 0x4657d2555a5caec5dcf5c69e8bb5094e5c95ab127e61972b51de61871aee265cadc424eb5d92e084a125d7245e7f6d12312b5b5d91fa29ff2d083117154fefa4feda22695ab65ac7))
(br 64
(k2 4 8 0x3046d2c450cfcaf26cc32dd325ca4acd)
(br 76
(k2 6 10 0x176fb1deab156b11f6b31c71340d12599036bad43fcb52ad9ab71de2b5c65996a9b9fe5ba842dcb5b6abe38e861fd56c30525a85d0509752ae313436aae7a2565ac1)
(br 102
(k2 4 5 0x10aa11d43490b7962525)
(k2 6 15 0x3bd562fb791d5820ea594b96e2dd8e2acfb25cc72dc55aee3218e795c83f9d4852dd42ad0be3a87939a5ca30f29f18e6924c60a54b92855a42974b5038cb2c130d2a3c85d509733d)))))
(br 172
(br 82
(k2 6 11 0x87cdd233ec97cbd4363a878921f513c92faa92b31d1550ab46245ca6e79aeaaa6d0ad21e9bcec36cbd436d0209829b9435d5851b36afab51479b9319da3e898c75462e31d898490f559f72d)
(br 150
(k2 4 7 0x21f5f21f5144e268b8fa91a1e5aadc5aa46a9)
(k2 6 12 0xbb0c787a6e791c63ec3d3c9444dd4224743879e4a1be923558a1aa2795f5f6ad2276d08abed4287b3443e4666a267d90f97adb550c1334fa50adab5)))
(br 145
(k2 5 8 0x38c8d49e265ba36236061f5df3d182c2a6e8199e5cab4569f65596a46942cd)
(br 163
(k2 5 10 0x15b539de7191b92a6f0f12a879deb52b542328ba3a9564b92a5a91b19)
(k2 6 9 0x8d4fc46a6ea55b45d0fa52ab45691a931f687b3440d139b8ef4dd132ce1e14281a1ead2d632bed9d792854b4dd51469512bb6b2953d2a33f56df73b))))))))
(br 127
(br 142
(br 85
(k2 6 10 0xcbaa86b53d3c2395535cf567193a099e91cac4aed7371c632e9e60a5622d9ee922a91b5c57d524f66a4f6fe22d9f31)
(br 90
(k2 6 12 0x1370609dd363056e4088162c0d0728cb12ddae41c9fa96ce2dca5bb8afb5c99918bb13252b2e6262aa426d86264c346d9531901168c3288995d8c32651bc1a2e9f0eecf)
(br 120
(k2 6 11 0x28c569171335d171aea9529624faeccf18e1dd729ba9e4189b4ad4b46d232c5ae2c4a92e52389b0c9ea2a9899ecb)
(br 135
(k2 5 8 0x8b6198e6599f13296a7a26234cf65c0c18f13a7a96bb0b14f932e30cba7a271b)
(k2 6 9 0xc5b0c5d5372b09b618c362dac95b8c4b935594974588d409628d264b730d2d5484ca353f232ab1353d4b4cd2338d034ba6f41)))))
(br 148
(br 129
(k2 4 4 0xd74ae472356ddc22e6f15246cf)
(br 84
(k2 6 9 0x6bc8c7dcad3712d8da9435e46a59ac8c6314a938d9233dcf496a465fe7a9595a9cc4c91a56569ae9fa5c4fdae55c91d6cbacae7a4ce8e30e723ecb0cb6a244d2b48e8b07)
(br 99
(k2 6 12 0xf15dde2b299e588f1a58f1a0c4d1b32c568a352821e9ea556e2644cbb2b51567bec3e89b41d2b4699ac329eab)
(k2 6 14 0x51c29452d4576669965599e4ad365da34752144d4f4969f4cd1fd863a4a7334aaab44b9f56735d6e4dd1b14a2ecc3469631325d3f33e6a8b))))
(br 154
(br 82
(br 150
(k2 3 5 0x113919f76155d1b)
(br 86
(k2 6 8 0x143372acaf8da1ec3c9987a87bec5c47abcac2a0e956528d55138db122665e286738d14155879879f75d)
(k2 6 12 0x30d170f45c7bc4caf3050f44cfb4dd55406da5b450ec50a1f713b08879f739c684e4db6d74a3440eae2ec7db5c42c3e360a2509b42893532234a1554b8beec33d)))
(br 88
(k2 6 12 0x1349fcb496aed132c28511744d1b5d92d8792e8d04d5397250b349932e46266c222cbe31d2e6092d45d03d087d92f612b91399865a653397855a327dc8e36ad)
(br 76
(k2 5 12 0x44d529fa624bb0ccf284a710189a2eaf0c34a95a255136793e48d52bb152c50dac1)
(k2 6 12 0x12333d732d09761b346099a96aac559f6bb30c45d55392b6462b654942ab4ecf649844d43892aa809429ca04ad15a5167812b3967c4d0146d179f897053aec9791aac3acfd3e8d))))
(br 160
(br 82
(br 150
(k2 4 5 0x27a9b20f51226b718e89b145d67b17)
(br 158
(k2 5 9 0x21e9f4fa2ab5a0e3b99c4693e74c5c4fa4c48d87030d75b91a5c5368b)
(k2 6 11 0x31ebe9d89ddb6ca670c29da4cb6aad1716e608fe6d0ab28667752ea8d133ba93ec5b683fdb55b42ab493c54226e90ee59182fb4d92b93881628456ea2ad829b062b726463b155b5d)))
(br 88
(br 70
(k2 5 7 0x15531c41e5b2b48d3f41e56670953da468b57d1731e0ebb10796a7a56d1c5d62a78ab70f)
(k2 6 10 0x17989a55829b2dc10ab79e9741d55f2caf25b942ad334ae99a9ea2f27066ab456df4ae2b6da15eba5945d28475304b51595f19))
(br 76
(k2 5 9 0x113454c31fccd4a9035f16a27d4266889d2d5a27d034dadc174cd4f95a46b1422aab4fa2f27)
(k2 6 12 0x8b44d6e19d5a8b99a96926c71dc5c91643d758bb0c8a96e619124bc0c4f55b55b3ab68ab66a5a95042c8d1549c9711351558bb5b9179fa0e9f))))
(br 158
(k2 3 6 0xb092a83a075f5b527)
(br 86
(k2 6 13 0x4f9829f3888e872dc7f24c9b0a28d18e7711a989e295232516bf0302bcc555277138c88d5ba0e8b)
(k2 6 9 0xb09c4a1c4aaa66a345851b6d0e27138d54351751b9d574574aee746bb34e21a9f42ed1b75232c1)))))))
(br 103
(br 142
(br 90
(k2 5 9 0x166a8a265c9967f12b48d6727183030b981a34b7)
(br 70
(k2 5 10 0x9f16543919ee32e2e89ae45c889ae61e53b1c0b30f45ac49911363a46ad246aa98e48d5703)
(br 82
(k2 6 10 0x2072389a86aa8ca5b89dc4d8e2ccb929ccb5588b1e4c79bc3c419134b8974595644d2359cb430e1e919eef1)
(k2 5 9 0x40cb934932589551e55b0f16e7b84dd0c5550acb87aac32d138795b371d6638ab59cb4589eef1))))
(br 148
(br 86
(k2 5 8 0x1369697684aac55a9446a6df6c71b450962b31f6598da2b95699)
(br 93
(k2 4 7 0x1170950df641a470725b13117170fb4b54ab3)
(br 65
(k2 6 10 0x4134a9442ae459ad44599a59a661283a0630d425a90740d55116fb5c891c0e8e8b82857278db4cd63a3432e0e599ee7da2e2ce272d)
(k2 5 10 0x1431d73d2852b31df6a38b320e8b3ee7a4f5e2674b4167232acb595b3458923334fb33a5a4b))))
(br 139
(br 154
(k2 6 9 0xb332cf14b54a66b0c30ce23fa6489ddc8193787a26b10cb87cbc8f8bb89850ec2592026b21f573a5968d)
(k2 6 12 0x752dc5bcb557456babe872b696e9683fab6a2a514271226186f148d0f14b37a1856cb50fa8a344696e163434dd5a99))
(br 154
(k2 6 10 0xabd557f25e81becbb4e459bdceb2870f046ce50232c4c749372e55a2fa8d2e8da2e59a2c5133a89f4085692ab11b6bb19)
(br 76
(k2 4 7 0x2b4e2456867da551a19ceb2ce4eb1206b7)
(k2 6 12 0xb328656a342856ebe889a2b5d15b55a19fc5096e89cb4454aead41e86bd8b766a5a2ceca2ad7d3355d1612b52d4aa34b7af89f254eb93855972ad3ae32b1))))))
(br 142
(br 70
(br 131
(k2 5 8 0x22ce654dc439c0d29819038b9171390331a0494a2e53236a3b06b78c581976b9172c7)
(k2 6 13 0x197232e4c728691a7c89996a924689a52a516f1b2a71712322ab9296aab38b962c0c5897e5498a81bac3a932c1abe50e2e45ca73f09b9fbdc2648b8a94b01))
(br 82
(br 85
(k2 4 6 0x21e80aa454ae45491c459067f21e819ee9b)
(k2 6 11 0x6590246d66b521e8321f3716a731372912d629ae949369712ec706098d2e2a494a6d6a3aa46b92362be9b0feb72e259aa44d94c4553787899138b90f6b859a6602f1))
(br 58
(k2 6 10 0x5f9e54120c8921e51cb4f6bf48e264dde20c51e9c6da26602a921e55b041647189adab108b2ac9b4293eb9)
(br 76
(k2 6 12 0x4d54b14715f94462a5c4bcb42045d629e438d2e2a66e0a4511e57e7d09f81aac6d08b9f55280bc442830a1481628895b877548aa08120a14b72e8da588449b536b5)
(br 90
(k2 5 11 0x52ccb8b89757ca225d521c539949174494b518b928d568126c9f)
(k2 6 14 0x24e2e31956852cc9b2c4f142a044295442a1ec50f245143429446d22455879879623e8dac107178878a1e81102ab4291796874cb58aa910f2c4f14291236878ac4fa5d))))))
(br 148
(k2 5 8 0x4553d5857584d1c78db4cd28e8d88fdc61251f361432389cb4419778d0da3ea5ad7)
(br 154
(k2 6 11 0x2bb4346d5114187aaf471968797e8fc0ca1a129f90f2963629607710da96b5c43e86bb13ef744c574da2951b01)
(br 160
(k2 6 8 0x4f4a541ca1a5a7512acd2e34384937818eb83a7c2860e8998a425c6bb183435cada2de4a8c95350e6f0f1c69694ad7)
(k2 6 10 0x2ae87cb43eaec96b5d6d17287d2d233c537ae95f43cabd1cb0b1487d465aa513f5d8b6aa37196983a394387a028d21ecd)))))))))))
(br 130
(br 128
(br 102
(br 113
(br 84
(k2 5 8 0xf67faacc3349862e91a79dac55a9a7fa4a810ff79a4c11b36a84751f69a09b32a064ac9)
(k2 6 15 0x10259a84752143ec2cd5509964298e5386aa85669f04fabdaa871429314259aac318144e24deb24d55542348eac303ead54509c414f986639025fb242d58664a2409f8396ad52ae7e8d))
(br 125
(k2 6 9 0xa533cff31cbf2d49799e499fe52aa45496af312f678f663926b30328daa12fd52134a52a51646966ab)
(br 121
(k2 6 9 0x535ac6d12b32866ba6c5a9673709b59a845099463a3626d4a468d72bd427726e99a16831124d8ef1f)
(k2 6 8 0x59a9ccb2fc22d4a5fb0c52b2430d1a50b14fa3d9fe316a246c393fd0217eb7328408b31b42cff458b326d56a9))))
(br 142
(br 170
(br 82
(k2 6 11 0x8935cd8acca332cd76398a548a93e91b598554fc2aaa4af22d4632cda9910b78a667998197d342cd32368599f50a1367d2ceea79132c1)
(k2 5 11 0x2fc4d94f5f9347d07b4dacc714cb54859d6c5224468faa690aa914e5f98ac9))
(br 161
(k2 6 12 0xe2b50d72cce329d12544895656b6d078ad6da5296459aeccf529c6659826491a4d5d9754a7194e2956e136bb4c99638ca73ad9232cb54683929d527d0cb529aa6515d2bf1b32dd6a99aac5)
(k2 6 10 0x2a4196a946d9c469f4d71322fcc146cdc9fada73d3d3e4fd525996d4de0eb5061d1566969aea78a965a94999d6536364ddce4de0ec5)))
(br 150
(br 82
(k2 6 11 0xaf2ecc70c1585fe3fedaa6c6ca339d433ee9e50cfb4de76c512f4ec8db0d16558a97f8ff4f98ecb2762b73b47cf675acc4d5e23c4eb16d788ec78d3cf6ab88b2acca25ef36389bbed1b41dfed7)
(br 162
(k2 6 9 0x2847d1c64ac6cf638cb5ab872c34ec3ed42ff14d30d4230d32285fe32c992fd523ed828d13f5093e0e4ff4a8953e992eb)
(br 52
(k2 2 2 0x1f55295)
(k2 6 11 0xb32a56a6d0c762a64208a91b58a751661d09f314a9368b44c8752cd6a409346b9fe209742a4c32569e5356d9d864ad4956b8b5ca8c5325d67d1521425db8c73986c53e8389f4eb6545a8d))))
(br 70
(br 182
(br 84
(k2 5 8 0x1352dcc33e8b21f5434d1d68518675a8abf19699)
(br 79
(k2 5 10 0x81176c3205c62edf6a1196c10bb32d42990a55da9c3fd4eb5040bed1b32dfe3fdce3dd86c5)
(k2 6 10 0x3fc579f6696085fa85565b92f3058615e7d2dd8a155328b065a6c60becc51826541d16a50a69d653e8a71cbd4b28a979c74318262cfd1677)))
(br 166
(br 82
(k2 5 8 0x26d8a22d594593542314b22052a19621449847f9863fd8a7d)
(k2 6 10 0xeb18635581579f4558ab1d6b71c6c31f542186e36a8619f58b591813498a2abfc4a99eaf2dc26b0d42254c3348c329ccb3e82ab0ca93fcab4c8bb30daa13ecb2fd8345))
(k2 6 10 0x7d42d5ea898aeb1d697142cf09f1aa4cabc8122cfb150a1c555e75d6433d965f9a426efb458c68b8ee3fd3ec1)))
(br 62
(br 166
(br 82
(k2 6 8 0xc375a6d962658aff1868dbcca28c57fbec62c1e86d7618f35395259bc43b9e2859f6c70355d96e6398a3150b4ca4a81)
(k2 6 9 0x1c66a9d679942bb4bdaa54a4aa189599b0c9fadc7fc1dd6a9649261fec33ed325b9aac50a12a59285))
(br 174
(k2 6 10 0x45b0cc53252aeb214992dcc36290a50acc38d66d5071a5eb62ceea2cea257ad459a2415eb36a8af4a895628c5ba91715)
(br 66
(k2 4 6 0xfb7fa94c735c9db2c1c6d75a942c9)
(k2 6 9 0x408e29fd14d72e8b0b26a2b530cd75aa0e325d650c9464a243ad027fac2aca6592a8ab235ec2c4a6651676136b3094799fb1ca2a7ea90c3639533309b599533b4c8d72674f3ac6bcfd2f4ee4aa5))))
(br 174
(k2 6 11 0xbb3fcc31a58131425556789e29bd64aca0475aa44ae0485208af3ccc36a8af355594956d349b4192415152a3496a4d)
(br 106
(k2 2 1 0x3fd59)
(br 54
(k2 6 9 0x2da78942c9132950c32a9d4ab30cf34a90278d6475ab26909b29c14dfec530d8a658c553974c239a54ab28481142f14c8c37894e26d5683bac46de34f136a7cee4aa50b335ccb3244fb054a85)
(br 82
(k2 6 13 0x3c43b996c72246bbc53250c823c6ce3eca77361430e67071331f28a78d3c0b4f1a793b53e3fb108db14aa42859b0d8e2155725)
(k2 6 10 0xa153ab28a8f6eb53c3c586c518b3b1425398a13255b68c53abfc2ec82168aa34b029da142dab7628c5ac8d2d7))))))))))
(br 140
(br 102
(br 115
(k2 4 7 0x4e53941b147551d0710ba3afc9f)
(br 125
(k2 6 13 0xafb1ca744962214e30b35d412c6aa35d2319cfa1ae83b8af4cf1d46396658ce49cb846b962548d713542ab0508be41cfd16284ab4296a5e91247e064e49ca9d52c9)
(br 112
(k2 3 3 0x5358aff196b1)
(br 127
(k2 5 14 0x2c453a46468c2ada84852d48918c8d4f94d4e55222d7a14e849b44fabe7653606e31c6c5)
(k2 6 8 0x1437189b97604a964afeb89076b06bb8e5e83d549b9924f96683c6c50b0c8baac83acdc638d7e2c5ae2dd8b3f)))))
(br 94
(br 107
(k2 6 11 0x1bcbf4fd263ed067dac4690fa4ea713f49abc7d94e87071cfd1507d4e8b1237983edb5c61c5ee38d120fa7129c837f98a9f1e67d86d3287149aac3cc9620cee20c448faa77d98a97)
(br 95
(k2 3 4 0x1093ece7554c3)
(br 132
(k2 5 13 0x1e6af084c657a24429a457a5479a877f27c4a8cab0e347d5398ab892f254c51f592fb)
(br 127
(k2 6 9 0x2bd074a9f47708935a0c5187146a9c4694e4720e4495faacfd350db2f2c33b28ac153bec6a8bac5)
(k2 5 12 0x2cc618aaa47457d8919764fa36fb598c57b9274ede6af0a73de8b232cd3f5dd6d41cc33ed5ee3)))))
(br 190
(k2 6 11 0x286bbb847dced271c2ffa6b2ac0a550905d87761b8c2c6bafb162bf1f6aeb252a1aa64ac5927f9e66b9f6a11f6bf22458aa69a7d038d9265d744e54241ccb5ad92186e379d352a5d)
(br 166
(br 62
(br 98
(k2 5 8 0x13f7b9c2ff0bb46bac75ce470c94255d671b54979c2fb)
(k2 6 10 0xb11f69558aece12dc1769558afc549625f9666bb0c5097e83b5453d7ec19aa1869512b093fdc66bb24a289fa76e36b8d738cc3384b77f87192a53bfcd75d8313cdaa35d7eb5))
(br 70
(br 98
(k2 3 3 0x31cff2ec4edfe9f)
(br 112
(k2 2 2 0x5fa54b1)
(k2 6 11 0x9f2a4a19968f8cf7da544aae21f6f3a2db4798810eb58a54b6aa68a5913e05abb7fb8d39a29e63cc5dd15f60aaeb176fbd4a842547da0d42608835f94f090f3b689da8aab1e6c34a9526aa1269)))
(br 162
(k2 4 6 0x595979c8e3648c965a0e95)
(br 132
(k2 5 11 0x368da55b2c36b8cbb0f44d6493f1b542598e33ed7e95)
(br 52
(k2 5 8 0x166b52c42d5925488db84fb38d2aff35cda1e81925d4aad49b6d)
(k2 6 9 0x58a845d0f39d8f338c4197a7ec97f8c913f64975d69512a508aa7505d20a144081ed02c951c29ccb339933918a65a7d2a0ff40cfb36b14ab21512e1))))))
(br 174
(br 70
(k2 6 11 0xbb28e39d76bf17ec73fd3718e5897e5da9d825789f70a8e3acff418eb5d8e1c08c1516da2d4d2cb142554bb759374d6125156a54b8c70b12ba976426c238672c5)
(k2 6 9 0x12ae1255f66bbfc7fa047fd8432cff4a9276bcdc2c612e309f3866e4dd0271b147f9c6bb31cc34a89f6b8fb2d5664952f4cd375f9094dce1204c709bd8492babfd8a7d))
(br 54
(k2 4 8 0xff17ec1aa9768d494496ab6511b610fab5)
(k2 6 14 0x12f38d3b25f0919ea75147d1e6635c6eb29cbf39cc6a8afb1c6f346879a34fb5aaec6256146a8279dc4305f67197e5487fa4a953ed5425e9be0d3b12dc65fb242067ed7)))))))
(br 146
(br 102
(br 125
(br 100
(k2 5 8 0x7d54a4e70cfc891365e963550a74498c679568d98ea5)
(k2 6 11 0x4d8850b2ace741963551026b93f35d7a3d10650e34419642c5662a536508bd448a167bcc679ce5592670a7631e4f391e64dd063cd0b1fd424e58aa5))
(k2 6 17 0xeb1427b4d9f67e509b452994eb79b5c509d67116a5ea2417aeb6bc0c5ea9d1f1870706bc6ceb295034fd1f3695e418c383acc50952bf0a9619425fb2c879065bb142058ae7))
(br 94
(br 107
(br 121
(k2 5 7 0x38c4996f613293f4f89fa9471a4ca624cee7d1c695)
(k2 6 10 0x692b2413150b839f620ab2951f7091ee3169e83a9454df683907719667d2ef031565fd75a50f52a5849524d4e156951f4b34290738d3e584814dcab3154aeb))
(br 132
(k2 3 4 0x5fd4e62becbf)
(br 117
(k2 6 12 0x49c15f078d8a7409aac52aa49d4783acc216ab6d3ec652096662862db52d215954a842d0ca3add35112a912ac5ac841d549f43c37ce44fb24fae31464a8c98389529e1ebf)
(k2 4 7 0x83c9d3b629125995efb2b22cde683b0d4f))))
(br 150
(br 98
(k2 6 13 0x64b25423e94a5bbad4f1d6d710f759c6a79766bb0c71c2444a1e6ba3ee109561afe4fbdc1d7075da1ee70e1c69aefb)
(br 106
(k2 4 6 0x3ace34243d9c465284bf)
(br 74
(br 84
(k2 2 1 0x38cfb)
(br 133
(k2 4 8 0x3ed3b424f741c84b2c8dbac79b8ce7)
(k2 6 11 0x50daea515164bac36b0d0917e7106d3c5073f8c64705da968664e245446ba94f141cfe551af5f2f2aeaa2bb8a57593baf86bd44e33eeb238d89848f343d07176fb0fb719ee529d679b5eda9b)))
(k2 6 11 0x7d40bad4acb1e65abece3186c9788f1598caa51e6e31e6c718eb13e982d71f63ccc3325ae5b8fb2056a5f8fb3ad96a1))))
(br 62
(br 106
(k2 4 6 0xe3192eb7186d83a54a120eb5)
(br 166
(k2 6 12 0x32471b2481758c9799c263a5464bc45b5e2385f6890aa37942b0ac43ac36d4cfb1f6f38d8f363840beeba2deada8e51f22d778a943ecbb29502324f771a0635de62c452b0cc953c2cb85e2b5)
(br 174
(k2 6 10 0x638c754df665a9435d4af12c35b7db0a3ed7e6b9e2614b165acc2d4c331566e314e1975335d02329e225462aa5c6eb)
(br 170
(k2 5 12 0x99a150754e7e1625559a5484a24250f440dd44a9c23abac589b470953758e17d878a85aea5)
(k2 6 9 0x30d86a53150b2dc9d8e75ddfc3ad02638eb7193778b249fbccbac3c71b244a955d63adae7b9e751040b5cc732d4a1ae3d07b3b1d5664de0f59)))))
(br 54
(br 166
(k2 6 10 0x788f141c7db2d4a35de6a138d9eb171a06249f60d752bdc5dbed562ad1f55bece338503a98d738de6951c6d51f65b444b84a57898d408e1294e6155c61c675a05033dd6e565aac5)
(k2 6 15 0x295625b582952d47094ac555ca9a6e70a6d8a5f935316c25b50a5a8e2314fb44a041aea532e6e650cb3eec2a78d732d363ed123ad7eab1ae3dd96f135431566425d6e3))
(k2 6 10 0x23707208fb50a542548dbae0e5953c8918e31d42112952855678a94649522ca12e31860e364db489564aa2049328dc246c7331d4ac5))))))
(br 98
(br 125
(br 170
(br 102
(k2 4 5 0x2c2e7539c33914a993fcd7)
(br 94
(k2 6 8 0xa30aa834cbac38d321f5febb09949d7688a945da22af25fa97fada2a91152ab29f13e4dd2f459764449f5789327ce24bd4ed7)
(k2 6 9 0x9b8a6a54a6a05fea50a5a6912c95854d24a22535324ddc22dabb29a9f5da955d12aaf7f89bc44991c539739f44ddc293a1218ebb1c25784952a7dfe2c22ca958d1b69a8d)))
(br 182
(br 115
(k2 5 8 0x1d7439bc1dfeb0a865da769f1435d8e29b99c7f97683)
(br 100
(k2 6 9 0x47ca89557a5854d36cbc1b50271a7c9fa9e9b8f6ff2530b0a536aeb5d0a9249327092f8894d30a16105027d)
(k2 6 14 0x1713fc839372227d9bbfd43564295ff4f222bd4255f42ee29f052bfd4357d0b2ed3f7f024d4abd17aff9787fa948da6ee12a7074f85ea5e2d5ff4f3d9072774f4be16d7)))
(br 107
(k2 5 10 0x116a5ae95d3e85a1eb24b0cb4cd2f22c285a4d5e2253e294c0de53250d4ebd272e1)
(br 176
(k2 6 9 0x9f4dcff49d3e24a947daea06c929aa16491a9699b8d2862eca5b8971538bbbfa8caf2959d4d440d7592bd24e50d7653b9c9da9e31d9b39)
(k2 5 7 0x24ea7ce4aeaec5daf4a7d6c5057696c1c2735d529c337)))))
(br 143
(k2 6 9 0x1e2b6c2cc332c2ecc373c6c294b345eda4ab846b8d78dafeb8bdcb6c0d5935c9b7b95e66a1281aaae3)
(br 131
(br 182
(br 115
(k2 5 9 0x10b177434dcc35d986cdac2c6c6c9f9158ed545da7c55577332370f)
(k2 6 12 0x14aaabc5e34f255925d8e3878e36bb0ccd1378dc74788f185a36e121611d652245d5e9c243d7155446aecc961bac9b89bd6cbd325c68d89ba8ccba58eb9496196826d3ec32ee66ff))
(br 170
(k2 6 12 0x6d56cbd17a78bfc9397a7f9c38d1c28d4754d324a6a4cfa2971a2b6658c94ab0cda17b0ba389fa55fe3fc454fabd468ff30d0b8ebac619fe71b3450cb354dd66698699a16e7)
(br 176
(k2 6 10 0x175055b29128d264892971b594543eb3b290eb644a75fe7f4d0c964a97591f5d64f9596b8d7a791b7fcb427dcecd)
(k2 6 11 0x75a3aa732c30d972d30a26479b291d596eeaca3b2db881ea5b71c68f70f52dce8eb565514b473c6cfe60cdc96d9c5d52d5e8d77b99a709ff5b))))
(br 182
(k2 6 11 0x7fc763a7fa3687af408361265d6c90ff5ba34f10ff5ba2e9f0eb64c0c4fbdc12e9fbfd1bad93f7b91b598ff8a864bfd1b1670f585d6c3)
(k2 6 11 0x1553feab814b4f71fe969d7092aacd044acc9928dd61e5ef1d2aa619175ba2a7b9117fe14556b284b0a66a2b030411feac9547d27d7a3aeba4b61266d845e98dac8aa5865af1)))))
(br 131
(k2 6 10 0x6b9fe93bc4cd13e1ccf1192e3a68cd7fd354349d0b19a85a14a561859b35aaeb13e3fce3335d65fa34e7)
(k2 6 10 0x7d1563fb349caa4b747c14a30cfaf38f879a6d1f66b5c75b0cf32c46aade6e639768d1d646a068fafc3ac9ba35c6a19aecb))))))
(br 138
(br 96
(br 94
(br 125
(k2 6 14 0x1c6ff24e071a2c6455538a792abc7fa34ff1cc71a28af1f64e2347d2a8ff8989f234d217993bcd23ac8b2c2e62ad0551c55eb324a42e62af8a748d0b24e4e3ce32d71275693142d2aa5)
(k2 6 12 0x49a4cab7fa1683a0629cff458ad468894c9453fc7d4ab8c888859ff1938c71c8c832d5e64461e83b5ce7))
(br 86
(br 119
(k2 4 9 0x4f91afb2850f31d4a15d6249d56f3)
(br 113
(k2 4 5 0xff254c76ba0242dfec9)
(br 125
(k2 6 11 0xac98ea2956a0bcc8092731519a09414c562ff04aae4b131d4d52b3c859564fd4cc744cf313eab7fa0604115e16c71fea74dd1615f4529646c90a533cb163858a2e1627f6d7996664a0729)
(k2 4 9 0x529567f98ec980a3e22cc76b9194f966f3))))
(br 98
(br 142
(k2 4 7 0x10731e0674a162edfee71aae3)
(br 70
(k2 6 8 0x1ce5da947fadc819f6535ff0b14d77a02d5206e11fe40dce20ee78587d0b4a5535f76d1ce709f73d)
(k2 6 12 0x22273739fe27aef709aa5d10757606e73bdc24ca222da7fa5cfb22270b9d4a1df112dd895c67a39d3d6a8e121e8cc2cff3ee9a7d)))
(br 82
(br 62
(k2 6 13 0x10f4f5e64dbbcd710f26dde65c0d0740487a26ff1deb51c33724661ba4385032547f53b9c1ff273bd0b26e9a8888131d11738f39483ccc41116562fb)
(br 70
(k2 6 11 0x80bbc4d92ae921e7f9e6957d8ff70a0643e0e8090747cfb255de595175351d30dd2b90ca3cd073d17cbab09965c9714a49f74889bcdde3bd8ea1)
(k2 6 11 0xfb4041df112692af339cef8093750c9b3bdf6384b726c2e9aaef05d9ba5606354e90ca952e47a254a13a4d52e53f3d0b979c7426f3d2e9722d)))
(br 90
(br 142
(k2 3 4 0xf327d311ce79c0481)
(br 70
(k2 6 11 0x7d4049f224e91561ac3c89a9b20d3e27c694b87da7c9eb91c67d9de5fa045145a708f2c33c89ae10c4895c8b91c8b91347a384ba384e21c4fa95)
(k2 6 9 0x3a4e1192708ef3cd016a8b327ca1264ba2da1cdc298974b94acf462632b68b45b902b6ac487284931de978194d4a51138473db566444e13bcb19e8e130c465fe2e91940ac52a7d)))
(br 127
(k2 3 4 0x2bca72851a8eae507)
(k2 6 14 0x9bace1f014951f0a179c4c2e4e379c65112270b23b033842855e43b9c39c8d80afc8ec1c4290f21e972853727b233eaba29cba11f558d6b92fc19572a11425c9f43ce8a93c051aef)))))))
(br 87
(br 125
(br 94
(br 98
(k2 6 11 0x29f0b3fc9f1c7111c74d7fa529198d116174961761073b09fee7554bb2e2ad325feac881a0a5239e466f08d2b6f22e6329ecd51f)
(br 140
(k2 6 10 0x2ee6ba0e9dc2d27324535414ce4e9dbcce72aa1e73b48d27a6aba9abfc144189a55a5044d2ed3fa684495b4db08c99293b27f3542ce345)
(br 133
(k2 5 12 0x8b4ba4e9dab52b41c5cac2e32c2bf17289172d71729524f25)
(k2 6 12 0x7926aad0cf568adafa342355a7f9cf271fe38a2479972448714a8ad5155a3e97f5f1728924e79a54799ff974682b64ef3a1d54a688924ead4691149ce2505233268611aad1c66b3d24f25))))
(br 74
(br 121
(k2 5 10 0x999392e67b3459a94a739c5cab42383b4394e73aec4459ad7)
(k2 6 15 0x41a8a89c2d3b2829a98aa5505112667e2793f6793f458a52725dcf499a9bfc859fe62a7c5351a4659e348ea4093285a23231fe858fab10ff4ec816296a2959e4ad9ae7))
(br 102
(br 89
(k2 1 0 0xf3)
(br 153
(k2 2 1 0x136f3)
(br 119
(k2 3 6 0x102f348d72b124ca5)
(br 183
(k2 5 10 0x48cf38594f73a5d673fc48d197fa9c3fd931335c71a870719337)
(k2 6 9 0xaca2695a773948c57e76ff41c7fcdc50d9e58a2259de6c0ab32b15a7510485c44da19eb94dcab3ff1a33cb39aef31e71124679b9c42ea69dbfc67a1648dce888d77993f0f3f)))))
(br 119
(k2 2 2 0xa52c4ab)
(br 98
(k2 5 8 0x40a7cf14a43e8739490e8b469379eb9c4f91273903111422850e5355b9d9c64edceff252b3)
(br 82
(k2 6 13 0x8b15a6599e458da55116285173d648c93fe02284cb369d25896a0a165a2ca73a59e2b49f5da345da04b3)
(k2 6 11 0x132cf172b542d1922c4fa6c3991634a342a9b55ac95b54527d165f9726796a7508d5ca044659e9e9e656acc7d)))))))
(br 128
(br 140
(k2 5 10 0x15a49cb9599773b44daa2352a2b592f30bb6a9e656d2a1e6d545992ff0c9468fa4492ae7)
(br 115
(k2 5 7 0x18a7d4d58d5f4b35a8fa528a562c743556a2dd4a64cf53b4aceb3cd164f92a8d)
(k2 6 15 0x16b1d1e65291a628f356a2e2959ef10cf59976f34bcff45c4ade69f789c677956d518679d546aa2ebf12b799d69b88d9793e22cf17fa2ec9)))
(br 127
(br 131
(k2 6 10 0x42e6693d4c27a662f5c73f13f54cde7389c66ace718ec9998c5c9c64d9865d99675a7c75c5c54e1642e268b)
(br 137
(k2 4 6 0x9fa76f317a5db14e7464a75e9169bb8ccb)
(br 83
(k2 3 6 0x20cbb3cdc7194dccb)
(br 77
(k2 3 4 0xd53166ee31c695)
(br 158
(k2 5 8 0x65c8d779192a2ad6a27c66aae6e24f235e93f13e27d773b4de324dd16e3)
(k2 6 12 0x19a469ab6726b798c8cd4dd424dcbd62919316da0832e4958c95abd316aa055a551a4590319a0b8c55a323c53e459d6cb))))))
(br 131
(br 140
(k2 4 8 0x50e7e9ca66719cf0b3a4eb)
(br 120
(k2 6 9 0x1114a58a4a56b6d30d8a678adb161642e2e1f5ab4d12b2ed8abd021af61664ab4316224457a6aa9b3d)
(k2 6 10 0x1268bafcd53a477a841cd873738c216815fbac9b840bae8a11ac51d281948c518abd6ab9c31502c9)))
(br 117
(k2 3 6 0x3c4e9a1a4a8bc2d13)
(br 115
(k2 3 4 0x11331462c65e30b)
(br 116
(k2 4 9 0xc595a3aaa95af15f5732d519)
(br 119
(k2 6 10 0x12328e44d556a98a4a8e15cd0de21135bd3cb0aaa6bd0d4791826d6e7996355a08ab2fe4a2868ad50d550b345bc4c6ade43351b5535c66b86330b)
(k2 6 12 0x4ac95c8c17ae3aa9969198a50453c9fb15169385cd54c55ebc62626ccb4695af12568327f13788b96baf4a1a5665a7c4bd2b79a7ee38c92792c2c78a831f1e317)))))))))
(br 159
(br 125
(br 69
(br 102
(br 195
(k2 6 11 0x276f35346399e64c8c9da4648e9a4f535a9bfc3cd1a32992bda6b112b4b9559362b58e26482132c95f8ab2e4ad2b98a41a0f0b)
(br 75
(k2 6 7 0x42cff17acf39c5eb5cab798ab738a77f90b889b491a2242d7a5edce514bed64a6a83557990b5ec9ac4dfe31)
(br 183
(k2 3 5 0x232bd39cf34450b)
(br 192
(k2 6 8 0x6baaccf2cc88a9dfe858ab798a7679ce4657a675897a679927387142c9b798c5889845994ea99c629dfe4d50b465566d)
(br 18
(k2 0 0 0x0)
(br 198
(k2 6 11 0x4450b3fccf3cc55b9c83aee7397e6b93c64a16a097a88e4488a9c85d0d4e2e80a41883326a65cc835fc8eb296539c4ac8c7f9cf4f278cf3feda3fd12612ee6b9ce39e6e29dfe6d)
(k2 6 13 0x197a7b2371624b6e1491dcc91df4a7d946b993771ce7fa244d99e59887559113fd4e6d1565988e919235393c4eecea98c9ad971afaca0eb675970a54d23bb8ff2bef353ce7b692339ee631)))))))
(br 94
(k2 6 8 0x10b4654e56bfc2175356a9442e26c5232466bea198a529f47fc66aa57e2220d2b8590b569591f489d0c6779ae4799fed7)
(br 98
(k2 2 2 0xd739d13)
(br 86
(k2 6 10 0x1131e6a585b1cc926cd71e652a6ab91e7290b9799929dc8c8c8c74d51a0a2c94d846a9463ac5075d889b1e16505aeff)
(k2 6 9 0x10b639fe679936d10b176f3b6853678aaa34dab911a8d4db3c5dbfc46b1d726b88d64d34535534d5455da6f3d)))))
(br 60
(br 94
(k2 6 11 0x3c4ab0a79356967538a72f8ea29dc6ff14b3b24e8cb5c9aa1679c4c568a7419464f9ae798a329b674ed2eb9)
(br 86
(k2 5 10 0x2ad772757d9262bfc4ac2c4fbccb112e41976cf0bb79bbcb3)
(k2 6 10 0xc90fa27c4f9febba69012e5535dd352a33d662cc9f2e83e93ebb3bcb39ea946b93d7f88d5c8d2ff35cb94a8a12e85ca7cfa1734d408f37789eb9d66b5)))
(br 51
(br 93
(br 107
(k2 3 3 0xff1a5410e2ab)
(k2 6 11 0x52c9d292ac67c8d1142c89a7ac939cbd26a5ecc43149b2e53e33d5a14e9f21d4a234990ea448c518d06444faa50d22666a88ad52a14a34a345d29a7d4087d0faa714a831c66914e5f21d7aff))
(br 45
(k2 5 7 0x8527d925f99eb531dfe4b9724f9662249552af4648b96792ead)
(br 153
(k2 6 9 0xeaafb250b156cf5692aab1ae932649f2957a8505ca357a7798a4f97e970cf7f9726297e3fd7a17a696b9deb5)
(k2 5 9 0x12a20c935e926a720c739fe9b3bd6a2f4e7335661582b2f49ab3d29156ff42c59b9d2f7b))))
(br 6
(br 54
(k2 6 17 0x7f898ddd934388e44cffb39772b849bfe0e445ae6b26c9320c2b93e8720473accef159388fabd6ad6abaaed8705ca7d6a5984cad4c94a8a53e8cf4687d5e8e71758a42cf35696c5507c85)
(br 42
(br 81
(br 45
(k2 4 6 0x7999252ab4c5172799fe52af4e7)
(br 30
(k2 5 9 0x6494a46b1cb92acad10eb1639decd2cc73a16bf3145295a2b50e2559a5c9e6bd)
(k2 6 11 0x2e4b116558a6a52ab4b31cebf15a2559a64aac6ba94a724a8cac58e295723356639d115f80464b145f94e2547d315065c8ea48d0b568ff2e5194f92731de6bd)))
(k2 6 11 0x1f49b156ff35c64855936ad638cf2792a15b554f4b94657a13ebd62ccccf3255a2eafa4aa7aa691a62849a7cb32fd7a5b))
(k2 5 15 0x2e89b4d4f4ef1f4b305a3890244af43fcba7391b6d5a95a5b0ac49334c7)))
(br 81
(br 45
(k2 4 7 0x5cbcd232958ec9314ff172799fe52af4e7)
(br 30
(k2 6 12 0x31c28bfca548d8e25616ad15ab90d7192ad246a76390277972cd1ceb31ce85afc64b145295a2b50e2559a5c9e6bd)
(br 94
(k2 5 8 0x12ae33ea0c64b14b91d400956ad2e2aa94a64a7c9398ef3)
(k2 6 13 0x18ef34a456a32ff19279a5466c4464b140ff58b1d5a0c6ad25523648c9628c97f956c715af31e6b13bcb3668ff948c5334c9888041121f25463c9cef6698a16495568ad43c2c6697ee7))))
(br 15
(br 42
(k2 6 12 0x4f936419261728caf47d0c785a467990b26dfead09f5eb1666ad2fc9f2cc953153d0d74997ebd192529344a95a7d2da14cd)
(br 75
(k2 6 9 0x3cc9b529325e9046399aba97a754ac62c444f4ad6797e6288c98c8c91cc55edec2b4b9528b324d7a18ea5314cd0eabd4ac62c466649)
(k2 6 15 0xb8adaa695a36b0e0bad729c4d1e65349f7fa233d0d738af42f54e439f4ad2d9354447fdb4d71f52505c210d43f2d9334d192ad24e92a3285af6f6b5334c7)))
(br 42
(k2 6 13 0x7f9ae4d8633cc48d5a62a0d0b18d5a778ad2e57a4d5113252a2f4e7628dc6498a4a84fb5cb95e93e66ad2fc9f2cc7d4f48d254c50fa6b94a5caf4b6850accd)
(br 75
(br 45
(k2 5 7 0x5cb3c46b1cb32fc539cec585a323591a3185f42c7541966bd)
(br 153
(br 189
(k2 4 8 0x9a94a952b44aac4bf1cec506b468c662af4ef)
(k2 6 10 0x1535b66aa6991b6ddcb6d6c56d9c5f98b3d111b8acebd1553adf467956369115c97e39d8a33cc55edd4a0841528d7949621057a33cab2c4bd2fcea42e236f))
(k2 5 6 0x1e6ab226832f4931ceb32e5062e57a5596633d362b)))
(br 99
(k2 0 0 0x0)
(br 102
(k2 4 7 0x17e539564f204ef2cc6d)
(br 90
(br 153
(br 189
(k2 5 9 0x9320c2d9ae3b36972871fe6baf4a697a813bc21dfeac86d6ba629f)
(k2 6 9 0x8324c9b2fd3739c568b9a68fa468b6ff4ed310b6d74f8f3778a535d7b9927a4695a236fa35e9a3fc7f96d3b193310b6d74f9de42d192357b93))
(br 39
(k2 4 6 0xf13fd0e29c9f6b972325365b)
(br 201
(k2 6 11 0x14e1da1d762ed3e235265998a2e4b34d9de5b254b6bb29e9a16d5a7996c2dbfd119e89f29c6e2ed0239d66778892357a6d02d9c54e2f8e75f8bb2947d35c9b4f86e13)
(br 204
(k2 6 8 0x9eafa2369a464715e83da9cbf3e8f35696c29e76988bb0b6877f8a7585378985b324f36b9b44dce74f8e75f8be17a715386e13)
(k2 6 12 0x954393e071fea741ce71fed7bd9b5ab61c4945f5d97a5f8870aebd538bb408f3778cf598875bcb78b4812e53e2cccf0ae2e59e9f0ca9497271a9f0e5b)))))
(br 45
(k2 4 5 0x1674c95a871fee735c992b50e739af93)
(br 186
(k2 0 0 0x0)
(br 120
(k2 4 5 0x13102b43bfdfebb97a53c4cd7)
(k2 6 11 0xb1b6b16b8ae65c67abea94bd1c43e94a5cb1449c2b52a262942b2b5726b8a50acbd2b5fe14a5c98a9512a8d2cc9f14aacaf40f7b07fd9cbd4388e2ba0e738ff6b87fa9ce735c2793)))))))))))))))
(br 127
(br 113
(br 140
(k2 5 7 0x13b17b714ed4e55c05555ad934d0952359b4117aadaae46cd42ed3b4f8b7ab94d5c6c2d5)
(k2 6 11 0x27d6ab0d6d575ad562d97a3593545cdc2b4cda0a5e49c8db2883b253da690b8e8c942d163257b55055d86f69eb169da1723))
(br 107
(k2 5 8 0x11356c9326cab4cc89a8255a329daec839e689b0c5da2723)
(k2 6 11 0x1771314af11e2f3464b589a6e2167d83ae489972a104bc2e0e918c71e2bd8984cd77077391380b1408b4d89b83c4c44e0246a0ebb2acf32e5e2ad)))
(br 128
(k2 6 9 0x35459b9c71c5caface569b47c4db8c52a3ad778878c9d1f4ad555592726dcef30f157de6192f33556e67a6b13)
(br 133
(br 119
(br 140
(k2 5 8 0xd52869a70afc6aae42b546b11c2bb1c2ab19a5590e3369ab7)
(k2 6 12 0x227610ad5f94af12e56e79956335c3551425557f7d17ee901fd554647556586562add323050de2b58e99b310ad284f32c45cb862741))
(br 140
(k2 4 8 0xa6972ce955be94db695af144ce7)
(k2 6 11 0xb94c49b50d2baabcc117434d8b730cbd718e92f57f872ecc318a74adc5c98b6717e9515a5c94a62b1c295724a8a5629c6bd8983eab49b27ce31d2629725e8bdd357ec317289aee0ef120e5f98ae7)))
(k2 5 13 0xc90b54ad87074f6228b9078fbc495ba42ec4a5d2c354e0ee748c30de28eb8c48d2b88bbd13)))))
(br 69
(br 195
(br 86
(br 127
(k2 6 14 0xcb4ed0b48c9bbac639354654e499539b8c7c19378793b859194d54e5714e8724c9718e9b162cb89becd7172989196ba02f32a707196e3)
(br 121
(k2 5 8 0x10b64b5daa788c9959568cc0477c4c71a32929df0f21687a4695a76fb)
(br 125
(k2 4 9 0x58ae4a526c9f35e9e839930b)
(k2 6 12 0x89b263a91bc440593170eb23b474650138daa8b9d30309f6ac1c48c91aae8650e1eb7142aaac451d4f4beaa92d046ac65de43cef71a0e2945bbac62a6c3bd6f1317ab90b77590e5cafde30b))))
(br 94
(br 125
(k2 6 10 0x95a770b2953185a4679d0ca1cf420cc99e89abcac3352172507fcee9a27e86959355369e3cd67190e7326763264627e16c5)
(br 121
(k2 5 11 0xd7464954ac6bc4c4fa1e1f61e41c654e4b8976b95691871d0de2b911989a06b3)
(k2 6 12 0x27694c4d25286e326295b851921e3adce71c1c41dd70b1d65292b1387a625c9078ca22464c58591d45c55c2dc6f10b9898a78c9c6ff)))
(br 102
(br 171
(k2 5 9 0x81cdcb985c65231aa85b8cc920ee11c6ff282f30a731606859e6e7)
(br 162
(br 24
(k2 5 8 0x4052344c8cc1cf344465bfc62b9c5094e649725f966fb)
(br 48
(k2 5 9 0xef9ba33073fcab48c80b2464bcc2ad927f9e6fb0bf7d9d2e7)
(br 18
(br 51
(k2 5 10 0x11941d3748ce33ec7db9c92c44509c6ff1926ac045ca02f3)
(k2 6 10 0x39c5fbbcff0f39a992fb75c2dde9b9e6919ce888b32e5f65b2028b9d23be1638dfe798ff918e97390c4de0e38dfe9190773a2242d113fcc97d8e33bde673))
(k2 6 11 0x1de919ce38de67490d1110baa9cf07196ff1fe719e685919779ce8896c8c97e859fe55a4640592739677999c67a227f9e62adcefb))))
(br 156
(k2 5 9 0x3ccff38d073a4e7445ce4d9726594e4d49dc2d435598a3cd66fb23301)
(k2 6 9 0x10138c6abbca3bcd231e7112330720ee725654e6efb3bd075fb5d13505924051741e6e3be8f0b50d2f8c9614dd3d2c319918e941dce4ed0b44d234ddf76f))))
(br 82
(br 70
(br 92
(k2 6 10 0x77cdd132ad0119ee9256216cf749de83bc477a569ba03551079ed043cec240dd29ec8ca1a6a29f4385a468896229de6fb)
(k2 5 8 0x13d7da9d4280913788c3839f6c50e15398eef18e7fb2c40841a8478a6d8639d4e55996e9))
(br 142
(k2 6 10 0x2254e779965d1625b4f2b90e73c5866595630d6ee92e586ab6b94e6a8b96785d639964d079224ba5042a64b145c8c530d3714ef13c8b7328f14b93d91878ba4a27d)
(br 62
(br 182
(k2 6 12 0xc33c96e9b1e58630c8f0f1ff370f13fcc34dcf2330a1405d6749e65b14378a569ba0c619116296e971fe58bec61942e718e5c8b931d4e6596e65)
(br 158
(k2 4 6 0x65739fe791df231cf553eca1)
(k2 6 13 0x285613c45b9deb93a478e2555172aab845b9865108592de27db143bdaa62a52650f2a13fdf6629d22864a3a4a10a879a852faa8c3288a13ed55145063fd2e32280b0ca712ec778a474d)))
(br 54
(br 158
(k2 4 9 0x2e62e1e6230f3fca139cfb17261aac7fa02c9)
(br 174
(k2 6 11 0xc52e4655caaa928fb62943610ca62904b0ba4739d23150b7d8fb42dde3edff4f2267f789de29e067db36a3a163bdab2b0b93cc4b42e1e3a5ce7d85cbed9e9b)
(k2 5 7 0xa1d3c4d9e32513697c04a1c1d4faaa84b9b68b94a9d280cac4d543789437daab61)))
(k2 6 11 0x19e5c9945128444c94e97892a112f13858a224c59e844cf68220ca72893d18b0164855404ef4f54239cd5166cf166cb324ca5d)))))
(br 98
(br 80
(k2 4 7 0x1073550b5ca34bf4f445d026d)
(k2 6 13 0x42cf144d367590e8890732d03709aa1ce78a6d6e4753e8d09b09b78b0d1a41c9f25dc26a83ae06e14454eb90d5409c2b31263c592599865ca54a0875c04e911aef5b89a99))
(br 76
(k2 3 3 0x61c0480acd31)
(br 142
(k2 3 3 0x17331404c9)
(br 100
(k2 2 1 0x11aa1)
(br 88
(k2 4 4 0x1730b5f92b839f42ddde5d)
(br 62
(k2 5 9 0xb314e9caba4b97d508635396650c6523a6ae4186f187afc444ff5ca0e8097f3d)
(br 46
(k2 1 0 0x55)
(br 92
(k2 6 12 0x4f49194f0f4dd19b393d40686d6a34468ca8110a48c97a6f67102358b280ab34346846c04f33cdf415d07268f294abaa108cac29ea368659826c653d50e3442dde7f92b8385f936023ce4b4d)
(k2 3 3 0x18655a3531)))))))))))))
(br 186
(br 86
(br 127
(k2 6 11 0x4c5131c72335c899aef1203192329a962cb2a707507274f9d8afa36469a94f8593b53eb62ef234eea657d3b75923bd93b14f89b1e1efb)
(br 121
(k2 5 12 0x55c89becb938e1e44dae43eb281d0c8eadb2f09ac3cfb40e86aaa573126347226eb23281a273b)
(br 125
(k2 4 7 0x9da5cd7a794f589de83c2d29)
(br 133
(k2 6 14 0xbf41ceb0eaef3a63a35cb9a09d61de8d818e9234a23bcba3c562b71d64da6444ce9aaa4681962a50f175a268391981b5444d3178a06bd1c692a26c9)
(k2 5 7 0x11d405233ad2b48d0778b54ef91a2e8ea0274c0c91a068ba0ebd)))))
(br 94
(br 98
(k2 6 11 0x878f2fb0e27194c3e2627dc642df638452c2d7221f133ec5dc1cf25547140bc478a62c91ae7da46648fb71c0c41e1e95a16989297da4ae7)
(br 92
(k2 6 8 0x22646bcd0b1e6d721f07216aaa62236829abec4edf6718e33ee4683bfc8996671879cf68644d07989357dcbd6f43d7b57cb7386aaf1)
(k2 6 11 0x87bec719a8fe44d1a3e94a70a545f87dbfc64b1c9abc52a1c295598fb31d1242dc7310e381a0e42df725)))
(br 82
(br 70
(k2 6 10 0x14289a0f3d3bc285f6838a1aaaf2b0b16ab6da19f7559596db0939584d58996d628ef9e8ff658f13ee0eb924633e1e7d8f1738fb55996e9)
(br 142
(k2 6 8 0x4f478c04e95543a4f2b9107748539760244994f33bd7239dd23a4cb4f4a373194ab5f55580a824d4c4ca749ce354b93c898accb93a5e2202f10e4e7aa8b93a6467d)
(br 62
(br 120
(k2 5 9 0x1363cd769f3b0baae9c294d0c6bcbcb09137d24b4712baaa034d)
(k2 6 9 0x5761e9e9ced53fcf3911e5361e67a3286573df494c2d29779fe7985173d543f936a106acf5deaa99674c8c77a162630b7f9cefb))
(br 54
(br 158
(k2 5 9 0xeb48cab404f339cfb584285015d9865c9c25bbfc7fa02c9)
(k2 6 12 0x16d6450f67bede67fa8450b9c50c8c50854a69449199480b24253434bc62b269a988c9a3d543ee9e83d0492a6a1f69b58686a0955a6a0f7d))
(k2 6 12 0x78c04628a24d0f259254a12024d92a269fce13bcb7324c35589513489168c5285aa505115ccf43ec5d40cd53fe7b5d)))))
(br 98
(k2 6 17 0x384839df6d465c25ba82889921f4e161a35350fad517270eb59d1c294846add72718fa6a9b44ed2b41de243eda20ee1778ef466061868d749f680d341f5aa354e15c86a8b946c3de239df73d)
(br 76
(k2 3 5 0x78a7a4d4c47126265)
(br 100
(k2 1 0 0xa1)
(k2 6 11 0x1feaca62a105fd36322866230e0230d1a7d046c467a409341d1b49e996321b477a34e3918798e89f0a72aa3479a4694a848c96e7928c3fe3291a5cfa43d235f822719799df0f13d89bfc8cc1e82b9)))))))
(br 183
(br 102
(br 42
(br 45
(k2 5 13 0x2fddf0b4dd2f0ef81c8cf344c62b9c79c44aaba4899966bbfc9d9fe89a7aa18e79bbec6a99301)
(k2 6 16 0x3bd55a3c2c8ecdd3b38d2f45d133cc85b9c85c44778ef27d06315ce568ef8e9c6749ae38d9279c0c899ae65a0eff155a0a4a989559e8e79bbec6a99301))
(br 24
(br 75
(k2 5 10 0x8ca02eb44ce139ce914385bbd1122680bcca7a76a1a6efb)
(br 45
(k2 5 11 0x3be072332485bcd13444aac0480bfd371d6355de74a03191d2e71fe73a2698a8639e6efb)
(k2 6 11 0x48d1742d07a0a3283a6e3260291bac57daaef12faa956a0bcc83b9c7f9ce838e79bbece973a0e889c626ae37f9c23260244d01799194dd237794f50d554f4e744d254c473cddf7a5)))
(br 48
(br 15
(k2 5 12 0x49682eb465012033748ce10d55f9c2ef17f072aaafa46f31fe83a6efb17e3cdf6e7)
(br 45
(br 9
(k2 4 6 0xff44d111fe9bbec79c8cef123779f63edff0b)
(k2 6 11 0x42cc940451e07191e6719df414dc779e72344471a2680bfc74b9c9b9ce2baa65c9c6505fefb80aaa2fe1642e323cce33be829b885bbcf391a2224713405fe2fdce193234ed013cc79d0df60d))
(k2 6 12 0x202c9232ab57c8cd04a3a26bf41c8bcdc799df2320ee7286326469bbec62a4a74c442b57e41bbe167f9e68890774919326023a5ce3cd3b42d134c54341c73cddf613)))
(br 15
(k2 5 8 0x89a32ff4448cc1c7fb84e729e919fe8389b9b98afb11985a46839f6ef)
(br 9
(k2 6 12 0x42d1942d23326aa56bece1216e91f7012267dbcc85a6e94bbd193ee163edfe899c2738fb748eb808fb799234ddde971fe3fdf673a2e888fb405e67786bbecef4a6165b)
(k2 5 7 0x404e33cc7fc2c85bbc89c8d110b15c9c64466efb))))))
(br 94
(k2 6 12 0x13530e1f2541dae43d37719077fbac83b847fc4c719af19262216e315b07aa9315858a41e7a2fce344d238cbc43ad8a20d0f83b9c559924ed438996671bcc0ff34c655f9d93b44e9e246c539e6efb)
(br 86
(k2 6 10 0x40cd575a3ac914781bbc879aaf141ca79196a98a2ad8e464ef5b8f164c2c50d92fb21e89a7697a8e3edae35d6ef30f3639964659231cc9858cb9a93baf96eff)
(br 82
(br 158
(k2 6 9 0xa6d7e067daaca3a9ed51ab5b247552476129eafa8e91bfc7db1292ac33717239e0e559fe3fdf753)
(k2 6 8 0x404e9739e2469779b88da19434deab6d0b0bee8677a5f0f4ed4129e5d9294383d34629d2988f340e023c5374c5ae4dd43898e74de0f1d))
(br 142
(k2 5 11 0x8391a2ddde9ba46749cec51ce62c041c703468f2809727d10362b24b1)
(k2 6 11 0x8d1433d2c44690fa694d7986d2028d3cefab917446525a690f29ab13cc9f9e8b9809f41f5e2e12dc87b54c9a686aae45cb0ca69f483b851a534c329c8d2e96d233354df3a35541265113267ac5))))))
(br 189
(br 102
(br 45
(k2 4 6 0xff44ce7404e90bf85a46ef29e9ba464ddfefb)
(br 6
(k2 0 0 0x0)
(br 75
(k2 6 11 0x1c6f32270b1e6ef13771a02ff2625566e9ec1c26f4f59ec283a9afb8ca027f9c2859d242dde9195548de63a5ce4ad3748df631)
(br 42
(k2 5 12 0x4666eff3bd2b48d134448c97f0718ae723273ba495935444e79bbec6a99301)
(br 24
(k2 5 10 0x3fd013bd191ff23384e94448cc1c79b9ca7a6e918a72adcefb)
(br 48
(br 39
(k2 5 8 0x45d0b839c6ff1fee118a5fb9c3ee7b112228eba45ba0eef25e9da8ef3)
(br 21
(k2 4 4 0x26ee340488ba4a78ff39e6efb)
(br 3
(k2 6 10 0x1cf073ecab1f6a71aa8ec048cb9cfb328b1508fb648c9809648cac27994e9abfc50992559ce53df777256839de475d241d42356028d1d329)
(k2 5 8 0xbf3fdce5fa330717277bcce90ff9b937919e6fb18a929d31111a6a94b01))))
(k2 6 8 0x89bbd7e8cc1d11232ff1fee715691bcc54d559b93789bec465fe73a0235d13799134ad23535f62b)))))))
(br 94
(k2 6 9 0x1c6ff54d2342c7fc4c19d8ae771a0e4ee26918bf44d0785937889317fbc457e26f31729a98a316268ca16fb)
(br 86
(k2 5 8 0x404f31016ac4c79c5d7e5c9e653e262e5af0b0d585c1c3ad96799377196e162f15cbfc5866efb)
(br 98
(k2 5 9 0x4dd4d4ae9a46bc4a6a0f0b256b69aaef05cbc6233d13773a2685c7483ada9aa2f0111afb)
(br 82
(k2 6 9 0x39cfb43ea646a8b375543ce567d94783d354d3cd0b9291a809749b9734691254e0ea6df47da22515e65c8f36a93739e0f3d074d3e2653e6242e5644589b99019e873cde0f1d)
(k2 5 9 0x30cb341e9a919119ea3a3be82b9061c049a993249e9073ea3ab1))))))
(br 129
(br 75
(br 36
(k2 5 8 0xb6b1480ada8d18b3d15f9ea02d519232632a0a6e7dab57359628764a9425cd5a449f4899f6bd)
(br 24
(k2 6 9 0x4f55abd23a7d2545aee2d6b149eb549eaaa8edf4a7aaa556c2be9619ee744d4c956852444fabcdb48ca56b09d34d)
(br 48
(br 94
(k2 2 1 0x44cfb)
(br 33
(k2 4 7 0x5cbbcf3314e918ae725462a26a5)
(k2 6 14 0xb92942d5f44d5351d174534ba56b144695a9518b3d2325c91d8091ad514a465aa569127d14a468ba475aa26c7d2e55a585434467a234ad4a81c2e55a328ea05ad53e8c54692a44d4a5b)))
(k2 5 10 0x13d3548d5b54d1f673b149520e7daf471ab5deef70a025297a569c67f9e639dd243))))
(br 15
(br 66
(k2 4 9 0x8d2f473c74e1294f323aad38c8cbfc67992fb)
(br 48
(k2 6 11 0x465ab3d1756d5348d14a3ea7a7389a20ee78eb145594a4ad4222506404fb6490b30ce1628c54cb3480a5679a547d8c564a8246af4afa828c9e69b9f6ad)
(br 36
(k2 6 12 0x102328e25c94280a345c94e509f44699250974778c965a0e7da94a691a950b0d553e3aa8e2559279af446736af97e466829b9f6ad)
(k2 6 15 0x2628ca4a448d54457258932cd0d5809e6aadf51d534b8afa88cf4a6af239ec2476aa4052b326dac50a5a68bf30c52b14b32e59a3ce7a9506faa91a8c8c564a8e79af4aaa823fe329ea6e7d972ad))))
(br 45
(br 36
(k2 5 9 0x2346acf54d474b94694a2dcc32e851a349a354e73eb149e91a9515585a2e79ab4929377da26bd)
(br 24
(k2 6 9 0xb9aac75425c95c569045b992830ab719f6bd0d5569d2992aa335ceb5a2656a545f89b3bd6e2e54e19566c51f65994e39dd2324fb6596b50e26a5)
(br 42
(k2 5 8 0xa16ac749523aa518a529345ca34739f43acfb649e6ad2263adc64ddf6bd)
(br 66
(k2 6 11 0x2e58a8d18a4d2944698a5d18a529f4950e364ab4898ff719f6bd0ae2acbf438e13fd4e50d195b8b33a4bf738ad9b90c8e95aa6a7a2e8fa4a9131fee33ed7a465132e5aa3a54a4f)
(k2 5 10 0xff8ecbc8757c5719653a03472477717e77a46a1adc71c5c7fcdc11d7e808c923519629d2e7)))))
(br 42
(k2 6 12 0x192a689a8c942c55f47d23446db4aaa823fe325ca6e7dab44454b3d28ebcaaa4de0e466c24767abd)
(br 36
(k2 6 8 0x92d356d4f4d508d554c962c742de168b9e67fab46aa324a89b50851569f45f9ce7d91964907a39e6bd)
(k2 6 12 0x2348c9f6b89fe79af446db4a539d3e3a94f59d37aa94f68e56554e7a3a0279b3479cf49eaaa80c74469f67f972ad))))))
(br 45
(k2 5 12 0x50d2b48ceb4bd1744c9ba262c596ff20262b9c80ba5111ce88a162b5927fbec4adde71a26f3)
(br 42
(k2 6 9 0x113314e71f7112b4e913eb8a564de3b072267dbcc5297a2f4e332cc73255aff05a3eada469aabea7b01)
(br 24
(k2 6 10 0x1ff37554ef464e11ff230e364a46f320e79b9c73a1680ba448e9e9baaa53e5259c5ed3dce444e74eebefb)
(br 36
(k2 6 10 0x31622a6db4d51757d0a5aaa031d192a08b98ca6e3cdf651d379dab43ce228ecf455462dc5f64f5fe556323ede6bd)
(br 3
(k2 6 12 0x3150762a028d674953557d14b4d23a8892b3d0ff6a8e7809de7d9f4cd8f3af97e2daa57da6e676aaad1e63cd55325f64f5febd)
(br 39
(k2 5 8 0x15373a330728f231def3217132628c91965bfc6297a94a2639eaafb)
(k2 6 13 0x8ecadcea0a6e8cc1d23217113cc475ce64a2e4766e8cc042c596405193cd5aff1fe5e513a7943bb8e7445139b94383bec8b90b48d01778f3899133cdce748bf39d1983931555fe43))))))))))))
(br 60
(br 186
(br 94
(br 125
(k2 5 8 0x17343aaa7a8d624988717fac25ccd4214b14d69e50ec292c2c53d4dfe71a52648ff73972c5)
(br 131
(k2 6 9 0x38e7a98bc686859e3412870f18a59b9ca394795a875f28662c0c78a5285a066a8f15cb8442e8e9ea66ff)
(br 113
(k2 6 10 0xf342c98bfcd72e47f94f132168f9e692c4478a7643e7a42de642eaa3ce868525e8b9feeb1e67fa8c87887d0553216bf2aa98b2464a8dd703)
(k2 5 11 0x1ce709030f629aa55e163ad7229de71305baade6d709ab153b176ad35e26ff))))
(br 86
(br 79
(k2 6 13 0xcf3edfe919e2a52651d19e5cac4f319ed52cc71adc5ca3a52b5c78a563fdf63fe02265d642e4a3ed2526662c9)
(br 89
(k2 4 4 0x226cf1bc26daab719ef3)
(br 119
(k2 5 11 0x42ca343a4631ac46aaac6ac5c5dbcc3acf331a16b71726a93c95)
(k2 6 10 0x4d5067d9e6971324b9f6ab16e9b1fecb19e919feb926aacaecac99ef31f7415286ba635d14b416483ccc65599ebb2fcc94ca542adfe1fe2e1fde61f66a9fe7f41cf33690a4f))))
(br 142
(k2 5 10 0x2cde2355ce2950aaac043ea24b10fa48d0f6a97e78ae477a34789dee9)
(br 82
(br 70
(k2 5 9 0x2ac61ba44d8fa4ab14239152a2a94e2f8fa2ec1d3388561354e9102852cae47797289)
(br 62
(k2 6 12 0x9d9c35d4a5652db5929f552b25ccc4566778d3122ccb958553356b294d0c222b93c6aa628fb3c60230dd34d1e243e9a919739d9cf7d0d53ce467f8d573942315f73d)
(br 22
(k2 5 9 0xb6a5355748eb3a67a988e99289b2e60212587ae54d136ab4a9b489)
(k2 6 11 0x598c67f9ab3d166c50b9778b9799d22acb97dbece91f6b93bd0b3ccfe12b137f8629936d1d25cd547fc069a2e4e953507be83b14eab1567f15665095315feb0aeca0a4a91ae67a6d))))
(k2 6 12 0x991c26d4d436cf4264852849aae877d3499584c55ca7d2e4d90a2cd42629014ccf4fad51c22cd326a8fa589743ea5412a77992e1629620596abbc4aa0572172c536871a3283ae53e8d)))))
(br 90
(br 183
(br 24
(k2 6 13 0x1474bcf350e163fcf34467651d4348dde1926aa6d1d8093b3a4e342cef20277aaf163a4f33bed638d965354f4f52350d377d96c07)
(br 45
(br 15
(k2 5 9 0x38cf344d1126f013bc77b2c3ce3277a470b2869da6efb2027d98ae7)
(br 18
(k2 6 10 0x3fce727685a26f3156ef0ab819e6cdc04f339cab42e067f9de9b1ce799df6b1decb04db9e76a1a6efb)
(br 6
(k2 6 12 0x3fce32ace7136ef276a1bcc599e6719570126ce33a6061da2e599de534ff85e2c798c5779d27fdac71b2c9dabea7a62a1a6efb)
(k2 6 13 0xa3a86919e67fa5e3fea70b4046b9e680901738e774cec559ce7491740dff8b1ce779e76b1d2cb1fe73a6efb))))
(k2 6 11 0x3e9de2cd5a164ba1569545d1a10467ab4648bc64b8d3e27d0342e3a4748d28495075021c6ff3cd7ae3404b33bcc348ccb13e7f97b0b1c677bcc989fe6bbec3e73)))
(br 189
(br 39
(k2 6 11 0xd522285bece107d24d2a8b97aff1f685a0ee339c83ba69e9da626b97271937465fe315c23850b48dde1aaef8ec0c2e67697a6a35e8ef3)
(br 24
(k2 5 10 0x10379b5ce37f84db55de3be223bce348e161ab0173880b0dd21539ad754d4c53d7d96c07)
(br 6
(k2 5 10 0x1aa80947798f3a68c546525708f342e22206c3748bec05ce44cf338dfe4d54d4f5f65b)
(br 45
(br 18
(k2 5 11 0x3cd011e69527cb318ae1216e90ab80b9c859d279c443151a3ebfc7faf4a9a9e4467aa6a62fb)
(k2 6 13 0x18a6bc0cff464cb1ff131e7011fe79b8c64a327fa470b186e90ab3560274b9c20335a7aaaa6a629ebec4dcd74660644dfe718a3bce02464ff48e164dcb0d3c88cf531535f6404fb315ce1f))
(k2 6 14 0x6a8ad1568d1f52ac9174cf234b90b467ab47d4f8708fa56c0cfb598ef3fcf38e91d2e42d408f33ecff5e8c933c98bfd073844fc04e729af30ba2e51a810896b97ebd202b31aa559e65bbbc3e73)))))
(br 174
(br 129
(br 39
(k2 5 8 0x3ecb939cc31cf1317271c74659ae8cbfc6ba32e1172f3)
(br 33
(k2 6 12 0x77aacb31fee310f8b1de3b156cd96cb59ac55a6c50e6292c2c3154e27d865f8f36bcac325c6739d33b1c6cb)
(br 45
(br 15
(k2 5 9 0x29cef21cb71df4745c8bcdc65bfc7db9c6ba5689a32e1)
(br 24
(k2 6 12 0xbf196ab6b97e65a1c5ba0c49956ef1564996439cc93fcdaa7112bd12655a54418f62acdeb3132324b756966234e21fa6c55972bea6e6a9fe9f)
(k2 6 12 0x3ec8138cbd1c6ff27c6bb8459bcc4fba4709aa5bbbcb7418f64399e6199624d662dccf21d562e4ff38cab5389514e3790e264be389b437acc3f4d8ab204ff3553e07)))
(k2 6 10 0x4fa34ad15d1a3da5452974529f44ee0295c7462a3a811c67daf45c9866b9c2b31e6988ef8e8b36b98635dc24c5197f8c52cdce1f))))
(br 45
(k2 5 11 0x1e6649ce952f49f2cc79c4480bbc91a32a09cf0b3a45c8937f8bd71a5233e6efb)
(br 57
(br 39
(k2 5 10 0x9531bfcbd0cf7da7ce12ccef0e34a9f65e9def339ce9)
(k2 6 12 0x79b8d111de659af0b39ce915ebe209066853e23502629defb1aa9aa3a7790301222b31c67997a809ce57c9520c6baf4c5205f642cf3778e75987c7fa16779c23bd2546501798b3739d243))
(k2 6 14 0x1c6ff44cef1c30b1df1126aa0a76f317e629fee73a49f7fa468992a799ce858ff5e8d5598d7708d5778f3889d3ab))))
(br 171
(br 57
(k2 6 13 0x85a56e12171132ce341ce722e73c049da3af31e63ce02888ef85a0e405ce1f20685a02718e14adde555017990c79a1e2fcf3314cb38e06839ce4f15685996ff)
(br 39
(k2 6 11 0x2a6ff48d0f44d1138477a0e71c2ce939c2adde2add29b9025c9137f8ad4f4bd3bdc70320640e32f3)
(k2 6 12 0x27d5339d177f9667494d798f342dde5e90138d0739ce91e677c2c4ed3685996ff2f756404a18e99ddb4b6d55ad2f4809731d23a9aab4749ff4d1de9d9c67492b2adce65cf60643)))
(k2 6 14 0xa6bcd01474bd202ef4f4a6a86fb17b2b12b6717a2716483a569f20353203171e67da0480acc79bbc4a3cc9ebece727b011f6812cc79bbc3e42cfb1c67dbfc9e73)))))
(br 75
(br 129
(br 174
(br 94
(k2 3 3 0xe74646bbfcf3)
(k2 6 12 0x1b5d22c8fa988ef27d42a51aa851726a93e8e91a7798c5cacc1d26d529865f942598d55cb146a9d28e88d2e51d629012969a2ea0474a9a9e89a950b72adc677883398b2658c532d36504c94a966ad))
(br 171
(k2 5 8 0x5553b1ff37739de7fc74d520e6adf48c9d2778d573cf4749aa7fd34739e6bd)
(k2 6 11 0x5ccf4aadb4c511ad5629aaa7a76a98d529502295567fd343acffa68fa45e7a98972ad15a73a8291c748c9ae839357d9e6bd)))
(br 57
(br 174
(k2 5 9 0x2ddc6ff0c94ac045298a811febd2ccef27b111ae9da6277a6e54dfefb)
(br 171
(k2 5 8 0xf341d1720e9f256ef1de56a549f788ef83c2c79c44bd20e719aeff)
(k2 6 12 0xf33fd2345d1141c2f6327798afb13e53ddea9a2e5ec2cc927cb7568fa254c92e4454688d409de3ec6342c816296641cef204c52cdaa42d2b35cf347d7b7b)))
(k2 6 13 0x2a67798a2562e31495234c62ac8332d5a1e6ad3fcfb4f8ad598c541daa50d0b44d113fcfb5ea0f3d1f4d5474c55b4316029ea0e8cd344f99627d564d90677966ad137839e67daf6f6eb55d5d)))
(br 63
(br 117
(br 189
(k2 6 12 0xc3354ef4748131440c5d064d9123e9076a89a294ba2e4d53aa7c62a3426cb330ca75289a2951a9513e0fd36659563cd668b9dead2268396641d8a41dfe41e3e6b9e6bd)
(br 183
(k2 6 12 0x1ae9f0c6d733ccb4f89513ab470b144fc5c4aa0470acc838e385a4a8f9ae799febd1c2ef22677a0ed5)
(br 33
(k2 5 7 0xc518a77d344fa34a6a553e558c68e92a59ab442e0e799febd)
(k2 6 10 0xa54f49514a8d1e68eab4c3256aa3a25481629615567a83a948d254d53694d474c54f4b64f55a0d0ff069e6bd2467dd8507a6a3a0c69f2cd5a2c3475567a4f5aa3cd073fd7a49))))
(br 94
(k2 4 8 0x12b2ae1e4322678c2d7b39c2dbcd07)
(br 45
(k2 5 10 0x112b92ccfa8ea9481234ad0b95691a4aa7c79bbc779015993ed5)
(br 147
(k2 5 7 0x23aa54ad4a859ff4d14a8d0ffa6a54659e671966ad)
(br 174
(k2 5 9 0xd56aa7d011aaff1e6a514b1714a50a04c522e79a22899d277a02b32027f95a859e695)
(k2 6 12 0x3e8ab52acd012e54d568ad3e8a59e93b6aa7d25a69aab69de3e8b93bd6d33d5a2b67a6d0b69b54a810fa5355a9ea54528cb5692a8d2024a9d2779fec5))))))
(br 45
(br 174
(k2 5 7 0x11a8118ab313ead3bc404fa46b549510b71a32898c5738b32b49f295f6bd)
(br 183
(k2 6 10 0x7d3148118b1d0ab4f9e6ad15aef27a7791a8e93ed52549b9c6eb2acbf81a267391944dfe42c8d465f6bd)
(k2 6 10 0x71af49f13efb21e7daccef27a56c067a3e91a4fa3a27d5a385de2073d4749f6a92a38c9aa7a9bbec7fb847db9d7b7b)))
(br 189
(br 94
(k2 6 15 0x1c67fa327326ee34dce339cadd68fa268c9c2278c5739e7032069bc1c47d0b39bc471a46858ab819ce839e61f2629aa9a4467afb)
(br 98
(k2 4 5 0xd55c91a8118c6aacc95)
(k2 6 10 0x1aaef27c41966ad15b1d15a8d14a812543a54a3546aa7cfa2963a46857164632cd5a14ab940879cc52b4a9cc448b26a972b33546aa7cfa2cc9a1aa9f8e82ca949f468cf324b35692a67)))
(br 33
(br 174
(k2 6 10 0x23b0320313444e142c89a6f4f71a028c9ceff15a71a02f3206e91aa42d8a809e6ef799c66a98a255fe2e4e35e8b9314bd708c5739037491d3bce73ce0393)
(br 171
(br 201
(k2 6 11 0x1753e3ea94629728d45c62bbc3befaa693ed51fe649e6ad14a3e89a569aab327a951e655a22719ce85a06839febd)
(k2 6 10 0x14b4d95a16e126d4a7d14fa6b54bd739fe528d577cf57a74972399de6ac744653d789e695101aaa7a8c9d28d09b5b8e72f54e50b14859fe38d7a809d22ade6599dead))
(k2 6 9 0xaacf49e9e2929e65addf4d0ad4f9df1d799c675a223ae0e41d25859ce7faf57aa9ab2aa8fa46a7a3ccefa68ef2f63b93)))
(br 129
(br 174
(br 39
(k2 5 8 0x2b51d15aef3145c9e67f956bd11a8e97a814c57a70972a68fa56a542e6c2d5)
(br 51
(br 30
(k2 5 11 0xfa9b59a94811354d474c511262972bd17a6294a8d18a41882ad1c2209723e95a95)
(k2 6 9 0xa52ccd51028d23a9f13ead0e13e98a56af418d7a951aa598ef5698a3150235ce73cce35e8414f47d2b52a1f2c96627d4a228ef294c6628c5408fb2e4d73cce75e8454f47d2b52a0d))
(br 30
(k2 5 9 0x52d7ebe5c95a25506bd1724a904209c2c511a5ea6462c7477a02d5)
(k2 6 12 0xbd2648d294ef27c1057aad0cf5e8be56a54679ceb31de80b559259bed195e91a2c98a315de0e2bd314c6234bd4087d2b52a405aa491c6738bd7d91a3ed5a798c5778ef528ef405aa1f))))
(br 171
(k2 6 10 0xc5234b32b4619929f254809d277996a51cebd1de709135bbbdaa44dfe355c62ad7a3bd5a799d24f)
(br 51
(br 30
(k2 5 9 0x7d2cc9eb544d1df1d314629f6bd0c55e93e40a345ea5458992a697aad)
(k2 6 10 0xd52cc4fab4c518a812547d9ae719e6bd405aa8e9137f9c639d7a405e63bd5a444e77d87c778ab4f8b35298a2b4c6315024a86bbecab3cd7a0d))
(br 30
(k2 5 11 0x1252950620ab44d1747d17aa6df477cf45ea544697ac513e5ec749e9de8e919be97ad5)
(br 15
(k2 4 7 0xef2ccad27c951e673af473a22fb23280a7ad5)
(br 42
(k2 5 8 0x1aa77cf48d23a59ab4c523a81254718d78ca6227b7956972bd)
(k2 6 14 0xa72dca52cc2ce7a46b5452a7c4fab4952628cac2bc9192e6fabd5698a5c85a2f4fa2254a268ba3fce74467a1c51a2b471af470b1450a034dd688caf48dbe8d738d074063a29b19405aa49)))))))
(br 57
(br 174
(k2 5 7 0x38dde4f97b0b39ce91c679c05feef5297220c822f49333ebe35cb9294ae2e58afb)
(k2 6 10 0x4f4a9961bfae29ead74d17a7fa166adf4809de5ec753e7789f8e91a27d5a2cd8a234a54092a38c8591a8cbed7b6f59a7d5a778b36a89f2b63a27d1a4748d4090b6292a38d0b3cd7b57))
(k2 6 9 0x8d4f51d2b4ef254596625c98abca7a256f15f6c2bd14d4fa7a8e9de4aa8683c3d0b3fd2535c73bed7a0d))))))))))
(br 66
(br 94
(k2 6 10 0xf1131788f1aab8ce70c96ba3ef31c6ff3154375a82649c251dfe5f8c573c1c29616759557f9722e51a0faff2e58afb)
(br 86
(k2 6 10 0x11958bfc85a95171fe8d18f1d0cb5888d5596662a7ca08d258a524694ab71fe18e8d1ff297db3c4d9c6808e36384dbfd2942df63ae2e38e06284da1a52ac9)
(br 82
(br 158
(k2 4 8 0xa13542d2ac17556b313e57166732e4ef)
(br 146
(k2 2 1 0x555435d)
(k2 6 12 0x5ca3446a842cae4e9468824486d0ed54106aa0511a2d0a1809745c8c3748da3c4822850e224ba4d0b6bc662b2ac2016bac8850db6aa3c450d548325d233ee9a28555535010a8a1a86fa7d)))
(br 98
(k2 6 11 0x575c21693e8d11a7085b3535450966d6b3ac697446934ae9f446ab25c9193e861a1e5ba34c9b68e12dcba3fcd580d343fd32649aa3691b3d)
(k2 5 9 0x2ad74c73ea9a2693d46a8432a321627d5093d468a140ae450b243c4fa4f54299)))))
(br 75
(br 54
(br 129
(k2 6 11 0x5ca346aaccab324a1264b10ae54d027f9726a95658a94628a55ca545c953448fabd0a5268fa508e21796226a83498d53a912ad)
(br 153
(k2 5 11 0x7d93f07254e138ce73a427e0e71a268bbfc5ebcc569aa4ac046a8d5859e6ef)
(br 117
(k2 6 12 0x172bd234d52cc6abbc2cd02355dec50a55ca568688a16809f66a9fe528d52953e355de222b94ae1c719aa27dfe2248331a26ad)
(k2 6 10 0x12af339d0719efb1f6bd0e34fa2eff7daf5fe958bd79a2e408cb4f8fb3cd661318a6aa9eef0fb879ce778e3858bd255fe2ccbd255e65b))))
(br 18
(k2 6 11 0x174fa1f69ac51d44d2543bd8a4a8c68d142254b91f51a2e4ef9e8659f53e27cbaa50815293f1d1fe67863648a52c9de59ab44698a568469a4c51f48920eb92772b9e8f1216fb32662bd)
(br 24
(br 94
(k2 5 8 0x11f3c4ff81a866198aad8c395a170707d6291a44972314c6fb)
(k2 6 11 0x176524688d7085d5288d0eb142958a4f9de59cf44f8bad50b94a8c64f96613e8d6a93446c74629325c91a3153e314b72e45c9654a2e52a7d1926ab2e3acfb528951d8e331895294b23262677966ad))
(br 33
(k2 6 10 0x25685bbc56acc5298a950c54a83b4f8d559c3c4a8ff4f9d27992377ccc6baf4fa7192a3bd8a568e3808ef798f35e9d2315cf03)
(br 9
(br 129
(k2 4 6 0x294ef5f93ed523ab311a951dead1f68fa0ebd)
(br 153
(k2 4 6 0xb92f4ab0c6ff1645ea042adf67999695)
(k2 6 11 0x9532e5631a949f2cc59b545c9aaef13b7daf4b37da3e839d280917798fb4f8d52e5df6f2cd5a4097a4aea631a2e2cd3e79885b54b977c3c4f94a7793d5988d4a8fb568a7bed7b7b)))
(br 15
(k2 6 10 0x952b48f9aebd1c69f12b789f6b35e9e64fa0e256023cd0259dec799aaef0ad4f94a234ad4a9013bdaa2acf35e8f33bd033314a3e89eacdaa1f63a3551a2352a3bcfb568d73ed7b03)
(k2 6 8 0x38cc532c8ba044698aef0c67fab42ad4a65a543148d7d9c273af45286b4f846b14c61f5662352a3a4fb3bd5a3ed1f41d7b03)))))))
(br 93
(br 54
(br 45
(k2 4 9 0x141464e748cf31ff1344475c2cef1fe539cefb)
(br 153
(k2 5 6 0xfb2f47fb1462a03171728d1954a953bc779fead)
(br 189
(br 18
(k2 5 9 0xad3149f202d5202811f6bd42ca691a6a95a5ebfc7d9aaf31f6ef)
(k2 6 10 0x1073ed2344c75c447dc2c29d3e5ebfc4392af37d9ce2cde683a2e5e9172f5fe41d013ccab3ed3e3edde3120e8c9ce799de2f5f64f))
(k2 6 11 0x354b3102c53bc9ea9a951fe77ab47d91a64af4529423291aa5314e34a9174094d6a923314fb4f8c53ec894957b93))))
(br 18
(br 153
(br 45
(k2 4 8 0x15318d2aff3cc8112a52c047da7cef)
(k2 6 10 0x18a5d1f462a0462a341f54a953bc859fead2bea0a32d5322b08c998a4abd2da8d6387d2352a8e9de1f6ff5687db14529747d4753e41d01205aa4f5614957ba5))
(br 189
(k2 6 10 0x3e91a952cc5896667ab4d52c292af491a0ea09f69f1ce79a0e8b91141cf34a84651a952f5fe41d013ed3e1f17eef1e65ea22859fe0fb0140846a94ad4a9de5b)
(br 15
(k2 0 0 0x0)
(br 201
(br 120
(k2 6 11 0x4097250b151d0b32e9de4f8e91769a1f50246a9462a7a950ba43bfcb135463638b25992aad12a6295abd)
(k2 6 11 0x192739f6c547446956738c7648a13ea943e91a951417fa02599dead27a3fec292af4c77f93e4aa164054a38de65e8ff47df6569de5b))
(k2 6 11 0xb318abd234ad1c2ef1925091a3ea7c56a9a628fa5ea547f98a859e63160242d5a5b23279b54a5a693e469664a97a2567a2f63a3fd5a2b5aaf1)))))
(br 153
(br 45
(k2 4 5 0x13eff45cf30e37faf4ef)
(br 210
(k2 6 11 0x3151a2e8a53eb1c639fead13d5c9fe8d528cf3fd5a3ea547d9de5698c628fa81202d52daa688d9e8fa6aa3a9f1f6bd)
(k2 6 12 0x7d2344f0fb7fb143edfead0c72354a451f6ef0c54a8fa2555a385de590fb3254a6310746a045089a254ba8e91a9f28291a32d520e7fa465589f739e6bd)))
(br 189
(br 45
(k2 4 5 0x1012ccbd17afb38dfe738b979a54ef)
(k2 6 13 0xf33fd5a3e91afb12a46964632047fb1473c5cd51f6bd107465fe749f69f11f7da0e8b91141cf34a91711a499562388d4da54637f91941d013cce73ed3e1f17eef))
(br 15
(k2 0 0 0x0)
(br 201
(br 120
(k2 6 13 0x438baa689ac513f5f555175f55d3bca691a9f52a7a7d1538097246c746291a9ea542dc91bfd8e5992aad1f62058a1c55abd)
(k2 6 12 0x18a73bfca520ee91c6f31d2ad2f4ef27a5b47fcf4ad5297afb7f9726b9d25ea162f5e66a8a5324958089dbfd0b628fb569de5b))
(k2 6 11 0x8bbfd01172f33bd3b599025ea7a2e91a10244a949b2858a3fd5af1112b09369597a71a0e9f1e22f58ad5)))))))
(br 63
(br 54
(br 135
(k2 6 15 0x4fbfce93bd0b3cd72559c67f8b3408a53e91a405aa30ce32cd8a8b87fa952a4a4d577decbd10238572559fe254bd719aaeb0aab1652be8832fca15c83b2b8fb559137f8bf15ac9254c5719ab03)
(br 195
(k2 5 6 0x67bedfe8389f7db248397e55d04569d29ec8c6297ee7)
(br 129
(k2 4 6 0x404ab57cfb18ae71aa73afc7d9d323)
(br 183
(k2 0 0 0x0)
(k2 6 10 0x354b33146abbc950ca64942ad409aa778ef629233ed5a2fd660dcad38d2a38c953a4f33bc87931ce7faf43ec95192bd1f7411f7231587fc8c5fd04a12ac7fbecaa504fb324919f6f3098c52fdcf7b)))))
(br 42
(br 129
(k2 6 13 0x24ac912f6497a46942325115fd54839d2e71d32319e889cefb234e911a950341d11a2d528ba628c53ea3a25464a6c832acb35684a8a4712e57b0f)
(br 117
(k2 5 8 0x1744f9f4529131d1728d27a46a55fe8599e6aa2e77966ad2161e2b32fe0e7993d7f9aebd)
(k2 6 9 0x2ccf33fc63205172027da7c62972ef2254a1f5aa268b9468a54063a2948d4a8953ec9f2cce93bd5a5b12b47e1e85a0e16dfebd)))
(br 24
(br 129
(k2 6 10 0x4695aa0b2474b9c6bc8c679cefb28257d92919ce39df65b0eb2feaaa0a46799cebd2823cd9241cbf738ef918cf39df7a518a2b97a24abd408bd558b9569137f8c945cab42dc62ccb9315ab0f)
(br 117
(br 135
(k2 5 15 0x14a23a7c274ac4fa344512a5945cb314e598b2c513e63204ef27a77b548fa6239e0e929aebd)
(br 195
(k2 5 13 0x2553e5ca952b45c56acc7fa2ec51144a9643e98cd511a811aaef143839aebd)
(br 94
(k2 3 5 0x7897f0716cf320eff)
(br 189
(k2 4 5 0x27cd51f6b32045ca547d9cec5)
(k2 6 9 0xea52a7c59b54811f6ef0ff56972951ce7d9fec508d62a9a6aa7a4063a27cff42c633bcb356bc4529666a902355de2b4c94a8e73ecff628ef0fa5991aa527a954747f93e59ab5e39f)))))
(br 45
(k2 6 11 0x284fad52543fd728d1325d30cfa319024f87d4a85a315012e8fb46a947da16255c6599d277ab479a56929ce859febd)
(k2 6 10 0x32b545ca351d1d45d1266196655a16a50a5468fa2ea5427dfe89bfd23355e27796674ab4751748d4f87d9c69f628d53ecc5598c511ab94a89f13efb2cd5a252bf2e5df7b0c542cf341f264f5febd))))
(k2 6 12 0x41d013cca53ed3e294d5598ff4a89f3ecb3569292e5de3fd7b7b12f2feaa3be4633df6314bd7385d4747d234468bac5254749f677ab479af61f03))))
(br 42
(k2 5 9 0x15552d34d52031d3fd1a448ff3e9ae3fd0e5c84692afb2254aad1568f87b719aebd)
(br 18
(k2 6 9 0x1f69aae8b946b151d256228eafab6a9a3e8baa523a529723edfe3e91238cab43ab46b8f1629723fec2bd)
(br 24
(k2 6 10 0x5b5728d11eb294a9a469f480b546adf4809731d23a554637f8c96b97232cb32ad4a4d4a5474cf3549aad172569ae50d0b386aa3ee4a3ed8abd)
(br 27
(br 135
(k2 4 5 0x1f48d29ad54744693641ab5317daaa629aebd)
(br 129
(k2 4 6 0x24abd12aad17a7d14a8d1f673b148ca02d5)
(br 153
(k2 5 8 0xa55caf45e9f56d25474a34b6b14809f67fab446ada8e9255e8e33ed5ba5)
(br 201
(k2 6 9 0x8d3543e91b6d474859c677ab43148d7daf51a8e94a236fa464fbb688d4a8e3628e73fd7ba511a6aa3a3fd0b3ed5a47d7af1)
(k2 5 7 0x1f6bd5b4951d28d29a7dadac52027d9fead83ab5f68e9d250e023fd7a2f5e7a5)))))
(br 33
(k2 5 8 0x11d469064dab446df43e91a78db433c9a951aa529cec50f3719aebd)
(br 21
(k2 6 12 0x4054b4d5f51d1f67faf42952948df6ad1fe73a2285a0e7495348d437da6cab404e33a50b17af30fb7f9e6a52aa8c97f0799e94f111a6aa3a42cff38ce9568e32e4d73157b0f)
(k2 5 8 0x62974a6b551d18dfe94a3a6b97252ab45c95a5f98abd))))))))))))))))
(br 142
(br 128
(br 90
(br 152
(br 76
(k2 6 12 0x1aef139c61bdd1340c0b4d539d664fa6c5698aff05d5995a8198c4d8c3599b438936738713c58630cc2a9065649aaef1ae44966a5)
(br 100
(k2 5 8 0x26d3d2ca14771b4568fa42a6c7d29cc5288ad29cda9f10a3eaa457dde89)
(k2 6 9 0x7fadc71b0ccf042d516eef2946a842e715ad52e5e227dc6355ce39e0677d64bae1c56d4d3e0b34b9c5aa39e061a8d5529de51)))
(br 131
(k2 5 9 0xcf39cb985a7c42d3e8140c44c997399eb313eff25a4cb8c9ec5c85a2eef)
(br 159
(br 89
(k2 5 10 0xd544ce306a7b4ae960d5e2d09370d93db691352eaa38e5af312795adae7)
(k2 6 14 0x10b3fd1326c54aac4f9732b26d068984da7dae35d02f309f4db9c4f9767713ef72866ba6e9ec5c32456cb4a1cdd3ee308dcccab5ba565d9c638d0b6a93735de6ef))
(br 187
(k2 6 13 0x136a942932d727c79a9c5c94ecf1ee9ac0c81a2435d3e40dce3b9c68bb04898a5529568927a2f14cad26de649dce44dee81937355c6b31e650cb38da0664a16ef)
(k2 6 11 0x24c9959a5af33fcf7166e7059bcd726b9367f9ce9f25652a252b2e566a7a262cf4253d4e1e66b2cd5a2367be4d96cf)))))
(br 82
(br 120
(br 86
(k2 5 8 0x324c704763bcca6b54a290b216f36394d6a9f56532464db5165c8bb26cab28d8f311fee91aab3)
(br 77
(k2 6 7 0x33dd24297379102c374966429f45ca8cb9428f720a263c984c333dd20f5462767d3c87d368b33dc9a99)
(br 89
(k2 5 7 0x46d434df2e892e7272cb13167448da2249a29e1493927bcada3ce872b)
(k2 6 11 0x1753e88b1acad13226852e57753d853b94f3eb5c2e972651765c46b9a572e90a6b0cb72a5ae1a65689172ef0a6bcc993c9d6898bb7496ea7))))
(br 115
(br 89
(k2 6 11 0x49c6d03d31d4674d543ce04c898a7d1465c98e854dd753c81e9e5d20f23d145aba5079428a2150891f4f37d2ea26f2b4bd072ad332d)
(k2 6 12 0x4eca7a0e6aa6ec528a81a65867713307132834ec7562cac136c72358a418ef130832267941d2e1b53e3a4d54d8853a6aa968772a49f46ae47f97289116305e68197222d56408f35d9033ce26a7))
(br 100
(br 170
(k2 4 7 0xef3e98a469e513334ff)
(k2 6 12 0x5cecb1b54c2b516a89df4531ca295695976368b2073b7785da8a2619635d574f19655cc481a0c32c4dee3bd9b5f1311d767659ae62bfc899863fd2b2a5d7371fe4fa8a81a6f4b))
(br 165
(k2 4 10 0x15ac72cca97999e61a168ba363a5fe4ddd6ab)
(br 170
(k2 4 7 0x3cc799df1b9baacff09ba6d56eb1828d236e9)
(k2 6 11 0x4f48da9ea9d943a432d0ebe46a9f4511abed64ad799960a8b37b934ad558f32acca2b42cd5aab3c90b4accb2ad062b54d3cc9f468ad32cd72cc9f758ab095b1eaeafbcddf2d))))))
(br 98
(br 115
(k2 6 12 0x4dd168d13745d54814b5663ad4e2cd8e6a9fe9911a7fa7c3068aaf13141ceb7f8eb9baaa4b58ea906aa15365794e2051a5488d5553eb9)
(k2 6 10 0x17eef20e2351b2a4735f92d2351b7bb0c32cc340a6e778a6d14a2d7c40dbc95cddd675d353108b75a6477c1c61bdc256eb459dead8db24146afbad528b8a93265a3256e3251aff17ed5))
(br 106
(br 86
(k2 5 8 0xef15d3284cb8d923ccdcbb31e622dd2e26d6657bc49b992bf1662ade74b)
(br 100
(k2 4 5 0xbf1ac655f94e2bdde99)
(k2 6 12 0xe713640a6d552bdce39d4e1e53e16642881aab9d2e2148b27c979bae43885555f4f1cef75f8b33e8af39cca991365549b99532a58997399a64572ab06d268ea3e967538ca2fddef1)))
(br 86
(br 154
(k2 5 7 0x12da19d698b243299f0b156ff2862ae6ef31d6bf)
(br 162
(k2 6 8 0x1945587579bc4329e34b1e28d0ff5593779a26cf0caf31d2ff4b8ab2d2fc5350a63ddcc133c849feeb22ca935aae85b38babac53a248555e8614345ace7798154baccac9)
(k2 6 11 0x4996e67cdeca691fe9883ae635f2be759aeca2dc6ba1a96c90f34b8975b8b72ad8f2d09bbcce996b3c2cd574b1568d0debfb29d43acc72caff3a8ff26c7d61592f1)))
(k2 5 7 0x2e43a4a93aa9b0baaafca28aa9e632aa4eb2d04dadd0ac9))))))
(br 116
(br 94
(br 131
(br 115
(k2 5 7 0x2cd86c395b143156723296a31febb1171b146a5912629170b)
(k2 6 11 0x3ad5f4aca950e1646a34c7aa8973289f25cde53555294f242c8d41842c2c8d554a52a6ea12ec52570bb2c8c2b9869588b8d854b0c47758c35991b49a2ebf113679d70f))
(br 127
(k2 6 12 0x2e69ec8c9aabea791a362e6163bd3d6713d91b8c54d2338dd61d7235585694eeba5cdc2e58645a165d90b559ae2adc72b146116a31470b9188b30d23968f149a1e3c52d5d8a3739c713)
(br 123
(k2 5 10 0x1353cacde225e8239e6e4693f9695791c4c2e6172b2570921271a373d)
(k2 6 11 0xa750c50e6230ce31c6b91724bd3d7e41d0c27e855ccae162167a8bbc446d2343d455955575cdc0a32dd4a49ab616889c65396713))))
(br 82
(br 115
(k2 6 12 0x12b4dc2c4dc4c9f4c5134d8ab9b9165393eff2269199eb3217172870f26f0909b44d8653862cdd660f47913ecf195172357307)
(br 120
(k2 6 11 0x1ff1353cef4dadc2ed6ea72bc26d76b919eb3022e2695aedfe8b9eed71068989fc4cf7548831ef136b8899b87bc4c4dc2d2b0397f8825061626e22a92569f5c84dc4d66c3)
(br 135
(k2 5 9 0x17684a5285b3d174451348d3145a2e4f8eb9bbfc3ad16ab156ef)
(k2 6 11 0xc318697226f729a67c2c30d8a19a5122c60d7ccf468abd048d54bfc7fa26859deb7186505532b549ae53d4f2311b2b53d52817f923116ff858838b9372b48126ccb848a1c2566425deab))))
(br 98
(br 135
(k2 4 8 0x2ecb32dc8d3acef4245bc2c9f)
(br 115
(k2 6 11 0x1324993f07504ff20e8144451555528bb0c839770b226f72262e586a5a869d8b991a2e297074ae22b3)
(k2 6 8 0x17eeb216f70bf44dee446462fe162649ba048d5166e96853b692d5ca5e0ec313e1532d096cad6e9f31d2eff)))
(br 86
(k2 6 11 0x48c264ab458ee22de222e8a752a56e4fc2c91c1c858a95d9d45d5156e3493e256ab2658e31d1a48d0f2ad9eff)
(k2 6 10 0x4d994a728ce35c89aaadae2ad9644bfc594ef3a846cf66aaaaa47fbac4c98609bd5585619d55307)))))
(br 120
(br 152
(br 137
(br 106
(k2 3 5 0xad7ba1ebf29cb3)
(br 86
(k2 5 8 0x43cff192bd5ea4ca65ba14429fc35d32499593857a751925bad42ddaea5)
(k2 6 12 0xc92f6ea7d2a4649755e85ed64e11ecc35ca1455d923aa245ba733945874a90e5725383ceb2b942857deeb95997577a9443dae3e97a9913217ebd3e97271)))
(k2 6 15 0x152ff2dcb53ccf745dae892ddfe549c6a19c2959e65b6167bab43e95ab305b952ff3dd1752a1642d5a35d6ab9056b8e1e38d6a7bafc5284fd365fad616709ee42daa5cbbc1fe85569decb))
(br 158
(k2 6 10 0x50ddeadbaa1477ad4324bd42a8a48d3f5ac4c38b54324b93bc89879ab1b0b5898b5468d7448b9879ab11226324b956996ff)
(br 188
(k2 3 4 0x8895a71d552b)
(k2 6 16 0x10b26a5acdc2d6172b29414a5c8b95f9d70ba1a2215a972d423a967eb916eeb172a704b9d6ad85afcb3898b7bccff9b8b72e4a544996226a53fc2cb137fab5ae2f44c9e642d626497aad445c755))))
(br 132
(br 158
(k2 6 12 0x15af33ac192c513ead759ee7fc1c17ae73160eb917e27cbf62a1e0cb4dd92eb3dc87bcd032cd5ae308dcdd41555454d4b251482c92bf1756972385170eba19c683b250f628c92ad4a14a66c3de6ef)
(br 98
(k2 6 9 0x3deda6aaf23ae5681b8c4ddc6ff0e1aa887bad8630cbf45eda648c97fa070711a20f412bf2b22f37b6907878e112eb757c85d1c64a165127c85a96aaef)
(br 131
(k2 3 6 0xc94f9c2ebaa9fead)
(br 170
(k2 6 13 0x9fc2d9293a1e25d0f96ab56b56bbde6739fe324ef758b93adab370a192ec977d3c05bbacb356d0ddebf1decb11a891aa3cc75bbccb2eb232fd5b2b15a1e685ab5033ae862e4ef3ae56d7)
(k2 2 2 0x56cad37)))))
(br 136
(br 98
(br 115
(k2 5 9 0x103206a522cf7bb8a7e1566918b383c4c3fe0f2b)
(k2 6 12 0xc913d27b2341dc69eafd6d57cb5152c97f8aec2adaafa773717157d655467b2389bdd2b40d1b40d374ac8325d6e2fdaa879232954f356161c295c8d0b83885d54895b592ef))
(br 158
(k2 6 10 0x10714a5a9de79cdc759de3bde71b1e65aaac6bbfca79fe4dcb35297b13156d707d89ad5e6214af93b918a5739ab137b8b3196f72576735ce33fe0e9fa1e55646d52d4e11aef3156bf235deb9)
(k2 5 12 0xef2266a8b54fd375154b13256bd2569bb5de653e0644dff55137aab8c2965707)))
(br 131
(br 117
(k2 5 8 0x4dd5b550bd8dcc4d528e45a9cb3166997396b51d2e2bcad64845a9e1ec5)
(br 119
(k2 5 8 0x22eaa4accb9eadf2316aad4a6aa64a6291c2c64a7cafa8317)
(k2 6 9 0xf74dcc562cddeeb55abdd235c89bbdd236a848d6af72368b3d02ead4815c96b3dc933258a56db43567aa2d54898c53cb22172e748e063defaaa99331)))
(br 119
(k2 6 11 0x56c3c6acc4c519256a568b1e6aa5ca7a3166253c3cd74bad56470345c31541b6a565691314655c8c9faee91b14629ec56baeaa31d8abf2e50f2ac36ad4c9155a7c8c62b36630b)
(k2 6 13 0x3dc3de630b02b66260c3d72166ad2e48d8b55c8ad6acc45ad1640a6e26e36c57b85c9378b5bd2931d664c54e67b9cad35e060a762c3d0b75c4ccb))))))))
(br 106
(br 128
(br 166
(br 120
(k2 5 8 0x45c98c6d3525653bcc4ad7e62bbc81578a59892b61c2c53d1b4d8ad2eca7958ad30e0eff)
(br 135
(k2 4 6 0x1872f4c57261c2d0914e5dbfc8da16cd)
(br 140
(br 167
(k2 1 0 0xb9)
(br 121
(k2 6 12 0x3fd827d28a7f954649fe690d246d14971b5025acde1ee6a2d73b1c96713b4bb8dfeb90b9468b93e8b950966c35dc12f8b9da5e29e8709)
(k2 6 12 0x13e62e7e9798725e56ff46d033bc22d1a7f9f52a36ae428b049fc25c6568af0475acd34555509668b3ac2e39dc2c38e76849ff17)))
(k2 6 13 0x10b4cd1b40cf74ed35325173fc27f0b5fb8c4d94ea8a869abcc1de4ad4ef364d7c799de3ce96afa2eab))))
(br 158
(br 139
(k2 6 10 0x57eb7132b78951c45cd5770d7274ecfb5bb397313a1b02bb99a1dea59391b1e75f39e6265135ada9638e760fb895d8bb44d0720e8b56d3bbe883df72b571197192a38c8b9ba0eff)
(br 127
(k2 5 9 0x8b2ece312a45cec5396b3527e324a8d21f56a879ceb9116afa769a92aad098a6a8b899c677)
(k2 6 10 0x9b4ec9dacc659da9f0317347207434cc98cac9daeee3199da3689a266694b3baf8a59a873a6b130ad59c64d249e7227e9ba673541bcc57e269da0753)))
(br 154
(br 86
(k2 5 11 0x9dc2cff173374253152cca1956a25d092ce324ddfe4dd4b4654ef317e8793764966e3)
(br 38
(k2 3 3 0x29545d08d2b9)
(br 70
(k2 6 11 0x5755512a39ebb7108b329a5722e2b92fcc584b0aacb043b9de4d92a53a9440c2055b68439bebcc81d64ff5cb3d3f)
(k2 5 9 0x25444eeeb319295ac8b9428c9848655653267b046497e78a975b0b32ed3255582215726496b31))))
(br 170
(k2 6 12 0xca8a3ad52f79b34a39fe26cbf3bcf6abc2d5f54cff4bd9a42f1b4509ca344d94e669c6c1cbc38c9b97ab2739f55311aff5768b7d)
(br 162
(br 102
(k2 5 9 0xef2162cd1b799174b2ad2b97aae9d94e8b9ff37216bf22f19)
(br 86
(k2 6 9 0x4bc675e6a72768ba175d28eac95997a172b27685a568bdc4c3a0ea5abe9ba32ff4bd13ab89753cbde629eb24bea629e7644d3b4dd1b38dfe52c779e357466177d)
(k2 6 10 0x52c62b9c9714295d2f269b8a139efa45e6218ce75ab047bbc49bd6cb9a6ead99e134a145b04ad936a509b8526d4a538f64dc97ada549ba32c2b3c8bc1efa17d73c2d2f2faf151eb28d)))
(k2 6 10 0x30b0313b3ebcc98d4c4a8fb0b3129dc5caeac2f39dab2a9a8e5955933d51978658bab4c19c6566762b53128eb512ba3cdde65762ecd))))))
(br 120
(br 119
(br 133
(k2 6 9 0x12b5f65656a3270d34464c5a6afb5511a56a9b5d29b3111b352624c498a868e51d2a15ec5649478c850a949f8cb615e519568c72fe572d)
(k2 5 8 0x91a1e43e269daccf715aa323691aacb7918ad558c559a0e8c8b789a22eb))
(br 131
(br 86
(k2 6 14 0x9b57a9a63c2c4c545858989ff6589aec85c6c216935e9922f499bfc935dbac5e857a8e5faf5264db8441a7c3ae8b172cc7f8ffbcd04939c289a7b2928a5da322ca5da2c6327e7a4c61723)
(br 98
(br 166
(k2 4 7 0x2a5525f26c8d294a709aa11d725)
(br 146
(k2 2 2 0x95c4517)
(br 158
(k2 5 8 0x89c46e228d14a2ca494905811525e95531256e1)
(k2 6 10 0x619d4bb27c4aa8a0ef45548812a84d508bebc8924112a8bd84a15285ed96632d1764f92a7d2c2ac97a5d8b45857650a965a2c345ce92dc8b0a596328d))))
(k2 6 10 0x61a4abf0d2a92bf45599234a686938952fc7d70cf45ea2d4d61d1b4b6461430b5fcc45a9664a94222cbb919371902ee4667cf450d35664988b4d9d6a7)))
(br 89
(k2 3 4 0x226eb4658b0f)
(br 83
(k2 5 9 0x9b98cf52324c91a8e2644dd69289ebaca344e32c5)
(br 146
(k2 3 4 0x4ee26c545d11)
(br 98
(br 123
(k2 3 5 0x4f592569394dc4d2b)
(br 136
(k2 3 3 0x2f33d9fc4d23)
(k2 6 11 0x619772b10695a0d3625683a192b0b1d73745c41c3c216c34ba62bf2462472d25aa519270b43317f9d615b96a95233ad852cb1925b3185c4c1cce196828f22eb12aa544d311d651d6e8a87a7b1f)))
(k2 5 11 0x4f4aaaaa8ca8f2d988ad4b89fc4e5630c5ea0e9a1ee3f0b44498a9b0f)))))))
(br 132
(br 113
(br 121
(k2 6 11 0x6d9bcd573552ab4d11a98de491d852d12a3044ab269abe8c14694507dbe91a4186dcb88b4d5cc645592d4dd2e1b6624c566ad21e33556255922cd5b25)
(br 146
(k2 3 5 0x2552d75c44ad41d03)
(br 127
(k2 6 10 0x1551559bc8c62b242b54d64a5b3113153c3c4a93e25c8d9d92d28856cb4c64ccac668974091a4ad54609724a9f531a693b585555365a304c52c68b19)
(br 129
(k2 3 4 0x9b993554654d)
(k2 6 11 0x4649886daacd5312467d75d7475a624a88baa9174d53e59ab4cd11762897254b92dec22e50b1234a95a59b144aa2f1917156cc5d72d0c394a2e91c1c5557243d2345e327b875cc55a3ae0f4d)))))
(br 95
(k2 3 5 0x4b4ad89bdc64c64e1)
(br 98
(k2 6 12 0x20f2d1eead5747bc0c061a2c655545a4a5990f5e967555e5314ad2544d23246c915e4a9465c95b199682f4e659a272d326baeb)
(k2 6 17 0x46496c656539c8cd1496e45851cf791ff3143dd6819eeb91fead1d75501e7234693573d55615c82b745798f3aa8aacd5ce858f3b2a06b98c83ad1a879ceb93ce5b1304ede6e743c73c1cab5c95b25))))
(br 121
(k2 5 14 0x14e2be168d1b53d1f5728ba262e6064f5662558eef27aff1dead)
(br 136
(br 98
(k2 6 9 0x29eaac1c83bdd2b1927bc4c839ef2509344dfe92b9ca2a9e9da2627c89b0e8ac94e5ee0b341e270373873c4c83b8d3f7fcf49197ebd)
(br 92
(br 119
(k2 5 11 0x5555d13e277235564648d675f2bf9310f2bbac1752e5a9060657cf485cb49e93f07)
(k2 6 10 0x4e6071343e7aaabad0b08d89a8ef721f251ce7fcac7bafd1f17a0fa75b845dacf5f1d7512faa0a1e5aace7a2a2b396873cf63f07))
(k2 6 10 0x39d67074ad1f44c4fe0eef14771afe538c95fa72f70faff20640c7d43c4b59287c2dde41dce1f5ef2510749483c2dde10f4b52b0712aef759ff55)))
(br 127
(k2 5 9 0x246519765b93e56b1444d8a75946a722622d3675a0eb92264d95b03)
(k2 6 11 0x51c9dd3491cf46695b35778b373935556260bd73cd53b62c0c40dd7172064d5de92a5b0f08d2fc7d14d57a54a6ac496ae45597ead779cf0b)))))))
(br 102
(br 132
(br 146
(br 121
(k2 6 11 0x4b5379692d5292dd2bec7d94496a22651657de44aa8f6968da5554aab2b2564f6a694db6a6aa10af31df641a869b936e712a509366795a779c6c9)
(k2 6 11 0x2165b992ef38c5e9cee94450713b9ba4eab21dc2444ad43d9e26ee1978a6b8452af452b2489226cf858a50cf509075fb251173bec3ed4a326b301))
(br 154
(br 125
(br 86
(k2 5 11 0x1b682a9b84b313d7fa952f33cf313267c2c4f5c2859feb1123a089e5399ec9)
(k2 6 11 0x13129b194f446ba4a5418e2428e94cd54588b95ea22d711a50a625e972f30992154238e3208250a55314667ac91c2c5))
(br 119
(k2 5 8 0xe123270a5d3114b0b56a624653150b24589c2899ec4f55a63a625cbcc70a528b94ab3)
(k2 6 12 0x117055d6e6e25dc7374b5237482adc68d2c632ff196e110374b9c3a6333118e9b89baacaf2cc9ed0c88ae464cc5c6f321e648b95e98667a5291a16889c23a5cf13)))
(br 158
(br 98
(k2 4 5 0xb77093ea0bfc7fb0d29)
(br 82
(k2 6 10 0x3cdde8bb24cf156e154ce716674c445384aabc4aab4bd7d87db260238596ff2fa3fd9356e8288cdd29)
(br 74
(k2 5 8 0x6551a79b0a196ff708ff386763bc998bd34125924c97a265c36508d32464b86cb11)
(k2 6 13 0x1d28d2c547534b946d04992f4569425eb25e65054d19258d95032f5fe8b8ad2e65288a14468a68b194a823cd294cd545faf50a2b5c2889542aa64d94b2a65174450b85))))
(br 98
(k2 4 9 0x16eef4a51141ce316ee9295011c2fb)
(br 82
(k2 5 11 0x14d7d9df314a4fb6457148c77bccffaaaf23ee62ad1ff01)
(k2 6 17 0x594449d263a9a948ee4a5fe3cd664f9dead3a6aa3fcb2a16fb3bd7253632809d45c95574e54989142843daac991853aab4a68f73148d07648e9a084dba62242d7a95))))))
(br 128
(br 100
(br 121
(br 146
(k2 5 8 0x97d95891756563a3645d4755a949da2e631d7950691ca56618f74d23e9da2f3f)
(k2 6 12 0xa5317652955ab0cb496ad485189b290b5d10a5292b4d654a6a7b550a9248bace94d3bd2a38d0a15c1ce376515f32b17772ca830fbb2abc2b9067d87357c2d5b45))
(br 139
(k2 3 4 0xa2a6e92a1ee3)
(k2 6 12 0x1df4b04a926c218e71d5d2b568b29edd72d071d16c355055cc6ca9dc949398e55bec9696ab2cb551574b0d55c638efa7d88cb8cfba68b095ae3171b0aa6fb2374da2bfc4b4a2ced5585a9a9299f2f)))
(k2 6 11 0x95a866e55aaa225452856af32dc31cff42c9f95e8dd15f62ae5662bed474bcefa295640966639fef31e6c396d349b90b7daaa3cc85bee9a5652dbe8ff4b6e23cc7d9e74db2b3c5aa6f17))
(br 116
(br 119
(k2 1 0 0x129)
(br 127
(br 154
(br 86
(k2 2 1 0x265f6a5)
(k2 6 10 0x9fbed1955d4daa9619b881d567a831965e93d55a32d714b4fd07618984a8c350a36322f5c627f19a79196b913464eb399b95e4a9724dcd66b93d418ee234a18c84c86d5ec8ceb2954e9f))
(br 150
(k2 6 10 0xeb0c383d34a0df420ecabed7d514a919585c65caf45baa2a296a62ca47187129a5455d7cb795a1e256c3629962ddaf11)
(br 162
(br 136
(k2 3 3 0x106b519541)
(br 94
(k2 5 8 0x75a7d2b5aa329512b5523657ce45a9f629cab919d6e342c6930d654187199e564fa243491275)
(k2 6 10 0x56c4d06a68ea4298f41959412ae8e18f2b22e521ce55a074141d3e9959439cfb27f13207372ae822a56a1cc391fd4222e52a5)))
(br 82
(k2 6 11 0x504836586562aa4cb8db0ea6a7e57a7ca0d94157035b952469428b1035394b6598b111172905b9454ebd)
(k2 6 8 0x20729458539448d5e8bd4cd54545114f8995455294dc5475552b43cd75ead44c84ace616a3586c5)))))
(br 129
(br 141
(k2 4 4 0xc32ac61c8d1720e98a56e7)
(k2 6 10 0x2fcc3adcab45c55d255bc2c29d3e2fd116ba56bd0e795b0c48c85d068a48ca55157d8888595745a68e74464a45d2342e6a85a0c9f29b2b30d2309acc506a394ae717ed745d7b51))
(br 135
(k2 3 3 0x33d0739d0b)
(br 117
(k2 4 6 0x11161c1c96c5cab2dccf)
(br 139
(k2 2 1 0x4f4d7)
(br 131
(k2 6 10 0x28aa13ec5296ae328cfb5e8bd678bd94c2c5ea532d085a52b2af68a96b9c5a965959234ae7a5150ba39af11)
(k2 6 11 0xcf39d234d5652f5534ad2373a228319e7392b09aaf6aaa6cfd6747d070b1ce295230af85a32cf9ace4ad))))))))
(br 136
(br 146
(br 125
(k2 6 9 0x75a1f2dacb4a2772dc894d4ed6b2b0714d57ad702ba54c7599366b8ab2c572f30ab348fa718a9328595290ac9)
(k2 5 11 0x16d96a825cbcd0f2fd07145419ce55bac4dd2d6b9ce70a0eb5052bccc76ba0ec925ae3))
(br 98
(k2 5 9 0x4f60e7fb9c46a572d96a0d35515ce8794d43dfe4b5aefb15ee3)
(br 92
(br 158
(k2 5 8 0x14eeb469625ec1ce321e559077396aff0e789a6a5a9aef3)
(br 182
(k2 6 10 0x11f0eb9a9352ce82fb4ac599d72d0546ca955165b071e7454adf671a3e5160eae94528ae74a9941e69aa35f74d)
(k2 5 8 0x4d483bac26e569abec81d15132d68a26a8d7dafab39f68d2cd1f328af4d6ba3ee9af3)))
(k2 6 11 0x5b5133fd0f385031c6eb2fc70b2c71c1c81b9c5e8bf0c37946846cacf3708e115645a7e8d965920f31845946d7c1665679b872226c415e4614c87388abba6aa28615296552166f30c70f4ace2fb))))
(br 127
(k2 6 9 0x4e4ab2c441d169fa9c91a4707116fba296aad28b3d53a54cb7da0f4d1972d056d16fb5684ad354f35057a25032569a2e865a7d5ac5)
(k2 6 15 0x11b14549d565555f454fe462ac83c8ede2b5078da5efb44c24651bbd1b2ae8a75c2d37216c705e92b457da3689a16e725a83c3c4f54739ade5363703))))))
(br 98
(br 150
(br 136
(br 125
(br 94
(k2 6 11 0x7f8ae3d896112936babc6bb1c63c3cb31fea318e1af5342d069791abb0991c50618475294529b66a1067f98489106b9848972a63feaa97dde961127525d8e0a4833c4a20e251264e10e2b92251a9f)
(br 112
(k2 6 11 0x932d443964414588b30912a5126b3073aa9de992565da349596687873d556d5da05464b96a368e628cfa46906498369124f4f4439ec9ecac44a572526ef7a98addb4bb0f19edc6669f)
(br 76
(k2 3 6 0xf4955291a4f8faff)
(k2 6 11 0x2bc7f8ff1724cdfeb6a7cea89dc45dca42e69e5150e89a8d7297144e719454a0c28d72411af1310622444a0cea4b93f9d93f43897a6a55fea51832e2bb4a5ce3fe564ed714fa1e8d))))
(br 127
(k2 6 12 0x186e927e20eeef15d8bb4fdae4fd2e556564fc8964c4c89b042e5d261d344b82ed3f3330dce0bf330a564c4cb3cac2ee263d9369590b999d5e307054c1c9ba7d9287982e3)
(br 123
(k2 6 8 0x9f17ae33bd07212929d4b338d3e419339ba2771039a5ce32d4f161b5c53e0e4138c78a262639a367796141e6ec9)
(br 115
(k2 4 7 0x14578adaa78b332627073850f)
(k2 6 14 0x28dde849970b02e51a9f2eeb2a29aec329ec978c1c648bb27e5b95764bc47799367859555e967618619ae29592f183c4c89a560bb2f5474692e6a592f183a12e30c3554bb83ba4849c25ba0f0f)))))
(br 128
(br 166
(k2 6 12 0x3ac2a5864f95e61976951f6a321683bc461bdca952899bec9328d8eff03bd0e46c2ca33dcc352992b714f7fa5f35)
(k2 6 10 0x3ac5c5e275856ceceb3beca0f71b4cb243ac492b5925b81e8c931d5b6515b713054a1f6a92b54a609d73527d32ff2c292826a041dd82a51d236ae66a1715c9164fcd51a0a9b2a0532e7))
(br 132
(br 127
(k2 6 12 0x3a53d4d44fdf69ba56e14a44ab245855abaa0c990ec957d8fb8386120d35748b2d84e95caf459592a0a52e3)
(br 112
(k2 6 11 0x3ec8f9377dade730569c4b32f5f72931c38c2eab35554c72c8c7449554a72222555c292f9b8568e3299e8c792bbc56cb348ce6f7)
(br 133
(k2 6 13 0x1727d98e288c7d0b122666a3ae82bd1f7290e6c911a64b8c71832686a128c9394856ca4c752864d0d75a0a6a31ca34c93eef0a0ae57a648caf7)
(k2 5 11 0x45cad3bceb71a6ec92948baf448d93351732f17a649df29))))
(br 120
(br 133
(br 86
(br 94
(k2 6 10 0x226795b50624952326b6331068998438466710bf518bf499f62fdc641c5f35838c4d313ed1f465076b20e1ce3eb098e67)
(k2 6 9 0x8b8990677a944688b3bcea5862e5966228a52c9116438fa8b1168db68f798877db47747e2e4c4da5553e27e32e1))
(k2 6 11 0x95931aca0f8313f17649599a83eb26e21245cdc57b610e15d845b8506386562a5fe2948c9f6e14f8a52356e2ab775145cd85315ed342f4296b2b8926c2bae2470aaa9a9895e935c6931a3a5671))
(br 127
(k2 6 13 0x25f318dd34712b4465f761233550e16bcf53729b2b0fb5eba48cc5c53d6548d7a8ba324a6be5b71227b2351d29b8a822e69b0705daf4e214ac71762a52651af55a24694a56bd235d23a68313)
(k2 6 13 0x73c4c2ecc944e0e5b9c32312383a52c30eb73c7cacd85415352983827d920b587072b54a5b856e46c8c1d7a70c5c45c91b0c8bd0464ca4aca6289b9e0e70c6d192d689a46fb)))
(br 140
(k2 6 14 0x8111331515355ebfd17236fbc4d151b31d3139e165ae764ee269aa2e46e1e0cb9893b51dcc3ed4649e0c56c4c65a26c17f8812cdd6e1)
(k2 6 11 0x3ec282bd28b2944dcea6c1c4a54d619cf4d25d1314d5dc3c98a9a8314661a5f291295db9c89cd57a41cb94d56d4692b4a56d20f4525689b9e82ff))))))
(br 158
(br 136
(br 70
(br 112
(k2 6 11 0xa778c4d2b3fc7faec3fcc983b2c73a5703116e7328af8d8e612b73c6d3e14e57d4d5f7889b90689d552b2edfe27d2b9dbec739e31f17791a76ef)
(br 132
(k2 5 7 0xbb7fbec87adc87b0c4edf67b9fe14a7cbd584ef30932c9)
(br 162
(k2 6 13 0x12389a0683ce4919fefb0f6739647d225ee619360fb309f55e0b261528bd7fb24839c7470fb2f5fe7891677aec3fc3eaf53b7d97241d96719de9f13e4499215efb1f6e7324521456a93)
(br 92
(k2 6 10 0x591b5ee819de41dfe1ce672ee27971ce1c5865f03fe0e9f9c459339143898621cc32f69e251ff1716f3b)
(k2 6 11 0x8941c7f8f4250ff04436964c22898231aff31a735d512a51f6528a552a7e5ebece340dfe0868f9cc7fb8ca561864bfe27a9089dd4fa5b9ce6186d7fe040c22526ca3ba93b39cb730c4abfd4a2d)))))
(br 94
(br 120
(k2 5 11 0x1f53eff2bd135145110ac90c324d5251861a153e71384248391b44f9c55217d0ab90e295)
(k2 6 9 0x40c2fdee83c8d0f146c928254d5546d3e2833baf9411ec9f58646fb13ea9a2506fb38d923261e1534fbed2e3ecc932986ff))
(br 46
(br 100
(k2 6 13 0x173fd3e892d48511644a64449b445912771c64fc5c919f671bbc14a895d94e24852952a42550e5794e12445dee7da126d19489528a53e90a084511f55259)
(br 112
(k2 5 6 0x44a4cf149a542d5ce9929478b0c28d124a94a7b)
(k2 6 12 0x875bc7d4f897549031aef71e3135a8b5c8b0c10ef16193e9319428ef729af1425864ad045158684a6426ea59cec35ab2232827cc6c378bfc738e70bb7388325d863d19682a5)))
(br 62
(br 90
(k2 5 8 0x29a70984b91044f9c441649e2309de8189f5994425d612259215)
(br 120
(k2 4 6 0x13e459144b8e49515e2d115524292ac92e251)
(br 100
(k2 6 11 0x1ef1b4a47341d139194d3087b186be499539d8a528bec7bb8c899137bb9c4d8fb32c7dcccc34ace34f8e38b8fb4abfc448f73bc9f5292ae1)
(k2 5 6 0x384a53fd0f109779c3552aa4fbec81895bfc45c4eaae7))))
(k2 6 14 0x384738e73ed8239cc30f39d41184329652e164a23fd7657bed0922e6114592a51268912af11c2b51c48502c92ac90b2510c265528aaa9)))))
(br 132
(br 112
(k2 6 10 0x4dd1b4ee371764baca097e56ca49b8eb64a5c41d96ff1fe8dc650326e7fbdc4ee6e8d9733275346d757fa52fb)
(k2 6 10 0xeb1d6ad3bdc67bb242bcef64c6c7bb0c5eae471adc10ea14aa7d5f4ec529c71709f8394a99a08a50a152a7e6a81854d92fb2cb195ebfc9b9417797e3ae1e819fe235f729))
(br 120
(br 112
(k2 6 12 0x10708b83a365de0eba9ee8b2e3932eb418996f23048d5a712d47983ca5351f73b13e0929f8394d48ca38c8bb898714ed2aff)
(br 100
(k2 6 11 0xb8a0e98a26b2a8b2350535083a26593eca4a2bec548a92548220e9f254b8af42cca4fa32b0744e62ff)
(k2 6 12 0x3eb9c534791c4c0ab4a6aa5fe9d841c4cb94292a3c8a2a28b92a4793ebfee243e6a15aff0e27d0e2a91ff459496d2e682bd)))
(br 140
(k2 6 10 0x2e24c4b29f54d28bfd414d48da0ea28f74dd1b3ae0646df65195e891f4612370317a790a364a9a957f92339ceb29a2ebfd72e1)
(k2 6 12 0x2625cc8d8573a9a45e53033bcfb1728ba52a0c1c1e4da3ed658795cb7b9cc35e8e72ab652ab03d2852944994f87ba363d2b6820ba9f5a84fa94bd1c4b94680f451368ad4cd0552ff)))))
(br 154
(br 94
(br 120
(br 125
(k2 5 6 0x53d77111770b20cbb7f91170d5452a9a75c3c296c2c9)
(k2 6 14 0x98a8caf29506bb8f8bf8cc2ce148ca1a631b0c3a8e3ea1a1f174dc1533128caf85a6e94a462e63228d92e30a78cbfc85bdc42d5b4fe3f11))
(br 132
(k2 5 8 0x17923646e935c235d219572fb325254c4c6aba2897319)
(br 112
(k2 4 5 0xfb324e7819fe5c8813fdf719)
(k2 6 15 0x4dcbb8895a5e5ae3c92f53dd26ba4f0baa9450c220a9592fb2ab23216328f246a36e71c7171730f17261a22468f264c0ceb0e923633a22222932097275bec24df688a4713aaa62ff08319))))
(br 86
(k2 6 11 0xfba0a330913ef709f7da0692a953125c1b5f671c8c8d9265ee1691bae12c90eb4650b40d9277c5c8194aff0a131dfe8bc04e9)
(br 70
(br 182
(k2 6 12 0x11764c24b94bc84ca4ff272e922e7f85b010c384a6461972849fe9f12e535867fc447b9e226c648c3111ddf66190b45cc98087fbc5d2a52065f89ba19f61769531e3e9ba26294c174a22e7)
(k2 6 12 0x14ae71fef11d7014254d2ab11226809ceac97284c2c948ffaea5c3fe9a9b285725370240480d3523a28a375901ac9013a54ac30fb88aaa8ca02c9))
(br 166
(k2 6 9 0x1c2c33fc9f2b243dc27fbc478c443ba647887dbc5fe70a941e2e943d8642e0230cf188901aaa623c942a5465fe22cfb232ff3bc8cbdd0312578c45c26d)
(k2 6 12 0x27cb9555fe7ba3e81a1e8ba12a51ce7517274a167f87ba95e23c65229612c310b4250124aea42b242ccaf2d632608f22e50284887bc54ae1)))))
(br 94
(k2 6 9 0x97bec5f8930f2a57d88cd96130b11b3adc2c91d3174de0f0b57c59cbc71b253b7d9ef111d25994ae7)
(br 86
(k2 5 9 0xf1282eb4662e9da5e84b24a0beca9c1c9f43c8ccbde246e160eb649ce12e1)
(br 166
(k2 6 11 0x1071d30f3ec83a94839f48393461c05e281a32c918664cbc448554fac3172b5408f13ed921e27bb0d3f2e8fb154789b54a204c91b50b26c45073bcbf14555326227b911878f78c86d1f616e1)
(k2 5 9 0x43ce745cc342c655c214af141d511c297abea2d562287a12b2a16e11c2e745eba26f11326b27d)))))))
(br 94
(br 146
(br 116
(br 139
(k2 4 8 0xe3878eb6b982a68d79d94d98c0d47)
(k2 6 14 0x1319ac0c55c45472233b464a9bac88a072f103889d70f0b9879ce8c9f7090ab88a569cbdc7ba368ca5e8992b81b0c2ab357db3c35e0641a1e73a1254d452e5f63edc624ca32257e1c6ab2fdd70b))
(br 136
(br 125
(br 112
(k2 5 7 0x9ea7c7b35e5e85a044f91247d37a9a16ab57ae68397e5565652e5ab9176649e65f97345)
(k2 6 9 0x7da6d6d1267a0eb928a9db8cbf17e254d7194a5424c73503cae66aa29ae710d75cada2e4d79d845ae4897584fa268941ceb2be8a1025c9f54aa9))
(k2 6 11 0x71aac1470b75a57071aeb532493c3c85a2683c2471aaa6ba0f0326e95b5d4b2d46bd051f55a1e14ad764a26f3))
(br 132
(br 131
(k2 0 0 0x0)
(br 125
(br 112
(k2 5 7 0x19151579217192764de5e890c94ae764de6aab2b495208adbc8a74492b59d4c4666b1b)
(k2 6 11 0x13f21c9f28c8e4492a11d7e29a815cc2c9d98c73b3c9da5ead863c9d2f2a29ecd55914f3b3185ca32631c92f49e16f3))
(k2 5 10 0x43c933249f255e687a0643cc975b5c3ad0346616bf05c92b3532626e7)))
(k2 5 9 0x35c7bc4d0f39c55d14ad44afb4d4fd72226362e493368a7515821e77d59beca39f707))))
(br 154
(br 116
(br 127
(br 83
(k2 6 12 0x232fb42445c6c91c0c3494a84aec2aeb67193d1fe9e8991a48e7a85204952128d11ab58cdbc12a6915d6f27c8d338947daaa71a6eeb16d388ad35caa49d4a3ad1a9311a42afa7896aa9)
(br 86
(k2 6 10 0x42d2f132ed555fd0723227672275b2474f246e3144632a6fa5fe5a1a4518c91a18420cf25793251aa811e17552a482fb0ab8ca5ad7)
(br 125
(k2 4 7 0x9f96d548ca3323294e35d8a54f9d695)
(k2 6 10 0x32b5caa94e7a654ddae4c485c8dc68309f9b9ae7127b190836b9dc1af0b56d065dc4c5da97136a5972275b28e89dcd0616a774ddae26ed7a78eb305c695))))
(br 129
(k2 6 12 0x45dd741296b557c5fd55112ee75a5e9496b371d6fb15a263556b90e89c641c4bf599174ab0c9b8c36bc8c5dd31aa8b328683a389f91a72e7)
(br 125
(k2 6 10 0x12a3bc2d7f46ce715f1910b38ccfaa8e78ca0c8c92714b7f17e54ae45cdc513858a2c2e12ad13b1554ad3d3f11073a8a2fa5527858e7598c78894ebb)
(k2 6 10 0x2acbf75c2485c4d290d77bb0c25deecf1377b97e5aa2685c444fb9c2545b527aaa0c7191f5cce61642d3e5cd764c632f1))))
(br 140
(br 120
(k2 6 13 0x42c71cc662832fc71c3c9f85898c2de6aeae4a72ccf73fc4ecaf2cde61955b2b6b92b6772b6831738d173830e33d7f834aa5432fcff85829d0a71708872bcc4bfd2afb)
(br 132
(k2 6 12 0x4bb5cd27d962608f246966a710a6b9e7891431669353a54384ff2ad2e690dab133df6608fb59ab43ecad4a8ad3ecaa3ec9a3de0673afc898d743cad3fcf3595f65c5ceb9)
(k2 6 12 0x777f94e22d728ba2625e1ed739c55bdc81acc4fd5619e9a5c8710e3312e54dce8b33fd231fe971237f9cca0e644bd144bae47bc6d5afb0ab5ac55d354546df6bf)))
(br 92
(br 120
(k2 6 10 0x44475c2c4fd6ca7d562229f558595553e1efb1f687a3f430f33ed55858e387a3f310e387a8ebf1e73d)
(br 132
(k2 5 9 0xb8a369e50e1e2a8ad9b8c6fb226f30ba984cb31)
(k2 6 11 0x44c6b9c6f33fca7aaa236daa0d3d52758aad3e5a25b4fbc9552daa92ab4f2ab2d25b793aee6133a7cb48d1ae35cce759514f94f96d544fd1af3b086b9ed7efb)))
(k2 6 10 0x27a5fcc61efb5851f226556a561b685a574555284170c44ad12a3ec32464954637d8991337d6bab6620ad75a62fb44ef30908d2fc8797f312cce37895a71))))
(br 116
(br 90
(k2 5 7 0xc344d173ed5f1a5314a8956b8437f43d29556da1d4faff)
(br 74
(k2 6 16 0x61cae32ff4ed2f48c5c9ce8c840a0c2134c1ccf409129f2b4a30846218d822046946883a04c11cc648391a5595e717f81c632ffa8d94a895113e51bfeca7f11b41106a8a8b111cf43)
(br 178
(k2 6 10 0x514a895b232aaa28b759b9c2b68a5cabe2a6be899a5138c96d94ab4305078cb8c5bae454973513a8ad2a43aa3449b5caaff)
(k2 5 8 0x41c7f9f675889e2b90eb954c45cd34948b71f6a98898629a757f85c995cf45))))
(br 120
(br 92
(br 170
(k2 5 9 0x88bec8346d19106464bbc2df644e6eff1f72b2171f1c2899f6bf09fb59f6e3)
(k2 6 13 0xa6907b8954252567aa68959882a128ad27c6b7528a569945144452b0bb0a327528a8cd1c17545ba8eb950a9386565b4b0c2caccc60e58626a50fb4fa9a5c4e1113466e270bfd3151d5b65))
(br 86
(k2 6 12 0x554a5255f63fce1988fb5fc2c8f9ef315153d2175525485a95f648d6648d3171c4c98a27171f670a8a3ed671915529ab2cc47d14baadb4b2a62a5858ff94a465162f07)
(k2 4 5 0x196ca536ab1944d668597e2fe6295)))
(br 132
(br 162
(k2 5 10 0x585135b6161a632599c2252ad9ebec8995a75a3e839ce7dafc858fb33d175688ca16fb4fa8eb9)
(k2 6 11 0x35cb95b42c5726bcc435e16536b6fb98a270b2176d234a1cf6ea2e6329515a21f135c8b998a0ea5))
(br 121
(k2 4 7 0xb753632e12b4954c40ff6b9671970bece3)
(br 131
(k2 3 4 0x52abeb942d55)
(k2 6 14 0xb988888c2cbb7fa1ed727a5cafc0ff97a9a35e771915b3d7092a38566554529074b27eff2972f5345ddc33725f51aa8a8d54e15b68b115cbec2a2fb42d727fb8c5fb9c95a7a6ba26eb))))))))
(br 90
(br 150
(br 128
(k2 6 9 0xe34ed533bcf33bb8b130b8daa64db8e163dc98c2e7667d947fcbc35dde548763190b9fbcce72bde66b8f3618f3678b373822699a2b3cc17f8ff174a1194c152840b9d7335)
(br 140
(k2 5 10 0xff42d831b15aab4dcb97787b8977dae4f3408935989f7fb84b1)
(br 119
(k2 5 12 0x9b9aef39eac2c9448893296570aaa494e2555723252a74c4507)
(br 121
(k2 2 1 0x112d7)
(br 116
(k2 6 10 0x25289a1ee73ec4fa6a9553586658a3a6ac34688d4ca56c35954d1d55294bfc2e6a22a2ff0ff9a88555618ff3ed561fee7afc44445fe89a1eb7)
(k2 6 12 0x20e172c344d616b992f720ee712573852dff552c6161f441d5696599254dae5c2494e12c70a2aa85ae6f23fd519a826aaaa891ab91f489b094b26e7afb))))))
(br 86
(k2 5 9 0x41d0785a8278a5e4662ee10794dc0419efb70cd42cdc2f3)
(br 158
(br 136
(br 30
(k2 5 9 0x27ef11eea51cc9daac386f2b0b32b92267be1c7bd1479a8a83d4444972c1)
(k2 6 10 0x558e2e10ba26a94528bb4512a36bc43bcf11ccfa1752ac91854a94e4fae5514a9379a992a28955c8b91b489528a53e8b9a687d0fae12074f173135141c27d5cd340ba9))
(k2 4 6 0x40517504c90c980bcc3ce3283b84465c2b1))
(br 166
(br 62
(k2 5 11 0x38478a969f5caaa2ede7112c4b70f1889e685a06c30fb43d07789c6c90fb70a7685c64e9)
(k2 6 13 0xf345c8dc1c890da1b43d70beca09f6f71aef35c85dc88b93c6c22a47544c4488912709342548d97e5c9b44d709931910342d86e9))
(br 174
(k2 6 9 0x3cd0b3848bbc459e2478ac5334ed4a4ed1256ea61c2b9609553dd873068b1128a5c99298879ae54a588b970d6480a32589d23c4b9708cfac9e67dae45cb056118285d4c7dbdc9dbc6226d)
(k2 5 8 0x42ce3648c92e5ce226b240a962f013c4afa72a9a3297a16e11e2b1))))))
(br 112
(br 120
(k2 5 7 0x5fa26930f789c5d4722664a2ef3045aede70f1e67ba332f)
(k2 6 11 0x6099f0b3ac9fced565c8b94ee6a33e3697bec7da17130ab75a266b858ceca3c2c50e174526f2f7795321667aac3293764cec1cd932f7dc248590b759f70714a3245daadf66b9665b972f3))
(br 121
(br 140
(k2 4 9 0x25ea6966c4a6a67c2565504f1)
(k2 6 13 0x29aa509bbecb952cbc5727c31cb93bd4b0b17d7d8fbbba969b9a45f66e63cbca5adb0b6492b5365a4fc958caa550c044bd016493ef128b410f15296667931649aeb1))
(k2 6 12 0xd73bdd680a06c94d519050d66027b860aad3b24ea5559279dc0440556eb45c8098ecf64864c24eb5b9138cc2c4acf7194da305de8b992b1)))))))))))))

end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 111 (by decide) [144] [134, 104, 124] (by decide) OMA.W315FirstRed.r_bits111 OMA.W315FirstRed.b_bits111
      OMA.W315FirstRed.closed111 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3) h3 h15
