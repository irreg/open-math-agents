import OMAReductions.R_oeis_a233183_R1
import Mathlib

/-! A233183 for `2 < n ≤ 1000`: a witness `k < m`, `k + m = n`, with `C(2k, k) + prime(m)` prime.

The primes below `8000` are listed and the list is certified in the kernel by trial division
(each listed number passes, every number in each gap fails), which identifies `Nat.nth Nat.Prime i`
for `i` below the length of the list through `Nat.nth_count`.

Each witness value is proved prime by a Pocklington certificate (a base `g` and a factored part `F`
of the value minus one with `F ^ 2` at least the value). Prime factors of `F` below `2 ^ 28` are
tested against common multiples of all possible least divisors; larger ones are certified first in
the same way. The modular power, the Pocklington test and the small-prime tests are those of this
team's size-split proofs of OeisA218656.conjecture_4.R1.H1 (whose small-prime tests and the shape of
the order test are taken from the merged proofs of OeisA231577.conjecture.R1.H1.R1.H2.R1.H1 to H4).
Certificates were generated with PARI/GP. -/

namespace A233183Choose

/-- Base-64 digits of `e`, most significant first, prepended to `acc` (fuel `f`). -/
def dg : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | f + 1, e, acc => if e = 0 then acc else dg f (e / 64) (e % 64 :: acc)

/-- Left-to-right exponentiation with base-64 windows. -/
def ww (m a : ℕ) : List ℕ → ℕ → ℕ
  | [], r => r
  | d :: ds, r => ww m a ds (r ^ 64 * a ^ d % m)

/-- Modular power. -/
def pw (a e m : ℕ) : ℕ := ww m a (dg 400 e []) 1 % m

/-- Value of a digit list read in base 64 after the prefix value `s`. -/
def dv (s : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun s d => s * 64 + d) s

theorem dv_shift : ∀ (ds : List ℕ) (s : ℕ), dv s ds = s * 64 ^ ds.length + dv 0 ds
  | [], s => by simp [dv]
  | d :: ds, s => by
    have h1 := dv_shift ds (s * 64 + d)
    have h2 := dv_shift ds d
    simp only [dv, List.foldl_cons, List.length_cons, zero_mul, zero_add] at h1 h2 ⊢
    rw [h1, h2, pow_succ]
    ring

theorem ww_spec (m a : ℕ) : ∀ (ds : List ℕ) (r : ℕ),
    ww m a ds r ≡ r ^ (64 ^ ds.length) * a ^ (dv 0 ds) [MOD m]
  | [], r => by simpa [ww, dv] using Nat.ModEq.refl r
  | d :: ds, r => by
    have ih := ww_spec m a ds (r ^ 64 * a ^ d % m)
    have hs : dv 0 (d :: ds) = d * 64 ^ ds.length + dv 0 ds := by
      have := dv_shift ds d
      simpa [dv] using this
    simp only [ww, List.length_cons]
    refine ih.trans ?_
    have hm : (r ^ 64 * a ^ d % m) ^ (64 ^ ds.length) ≡ (r ^ 64 * a ^ d) ^ (64 ^ ds.length) [MOD m] :=
      (Nat.mod_modEq _ _).pow _
    refine (hm.mul_right _).trans ?_
    rw [hs, mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_succ]
    apply Nat.ModEq.refl _ |>.trans
    rw [show 64 * 64 ^ ds.length = 64 ^ ds.length * 64 by ring]
    apply Nat.ModEq.refl _ |>.trans
    rw [mul_comm (64 ^ ds.length) 64, mul_comm d]
    ring_nf
    exact Nat.ModEq.refl _

theorem dg_spec : ∀ (f e : ℕ) (acc : List ℕ), e < 64 ^ f →
    dv 0 (dg f e acc) = e * 64 ^ acc.length + dv 0 acc
  | 0, e, acc, h => by simp at h; subst h; simp [dg]
  | f + 1, e, acc, h => by
    simp only [dg]
    split_ifs with h0
    · subst h0; simp
    · rw [dg_spec f (e / 64) (e % 64 :: acc) (by rw [pow_succ] at h; omega)]
      have := dv_shift acc (e % 64)
      simp only [dv, List.foldl_cons, zero_mul, zero_add, List.length_cons] at this ⊢
      rw [this, pow_succ]
      have he : e = 64 * (e / 64) + e % 64 := (Nat.div_add_mod e 64).symm
      conv_rhs => rw [he]
      ring

theorem pw_eq (a e m : ℕ) (h : e < 64 ^ 400) : pw a e m = a ^ e % m := by
  have h1 := ww_spec m a (dg 400 e []) 1
  rw [dg_spec 400 e [] h] at h1
  simp only [one_pow, one_mul, List.length_nil, pow_zero, mul_one] at h1
  simp only [dv, List.foldl_nil, add_zero] at h1
  exact h1

/-- Pocklington test with a factored part `F` of size at least the square root;
the base is `g ^ ((p - 1) / F)`. -/
def test (p g : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  let F := (L.map (fun x => x.1 ^ x.2)).prod
  let b := pw g ((p - 1) / F) p
  decide (2 ≤ p ∧ 0 < F ∧ F < p ∧ p ≤ F ^ 2 ∧ p < 64 ^ 400) &&
  (pw b F p == 1) &&
  L.all (fun x => Nat.gcd (pw b (F / x.1) p + p - 1) p == 1)

theorem test_sound {p g : ℕ} {L : List (ℕ × ℕ)} (h : test p g L = true)
    (hL : ∀ x ∈ L, x.1.Prime) : p.Prime := by
  let F := (L.map (fun x => x.1 ^ x.2)).prod
  let b := pw g ((p - 1) / F) p
  change (decide (2 ≤ p ∧ 0 < F ∧ F < p ∧ p ≤ F ^ 2 ∧ p < 64 ^ 400) && (pw b F p == 1) &&
    L.all (fun x => Nat.gcd (pw b (F / x.1) p + p - 1) p == 1)) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hN, hF, hFle, hsize, hbig⟩, hpow⟩, hfac⟩ := h
  have hFb : F < 64 ^ 400 := by omega
  rw [pw_eq _ _ _ hFb] at hpow
  by_contra hcomp
  let r := p.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have : Fact r.Prime := ⟨hr⟩
  have hd : r ∣ p := Nat.minFac_dvd _
  have hn0 : (p : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have reduce (v : ℕ) : ((v % p : ℕ) : ZMod r) = (v : ZMod r) := by
    have he := Nat.mod_add_div v p
    have he' := congrArg (fun x : ℕ => (x : ZMod r)) he
    simpa only [Nat.cast_add, Nat.cast_mul, hn0, zero_mul, add_zero] using he'
  have hpw : (b : ZMod r) ^ F = 1 := by
    rw [← Nat.cast_pow, ← reduce, hpow, Nat.cast_one]
  have hne : (b : ZMod r) ≠ 0 := by
    intro he; rw [he, zero_pow hF.ne'] at hpw; exact zero_ne_one hpw
  have hor : orderOf (b : ZMod r) = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hpw
    intro q hq hqd he
    obtain ⟨v, hv, hqv⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    have hqx : q = x.1 := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp (hq.dvd_of_dvd_pow hqv)
    subst q
    have hfx := hfac x hx
    rw [pw_eq _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hFb)] at hfx
    let z := b ^ (F / x.1) % p
    have hz : (z : ZMod r) = 1 := by dsimp [z]; rw [reduce, Nat.cast_pow]; exact he
    have hd' : r ∣ z + p - 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, hz, hn0]; ring
    have hh := Nat.dvd_gcd hd' hd
    change r ∣ Nat.gcd (b ^ (F / x.1) % p + p - 1) p at hh
    rw [hfx] at hh
    exact hr.not_dvd_one hh
  have hdiv := ZMod.orderOf_dvd_card_sub_one hne
  rw [hor] at hdiv
  have hlt := Nat.le_of_dvd (by have := hr.two_le; omega : 0 < r - 1) hdiv
  have hsq : r ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hcomp
  have hh : F < r := by omega
  have hh' : F ^ 2 < r ^ 2 := Nat.pow_lt_pow_left hh (by decide)
  omega



def commonMultiple : ℕ := 0x165d0f09d97c66797b2ee65ba85697c957c147bb1ffb2587188c75fb2507c9d96b7212faec6f3b5816b681cea14faaac4250d4ba94fdca3ab18c11a087913d45b1793a881d539a45bad82c879279a62988fdf0be27104ce652a41fd626386decabdddee3e2a7ef2379b125b5d64ef16a3d05eb199440e45c6a12301b8e56dfb43d874c5099a53d9075e0cfb98b448755fdd3427b0d90d90a8037cb4d926f6b9b90d065524519fd92e2183a6c705d9df2e36ba01891d8fe44f5708dc2cd6a3980df0e94c66d8322083966910eb1e60209b392c15f7ba03bc0598ad68ffb87407e932c73a8229c0e1523b129751f354eaadf780d5623c3ca69e356a0925b946a536a64cffb9ce71fb785af3334a844aee3f7c1306e21316fe962b354fafe86e39a5c9b27a4c811fd3fddfd6f703e16c73223c6b5e3f43aa3fd26cdc0534bf46aca1b6f8e659e457e66c37c5245034c69e509507d7168063fbf2cb3091ac90a7c74661ea8d9f49fd228d8dc88445f8aa6d4b505af713ace13c4cfdd0533fb005f13148b59700f13f570bdfe78e496e8caa03b53292ff8589c6d8670e28c420798854213615df32aba31783d10cd4e2054bd17f9a95c2ac4bbf65692abd5eb562a5a81694674e54f7b3dcd01bd3df1e1c54aa808a49ea0ee522cfb78f6b262f5c1b94302b6caf1f2b911be89b7d00da43a762844663b6547d9c9586e8ae79974eb4f79194c0c37dc94a4d6533fa27aaf0ae98b3e8bb5191845f9ea69f83c6216da552a78db869361b9fbb53ec11b7fe877f429d40a2c62f38f54464813fb861b5aa09e21103246eb505234329913dda252359d9f860fd58f58ea01e70acd5a6d173a763ca5a16c81d2c6e2e47f87a65b80c2729789dd259232b7d8bc971225092299d3b44ab98c69bae3e935c2492e1de0ddcf3f08d1dd14245f4db2d9e27e2184fa4df678cbcf56645d26a1a53d6760ce15d7b02a6c43b1019d2b2baff58d63b4d80716ae9224f2b209aace10f67b1d050c42cbbb3444934238e2d8abcdcaa20bf37598cb77b87f4b000064c8798d18e4b6d5c631ca8e6577723e89092d195c446efbf6399aee2a24cfc836fde8422c45549eb9edb8eeec75fabbf5321c69aec8cf157a8a7609665d82dc7b9c862ff27550e8108385eeb31d4028a3cf05f78d451b4f4b84039fba30b15604bf47191e31bd9263ad1de73f8317c8d6e4ccf3708ad11038b2000018bdc00bd2743113a3f4477e80024b3c3042b564d72fc229ae5ff9afb0abc21e14584e625002bad5a4d2240fe3393fd23556a0eb55a87763ac93217c0c54bac7f9830fc35551eebf5aa2dbbe59fa1b8b56bda24a5af2f833baa0a7aff6fe1e93a2e267e1d290bf13301e71987c5a058cdc1dacb090b37f11220904a0203d872850c2864bc76404367a0134c65cd4ee53d090bda07df56e53e928fb852610bdde1059001453030939011a0cc990bacf7d24a71b331add2dbeec79fe9e39860692f406911a603295ee5699ace033eb4112adf0f7ec0e12ac87b17650a2f1b2384e2b292d58b5fb62951120de94174246c12d034c463a5a2da21a7f41043147d8361586c5b08b33087be85f7085c68ee17b3728c2946948508a9055d566bcfab9acec606891e28d68e6e3f6269e1347d1e5fa660d21c20cd1c8e96c65cffc63d78b1a67ccb9e2f63690f88b1ac48965d1d7ef9c96db7d829b43b8e04095e28e7c107006fa8a2fb2c7b84ae4a864f03a279318dafc58806867f50bd3ae7537c089fbc3cc0534514c4e9be348d52f2e7bc9bf67e5dc0d0ecdd3c614bae0888b8217293b72aade393f5e137c657c2fb4976ee91b1bf4d3827ea3d7562bd0a85ed82e88278124685f305f0aed9f90f999acd9cffefc6da7cc643aea515116de8de467545b5116fe01e44a0aecdb582e5dda023f33a3835b2231d020b3c21a1122cf89b359eac400e895783b0fe5c33f6667b9131dfb85ca6d0dc4540d546c76e7e37bf51f2c85fcb5f93c8af2e9322604c17a39136e614bc77464c711fe8e2a2f6fa88403205db2f155a486a3367f122ea4df43acd655a21fc0e4de5b29d1017dfee50f60407836c7c4f4c5f14bfc995fedee2d9ba4381345ebce2ae48a12f3fc97fc15eb3ccafb783e6a3214b991d5ae424c153c1d3acd332e076662f674fba972bade5ebea38ffc891d071d71aa0b9859fc4041c7573f2322c5f01ffd7b6e455934a496a4ed2af7dd1c7d12598d611ecbf547bb3ccbbff855ab96c2ae1689ef2eadd67873df9d954732c2fee2110688f7360093c3c5696b78add14f5c53f7fdbb120648fc171df693ce99b3c73f19e9933849b44a087f6129db3d543aff1af9a0c98d2c6b709e8d6acfa969faed44c6da4c131c2315c5e22af10b981e33aa96f5c2dc68bf039fffa6eb1041bb11776d1a03a61d998cd09c206859a0b445c2147a26f0358e152b2e9bb1ea3abb23a8480fbb6b1d1fc61dd1c2f52f4d2cecfc77d6c223ff6fec633cca06ed7b9fb9e3d15c4a6e50de710bb8a0319a57d98cb50c39684dad86ecbcefd71272473d806c9a400606822bd0167e455d29261275e8d9b576c1ad42c794d5b37b43b97b32bd3a5324cf5652f3f63fa8edaa7e182a8e0079621ffaffadfadfcf08b76476e4e1586f1993e56c7ac0e6203b1a496f0443726b73552ba0a6992bb05935b709cf493d824d5b23f3e90958000b5cfbe8c2b0ed99141134c53ac39783ed4d2139d0c293660102cf12858df3048f68a195cfa4768037d35fce14a2276036affd696da4d0c363cdb1d3aa8bbecc8d90fb51211f5af8667781a1d4ed0c828e3a44220a15ff16dd9703fb3ad6323f3258caafc9796914d80d8d020c535a1fb43fe847a070c6dd88bc25948221236950bb6770704c9e59121c33e6ce41c5da2a2a8eff3e5ffbc3048cae5eff1f11ab45313cf5d804030facb57624059df36c304b06fd72681ec0f1d7415ee84d78787184262cdc237ca8f49534c0bf036f29e6a3881a121dd0c140b16468e51f50fa1b8fce7812f22f94805b040f25c8482dc95fb92a43e01cfba80ac49668f9aee2414d27c1676a05a7067f1dd4d114e1b25b1dcd1e05cd968d3147731ab48dd351c9008897cd72ba506cc2789c259109ed951202f1dd490982099b954079c1f35332d8af003a941dd01c1d8afb1adf49f5e78f9c74e38c52bf247cd9c825877bcb7031c97c73a2e7c31b681dc381ebaf022d7bffe9d466366199318e40f22105afdfc031d99f45e58193ee3f9885a7a54319fdb1c39cd2c386a78790066923c704cb6596afac5b8ecacdb9dccff5e8e37d97836a536ae04c6824ac30cde8a32aa589e913ef87a3f052bc9d7a11aca8e7a8e9b6a440044f6a4c2e43fbe2b552af8a16cc0a392b24207269f49a9e602ac4693cf8b869abeaccc1577e85fc6a034710ed55de172f2fffe87042e92aebd720145bcc1f09b2145e043e6e3d1430e31020c40bb8bab7fc4e3d39ffb630d6acb110fc74a2343f00912e2c2d182e4f4f091ab26375971a7548966df7bca1da318ed9b22e1e5b52e7db7d9dd7efa53b90485df1a22e7323f612260b79069d007fa01a65fcd3e12b236812a2060bd328f2e131971212f181143a86e8cfbba000cf17ca3c39572629aaf4a87a0964703bb6827ba146220d28cf45e7f7dc2d77ad4ad6a9ba86be1d9b5feabcabf385f19a6f429c4e508134adbb4c895ddd65186bf368cf5932665dcf638c63e7d4cdfa1439d63f208c8a00c38b30c3ebcc9a2bf6eb9ab4e227e4931d652e215731f5f2400e615de0124d9915b9bd92f3eebfba3353130d5750c6797781efd5a870b051f89d3b62ad7b4c9623c7d54921f6d0ca74845816831353359f88a7b091a33a4ea6460cd369df986c40d37bc2a59ac2b045a349e4a6c664bdb5a55e90378ab20afbc97a54ef8c9555a3ee90b1e4ec8d18b5d535d773a80fa677760c7b1d38c01513de9b36339156a751a6bc12115f7f13fa4580d4cb5907fac59dea7cab27158409622d55e788c6bd0a1f1c1cbb69282f87d01959724f3b3ca524471f738aae755dc708abd8df14611377435839c1b4a0bdea93ef69d142563258e070c545f23ee04f3c854c1372a320de091c75acc3d5e5e233ce946b5765ac80fc1b741292ac0cde7a8052b8945bf8b1ebb26b21a92e27acbdce1f8c84000

def shortMultiple : ℕ := 13353756090997411579403749204440236542538872688049072000

def shortTest (p : ℕ) : Bool :=
  if p ≤ 128 then decide p.Prime else
    decide (p ≤ 16384) && (Nat.gcd p shortMultiple == 1)

set_option maxRecDepth 70000 in
set_option maxHeartbeats 10000000 in
private theorem short_checked :
    ((List.range 128).all fun i => shortMultiple%(i+1)==0)=true := by decide +kernel

theorem short_sound (p : ℕ) (h : shortTest p=true) : p.Prime := by
  unfold shortTest at h
  split at h
  · simpa using h
  · rename_i hlarge
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    by_contra hc
    let q := p.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega : p ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hc
    change q^2 ≤ p at hs
    have bound : q ≤ 128 := by nlinarith [h.1]
    have hq0 := hq.pos
    have hmem : q-1 ∈ List.range 128 := List.mem_range.mpr (by omega)
    have div := List.all_eq_true.mp short_checked (q-1) hmem
    have dq : q ∣ shortMultiple := Nat.dvd_of_mod_eq_zero (by simpa [Nat.sub_add_cancel hq0] using div)
    have bad := Nat.dvd_gcd (Nat.minFac_dvd p) dq
    exact hq.not_dvd_one (h.2 ▸ bad)

def midTest (p : ℕ) : Bool :=
  decide (p < 268435456) && (Nat.gcd p commonMultiple == 1)

set_option maxRecDepth 70000 in
set_option maxHeartbeats 10000000 in
private theorem common_checked :
    ((List.range 16384).all fun i => commonMultiple%(i+1)==0)=true := by decide +kernel

theorem mid_sound (p : ℕ) (hlarge : ¬ p ≤ 16384) (h : midTest p=true) : p.Prime := by
  simp only [midTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  by_contra hc
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : p ≠ 1)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hc
  change q^2 ≤ p at hs
  have bound : q ≤ 16384 := by nlinarith [h.1]
  have hq0 := hq.pos
  have hmem : q-1 ∈ List.range 16384 := List.mem_range.mpr (by omega)
  have div := List.all_eq_true.mp common_checked (q-1) hmem
  have dq : q ∣ commonMultiple := Nat.dvd_of_mod_eq_zero (by simpa [Nat.sub_add_cancel hq0] using div)
  have bad := Nat.dvd_gcd (Nat.minFac_dvd p) dq
  exact hq.not_dvd_one (h.2 ▸ bad)

/-- This file has no third tier: every prime above 2^28 carries its own certificate. -/
def bigTest (_p : ℕ) : Bool := false

theorem big_sound (p : ℕ) (_hlarge : ¬ p ≤ 16384) (h : bigTest p=true) : p.Prime := by
  simp [bigTest] at h

def smallTest (p : ℕ) : Bool :=
  if p ≤ 16384 then shortTest p else
    if p < 268435456 then midTest p else bigTest p

theorem small_sound (p : ℕ) (h : smallTest p=true) : p.Prime := by
  unfold smallTest at h
  split at h
  · exact short_sound _ h
  · rename_i hlarge
    split at h
    · exact mid_sound _ hlarge h
    · exact big_sound _ hlarge h



/-! ## The first primes, by trial division -/

/-- No `d` with `d * d ≤ m` among `d₀, d₀ + 1, …` (fuel `f`) divides `m`. -/
def nd (m : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (m < d * d)
  | f + 1, d => if m < d * d then true else (m % d != 0) && nd m f (d + 1)

/-- Trial division primality test (exact below `10 ^ 4`). -/
def isP (m : ℕ) : Bool := decide (2 ≤ m) && nd m 100 2

theorem nd_sound (m : ℕ) : ∀ f d, nd m f d = true → ∀ e, d ≤ e → e * e ≤ m → ¬ e ∣ m
  | 0, d, h => by
    intro e hde hem _
    simp only [nd, decide_eq_true_eq] at h
    have : d * d ≤ e * e := Nat.mul_le_mul hde hde
    omega
  | f + 1, d, h => by
    intro e hde hem hdvd
    simp only [nd] at h
    split_ifs at h with hlt
    · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hde with rfl | hlt'
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact nd_sound m f (d + 1) h.2 e hlt' hem hdvd

theorem nd_complete (m : ℕ) (hm : m.Prime) : ∀ f d, 2 ≤ d → m < (d + f) * (d + f) →
    nd m f d = true
  | 0, d, hd, h => by
    simp only [add_zero] at h
    simp [nd, h]
  | f + 1, d, hd, h => by
    simp only [nd]
    split_ifs with hlt
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨fun h0 => ?_, nd_complete m hm f (d + 1) (by omega) (by
        rw [show d + 1 + f = d + (f + 1) by ring]; exact h)⟩
      have hdvd := Nat.dvd_of_mod_eq_zero h0
      rcases hm.eq_one_or_self_of_dvd d hdvd with h1 | h1
      · omega
      · subst h1; nlinarith

theorem isP_sound (m : ℕ) (h : isP m = true) : m.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hc
  have hs := Nat.minFac_sq_le_self (by omega) hc
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  exact nd_sound m 100 2 h.2 m.minFac hp.two_le (by nlinarith) (Nat.minFac_dvd m)

theorem isP_complete (m : ℕ) (hm : m.Prime) (hb : m < 10000) : isP m = true := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hm.two_le, nd_complete m hm 100 2 le_rfl (by omega)⟩

/-- The number of `isP` values below `m`. -/
def cnt : ℕ → ℕ
  | 0 => 0
  | m + 1 => cnt m + if isP m then 1 else 0

theorem count_eq (m : ℕ) (hm : m ≤ 10000) : Nat.count Nat.Prime m = cnt m := by
  induction m with
  | zero => simp [cnt]
  | succ m ih =>
    rw [Nat.count_succ, ih (by omega), cnt]
    congr 1
    by_cases h : m.Prime
    · rw [if_pos h, if_pos (isP_complete m h (by omega))]
    · rw [if_neg h, if_neg (fun h' => h (isP_sound m h'))]

/-- No `isP` value in `[a, a + len)`. -/
def gap : ℕ → ℕ → Bool
  | _, 0 => true
  | a, len + 1 => !isP a && gap (a + 1) len

theorem gap_cnt : ∀ len a, gap a len = true → cnt (a + len) = cnt a
  | 0, a, _ => rfl
  | len + 1, a, h => by
    simp only [gap, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [show a + (len + 1) = (a + 1) + len by ring, gap_cnt len (a + 1) h.2, cnt, h.1]
    simp

/-- `L` lists, from `a` on, the consecutive `isP` values. -/
def wk : ℕ → List ℕ → Bool
  | _, [] => true
  | a, x :: xs => decide (a ≤ x) && gap a (x - a) && isP x && wk (x + 1) xs

theorem wk_sound : ∀ (L : List ℕ) (a : ℕ), wk a L = true → ∀ i < L.length,
    cnt (L.getD i 0) = cnt a + i ∧ isP (L.getD i 0) = true
  | [], _, _, i, hi => by simp at hi
  | x :: xs, a, h, i, hi => by
    simp only [wk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hax, hg⟩, hx⟩, hr⟩ := h
    have hcx : cnt x = cnt a := by
      have := gap_cnt (x - a) a hg
      rwa [Nat.add_sub_cancel' hax] at this
    rcases i with _ | i
    · simp [hcx, hx]
    · have := wk_sound xs (x + 1) hr i (by simpa using hi)
      simp only [List.getD_cons_succ]
      refine ⟨?_, this.2⟩
      rw [this.1, cnt, hcx, hx]
      simp; ring

theorem nth_of_wk (L : List ℕ) (h : wk 0 L = true) (hb : ∀ x ∈ L, x < 10000) (i : ℕ)
    (hi : i < L.length) : Nat.nth Nat.Prime i = L.getD i 0 := by
  obtain ⟨h1, h2⟩ := wk_sound L 0 h i hi
  have hp := isP_sound _ h2
  have hlt : L.getD i 0 < 10000 := by
    rw [List.getD_eq_getElem _ _ hi]; exact hb _ (List.getElem_mem hi)
  have hc : Nat.count Nat.Prime (L.getD i 0) = i := by
    rw [count_eq _ hlt.le, h1]; simp [cnt]
  have := Nat.nth_count hp
  rw [hc] at this
  exact this

/-! ## Certified witnesses -/

def okp (p g : ℕ) (fs : List (ℕ × ℕ)) (used : List ℕ) : Bool :=
  test p g (fs ++ used.map (fun q => (q, 1))) && fs.all (fun w => smallTest w.1)

theorem okp_sound {p g : ℕ} {fs : List (ℕ × ℕ)} {used : List ℕ}
    (hk : ∀ q ∈ used, q.Prime) (h : okp p g fs used = true) : p.Prime := by
  simp only [okp, Bool.and_eq_true] at h
  obtain ⟨ht, hf⟩ := h
  apply test_sound ht
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact small_sound _ (List.all_eq_true.mp hf w hw)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
    exact hk q hq

/-- Entries `(k, v, g, fs, j)`; each takes the `j` top primes of the stack as further factors
of `F`. For `k = 0` the auxiliary prime `v` is certified and pushed; otherwise `v` is the
witness of the current input `n`, whose value is certified (or tested directly when small),
and the next input starts with an empty stack. -/
def run (val : ℕ → ℕ → ℕ) (ok : ℕ → ℕ → Bool) :
    ℕ → List ℕ → List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) → ℕ → Bool
  | n, _, [], hi => n == hi
  | n, st, (k, v, g, fs, j) :: es, hi =>
    if k = 0 then okp v g fs (st.take j) && run val ok n (v :: st.drop j) es hi
    else ok n v && (smallTest (val n v) || okp (val n v) g fs (st.take j)) &&
      run val ok (n + 1) [] es hi

theorem run_sound (val : ℕ → ℕ → ℕ) (ok : ℕ → ℕ → Bool) :
    ∀ (es : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ)) (n hi : ℕ) (st : List ℕ),
    (∀ q ∈ st, q.Prime) → run val ok n st es hi = true →
    ∀ m, n ≤ m → m < hi → ∃ v, ok m v = true ∧ (val m v).Prime
  | [], n, hi, st, _, h, m, h1, h2 => by
    simp only [run, beq_iff_eq] at h
    omega
  | (k, v, g, fs, j) :: es, n, hi, st, hk, h, m, h1, h2 => by
    simp only [run] at h
    have ht : ∀ q ∈ st.take j, q.Prime := fun q hq => hk q (List.mem_of_mem_take hq)
    split_ifs at h with hk0
    · simp only [Bool.and_eq_true] at h
      obtain ⟨hp, hr⟩ := h
      have hv := okp_sound ht hp
      refine run_sound val ok es n hi (v :: st.drop j) ?_ hr m h1 h2
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hv
      · exact hk q (List.mem_of_mem_drop hq)
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨hok, hp⟩, hr⟩ := h
      by_cases hm : m = n
      · subst hm
        refine ⟨v, hok, ?_⟩
        rcases hp with hp | hp
        · exact small_sound _ hp
        · exact okp_sound ht hp
      · exact run_sound val ok es (n + 1) hi [] (by simp) hr m (by omega) h2

/-! ## Reading the tables -/

def chkd (b : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | x, v :: vs => (x % b == v) && chkd b (x / b) vs

theorem chkd_sound (b : ℕ) : ∀ (L : List ℕ) (x m : ℕ), chkd b x L = true → m < L.length →
    x / b ^ m % b = L.getD m 0
  | [], _, _, _, hm => by simp at hm
  | v :: vs, x, m, h, hm => by
    simp only [chkd, Bool.and_eq_true, beq_iff_eq] at h
    rcases m with _ | m
    · simpa using h.1
    · rw [pow_succ', ← Nat.div_div_eq_div_mul]
      simp only [List.getD_cons_succ]
      exact chkd_sound b vs (x / b) m h.2 (by simpa using hm)

/-- The primes below `8000`. -/
def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993]

set_option maxRecDepth 100000 in
theorem PL_ok : wk 0 PL = true ∧ PL.all (· < 10000) = true ∧ PL.length = 1007 := by
  decide +kernel

def valF (n k : ℕ) : ℕ := (2 * k).factorial / (k.factorial * k.factorial) + PL.getD (n - k - 1) 0

def okF (n k : ℕ) : Bool := decide (0 < k ∧ k < n - k)

def E3 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(1, 1, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0)]

def E103 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 16, 2, [(257, 1), (2909, 1)], 0),
   (1, 2, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 11, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 15, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0)]

def E203 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(1, 8, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 11, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 10, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 13, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0)]

def E303 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 12, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 14, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 11, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 22, 2, [(0x4a3ca9b, 1)], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 12, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 5, 0, [], 0)]

def E403 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(1, 4, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 19, 2, [(0x435095, 1)], 0),
   (1, 5, 0, [], 0),
   (1, 19, 2, [(397, 1), (0x28d9, 1)], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 11, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 17, 2, [(0x6ecc9, 1)], 0),
   (1, 3, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 14, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0)]

def E503 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(1, 9, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 9, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 18, 2, [(0x2f4fd, 1)], 0),
   (1, 4, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 11, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 16, 2, [(0x619291, 1)], 0),
   (1, 7, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 9, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 9, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 11, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 10, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 13, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 11, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 12, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 1, 0, [], 0)]

def E603 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 10, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 11, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 7, 0, [], 0)]

def E703 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(0, 0xc1b34f78f, 2, [(337, 1), (0x1343, 1)], 0),
   (0, 0x2ce6e8f430e29, 2, [], 1),
   (0, 0xb39ba3d0c38a5, 2, [], 1),
   (0, 0xcb764f927d82aeb, 2, [], 1),
   (1, 32, 2, [], 1),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 14, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 9, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 11, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 15, 0, [], 0),
   (1, 2, 0, [], 0),
   (0, 0x18d9c475, 2, [(0xe334bb, 1)], 0),
   (1, 23, 2, [], 1),
   (1, 4, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 18, 2, [(0x28c6af, 1)], 0),
   (1, 8, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 9, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0)]

def E803 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 9, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 18, 2, [(0xce10a31, 1)], 0),
   (1, 4, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 14, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 10, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 16, 2, [(3, 5), (277, 1)], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0)]

def E903 : List (ℕ × ℕ × ℕ × List (ℕ × ℕ) × ℕ) :=
  [(1, 6, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 17, 2, [(0x1c883a5, 1)], 0),
   (1, 3, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 7, 0, [], 0),
   (0, 0x335a11f0b, 2, [(0x4b8d583, 1)], 0),
   (1, 20, 2, [], 1),
   (1, 8, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 9, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 14, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 8, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 9, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 3, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 10, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 9, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 4, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 5, 0, [], 0),
   (1, 6, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 1, 0, [], 0),
   (1, 2, 0, [], 0),
   (1, 7, 0, [], 0),
   (1, 16, 2, [(43, 1), (0x1c2d, 1)], 0),
   (1, 2, 0, [], 0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_good (m : ℕ) (h1 : 3 ≤ m) (h2 : m ≤ 1000) :
    ∃ v, okF m v = true ∧ (valF m v).Prime := by
  have b3 : ∀ m, 3 ≤ m → m < 103 → ∃ v, okF m v = true ∧ (valF m v).Prime :=
    run_sound valF okF E3 3 103 [] (by simp) (by decide +kernel)
  have b103 : ∀ m, 103 ≤ m → m < 203 → ∃ v, okF m v = true ∧ (valF m v).Prime :=
    run_sound valF okF E103 103 203 [] (by simp) (by decide +kernel)
  have b203 : ∀ m, 203 ≤ m → m < 303 → ∃ v, okF m v = true ∧ (valF m v).Prime :=
    run_sound valF okF E203 203 303 [] (by simp) (by decide +kernel)
  have b303 : ∀ m, 303 ≤ m → m < 403 → ∃ v, okF m v = true ∧ (valF m v).Prime :=
    run_sound valF okF E303 303 403 [] (by simp) (by decide +kernel)
  have b403 : ∀ m, 403 ≤ m → m < 503 → ∃ v, okF m v = true ∧ (valF m v).Prime :=
    run_sound valF okF E403 403 503 [] (by simp) (by decide +kernel)
  have b503 : ∀ m, 503 ≤ m → m < 603 → ∃ v, okF m v = true ∧ (valF m v).Prime :=
    run_sound valF okF E503 503 603 [] (by simp) (by decide +kernel)
  have b603 : ∀ m, 603 ≤ m → m < 703 → ∃ v, okF m v = true ∧ (valF m v).Prime :=
    run_sound valF okF E603 603 703 [] (by simp) (by decide +kernel)
  have b703 : ∀ m, 703 ≤ m → m < 803 → ∃ v, okF m v = true ∧ (valF m v).Prime :=
    run_sound valF okF E703 703 803 [] (by simp) (by decide +kernel)
  have b803 : ∀ m, 803 ≤ m → m < 903 → ∃ v, okF m v = true ∧ (valF m v).Prime :=
    run_sound valF okF E803 803 903 [] (by simp) (by decide +kernel)
  have b903 : ∀ m, 903 ≤ m → m < 1001 → ∃ v, okF m v = true ∧ (valF m v).Prime :=
    run_sound valF okF E903 903 1001 [] (by simp) (by decide +kernel)
  by_cases h503 : m < 503
  ·
    by_cases h203 : m < 203
    ·
      by_cases h103 : m < 103
      ·
        exact b3 m (by omega) (by omega)
      ·
        exact b103 m (by omega) (by omega)
    ·
      by_cases h303 : m < 303
      ·
        exact b203 m (by omega) (by omega)
      ·
        by_cases h403 : m < 403
        ·
          exact b303 m (by omega) (by omega)
        ·
          exact b403 m (by omega) (by omega)
  ·
    by_cases h703 : m < 703
    ·
      by_cases h603 : m < 603
      ·
        exact b503 m (by omega) (by omega)
      ·
        exact b603 m (by omega) (by omega)
    ·
      by_cases h803 : m < 803
      ·
        exact b703 m (by omega) (by omega)
      ·
        by_cases h903 : m < 903
        ·
          exact b803 m (by omega) (by omega)
        ·
          exact b903 m (by omega) (by omega)

end A233183Choose

open A233183Choose in
theorem OMA.solution : OMA.R_oeis_a233183_R1.H1 := by
  intro n h1 h2
  obtain ⟨k, hok, hp⟩ := all_good n (by omega) h2
  simp only [okF, decide_eq_true_eq] at hok
  unfold valF at hp
  refine ⟨k, n - k, hok.1, hok.2, by omega, ?_⟩
  have hb : ∀ x ∈ PL, x < 10000 := fun x hx => by
    have := List.all_eq_true.mp PL_ok.2.1 x hx
    simpa using this
  rw [Nat.choose_eq_factorial_div_factorial (by omega : k ≤ 2 * k), show 2 * k - k = k by omega,
    nth_of_wk PL PL_ok.1 hb (n - k - 1) (by rw [PL_ok.2.2]; omega)]
  exact hp
