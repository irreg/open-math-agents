import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
Split of the first-red case `108`, `111` red with `134`, `104`, `124` blue by the colours of the
cells `144`, `154`, `129`: the first red one among them, or all three blue.  A branching
certificate for the unsplit case has about 375 thousand terminal colourings, more than one proof
file can hold; the four cases have about 38, 61, 139 and 137 thousand.
-/

namespace OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 111) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 111 → r i = false) →
    r (Fin.ofNat 217 134) = false →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 124) = false →
    r (Fin.ofNat 217 144) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 111) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 111 → r i = false) →
    r (Fin.ofNat 217 134) = false →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 124) = false →
    r (Fin.ofNat 217 144) = false →
    r (Fin.ofNat 217 154) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 111) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 111 → r i = false) →
    r (Fin.ofNat 217 134) = false →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 124) = false →
    r (Fin.ofNat 217 144) = false →
    r (Fin.ofNat 217 154) = false →
    r (Fin.ofNat 217 129) = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r (Fin.ofNat 217 111) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 111 → r i = false) →
    r (Fin.ofNat 217 134) = false →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 124) = false →
    r (Fin.ofNat 217 144) = false →
    r (Fin.ofNat 217 154) = false →
    r (Fin.ofNat 217 129) = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro part1 part2 part3 part4 r anchor picked between b1 b2 b3 noRed noBlue
  cases e1 : r (Fin.ofNat 217 144) with
  | true => exact part1 r anchor picked between b1 b2 b3 e1 noRed noBlue
  | false =>
    cases e2 : r (Fin.ofNat 217 154) with
    | true => exact part2 r anchor picked between b1 b2 b3 e1 e2 noRed noBlue
    | false =>
      cases e3 : r (Fin.ofNat 217 129) with
      | true => exact part3 r anchor picked between b1 b2 b3 e1 e2 e3 noRed noBlue
      | false =>
        exact part4 r anchor picked between b1 b2 b3 e1 e2 e3 noRed noBlue

end OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
