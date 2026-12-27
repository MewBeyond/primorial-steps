import Steps.ThreeScales

/-! Rational comparisons for the difference, start and common divisor, with
    the last term serving as a common height. -/

namespace Steps.Spacing

open Nat Finset
open scoped Classical

def width (m k : ℕ) := max (den m k) (k^2)
def rev (m k : ℕ) := num m k + k - k^2
def common (m k : ℕ) := num m k - k^2
def finish (u k : ℕ) := u + (k-1)

def Below (m k : ℕ) (f : ℕ → ℕ → ℕ) (u v : ℕ) : Prop :=
  ∀ p q : ℕ, p*v < q*u → ∀ R : ℕ, 0 < R → ∃ L : ℕ, ∀ N d : ℕ,
    0 < N → 0 < d → L ≤ top m N d → Progression k m N d → R*(top m N d)^p < f N d^q

def Attains (m k : ℕ) (f : ℕ → ℕ → ℕ) (u v : ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∃ N d : ℕ, 0 < N ∧ 0 < d ∧ B ≤ top m N d ∧
    Progression k m N d ∧ f N d^v ≤ C*(top m N d)^u

def Improves (m k : ℕ) (f : ℕ → ℕ → ℕ) (u v : ℕ) : Prop :=
  ∀ B : ℕ, 0 < B → ∃ N d : ℕ, 0 < N ∧ 0 < d ∧ B ≤ top m N d ∧
    Progression k m N d ∧ B*f N d^v ≤ (top m N d)^u

def Approaches (m k : ℕ) (f : ℕ → ℕ → ℕ) (u v : ℕ) : Prop :=
  ∀ p q : ℕ, u*q < v*p → ∀ R : ℕ, 0 < R → ∃ N d : ℕ,
    0 < N ∧ 0 < d ∧ R ≤ top m N d ∧ Progression k m N d ∧ R*f N d^q < (top m N d)^p

lemma Improves.attains {m k u v : ℕ} {f : ℕ → ℕ → ℕ} (h : Improves m k f u v) :
    Attains m k f u v := by
  refine ⟨1,by decide,fun B hB => ?_⟩
  obtain ⟨N,d,hn,hd,hl,hr,hh⟩ := h B hB
  simp only [one_mul]
  exact ⟨N,d,hn,hd,hl,hr,(Nat.le_mul_of_pos_left _ hB).trans hh⟩

lemma Attains.approaches {m k u v : ℕ} {f : ℕ → ℕ → ℕ} (h : Attains m k f u v) :
    Approaches m k f u v := by
  intro p q hp R hR
  obtain ⟨C,_,h⟩ := h
  obtain ⟨N,d,hn,hd,hl,hr,hh⟩ := h (R^v*C^q+R) (by omega)
  exact ⟨N,d,hn,hd,by omega,hr,power_finish (by omega) hh (by rwa [mul_comm p]) (by omega)⟩

def difference (_ d : ℕ) := d
def start (N _ : ℕ) := N

lemma d_le {m : ℕ} (hm : 2 ≤ m) (N d : ℕ) : d ≤ top m N d :=
  (Nat.le_mul_of_pos_left d (by omega : 0 < m-1)).trans (Nat.le_add_left _ N)

lemma n_le (m N d : ℕ) : N ≤ top m N d := Nat.le_add_right _ _

lemma gcd_reduced {N d : ℕ} (hd : 0 < d) :
    (N.gcd d) * rad (d/(N.gcd d)) ≤ d := by
  have he := Nat.mul_div_cancel' (Nat.gcd_dvd_right N d)
  have hp : 0 < d/(N.gcd d) := Nat.pos_of_mul_pos_left (show 0 < N.gcd d*(d/N.gcd d) by omega)
  exact (Nat.mul_le_mul_left (N.gcd d) (Pack.rad_le hp)).trans_eq he

def Restriction (m k : ℕ) (f : ℕ → ℕ → ℕ) (u v : ℕ) : Prop :=
  ∀ N d : ℕ, 0 < N → 0 < d → ∃ j : ℕ, num m k+k = u+j ∧
    N^k * (N.gcd d)^(den m k) * (rad (d/N.gcd d))^(k^2) ≤ (top m N d)^j*(f N d)^v

end Steps.Spacing
