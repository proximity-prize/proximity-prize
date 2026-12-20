import ProximityPrize.SubmissionLower.ProjectionRule7039
import ProximityPrize.SubmissionLower.ScaleBox7039
import ProximityPrize.SubmissionLower.FinalEscape7039
import ProximityPrize.SubmissionLower.Edge7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7039.Projection
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob
open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff)
open Koala7014.Bezout4Cap
open Koala7034
open scoped Classical BigOperators

noncomputable section


def Device.large (q : Device) (d : ℕ) : Box :=
  ⟨q.r.D + q.r.u*(d-1),q.r.w+q.r.u,q.A+q.r.u*490,q.r.A⟩

def capD (q : Device) (d : ℕ) := spanD d + (q.large d).d - 2
def capR (q : Device) (r : ℕ) := q.r.w + q.r.u + r - 1

def baseA (k : ℕ) (y : Box) (s t : ℕ) : ℤ := 10 * (y.d+1:ℤ) + k * mix y s t
def baseD (k : ℕ) (y : Box) (t : ℕ) : ℤ := 10 * (zht y + y.r) + k * zht y * t
def baseR (k : ℕ) (y : Box) (s t : ℕ) : ℤ :=
  10 * (y.d - (y.r : ℤ)) + k * zht y * (s - (t : ℤ))

def excess (k : ℕ) (c : Tariff) (y : Box) (s t D r l h : ℕ) : ℤ :=
  linBound (baseD k y t - c.D) r D + (baseR k y s t - c.R) * r +
  linBound (2130706433 * baseA k y s t - c.V) l h +
  linBound (baseA k y s t - 10) 0 490

lemma affordable {k : ℕ} {c : Tariff} {x y : Box} {s t D r l h e : ℕ}
    (hc : excess k c y s t D r l h ≤ e) (hd : x.r ≤ x.d) (hd' : x.d ≤ D)
    (hr : x.r = r) (hl : l ≤ x.a) (hh : x.a ≤ h) (hb : x.b ≤ 490) :
    Scale.flatFee k (rev x) y s t ≤ bill c x + e := by
  subst r
  have he : Scale.flatFee k (rev x) y s t - bill c x =
      (baseD k y t - c.D) * x.d + (baseR k y s t - c.R) * x.r +
      (2130706433 * baseA k y s t - c.V) * x.a + (baseA k y s t - 10) * x.b := by
    simp only [rev,Scale.flatFee,bill,baseD,baseR,baseA,zht,mix]
    ring
  rw [add_comm,← sub_le_iff_le_add,he]
  exact le_trans (add_le_add (add_le_add (add_le_add (linBound_le _ hd hd') le_rfl)
    (linBound_le _ hl hh)) (linBound_le _ (Nat.zero_le _) hb)) hc

def meets (q : Device) (c : Tariff) (k d r l h e : ℕ) : Prop :=
  let y := q.large d
  let s := capD q d
  let t := capR q r
  1 ≤ s ∧ t ≤ s ∧ s ≤ 620 ∧ t ≤ 150 ∧ Scale.allowed k s t ∧
  y.d*490+spanD d*y.a < p7000 ∧ excess k c y s t (spanD d) r l h ≤ e

def direct (q : Device) (a0 : ℕ) : Prop :=
  q.r.u ≤ q.m ∨ 3*(q.m+1) > q.r.w ∨ q.A < (q.m+1)*a0

def opens (q : Device) (a0 r l : ℕ) : Prop :=
  (direct q a0 ∧ (q.r.w+q.r.u < (q.r.g+1)*r ∨ q.r.A < (q.r.g+1)*l)) ∨
  (q.r.u ≤ q.m ∧ q.r.t ≤ q.r.g ∧ q.r.u ≤ q.r.t ∧ q.r.u < p7000) ∨ combined q

instance (q : Device) (c : Tariff) (k d r l h e : ℕ) :
    Decidable (meets q c k d r l h e) := by unfold meets;dsimp only;infer_instance
instance (q : Device) (a0 : ℕ) : Decidable (direct q a0) := by unfold direct;infer_instance
instance (q : Device) (a0 r l : ℕ) : Decidable (opens q a0 r l) := by unfold opens;infer_instance

def sourceOf (q : Device) (p : Poly4) (d a : ℕ)
    (pts : (Fin 4 → BaseField) → Prop) (Q : Poly4) : Prop :=
  Q ≠ 0 ∧ box Q ≤ ⟨q.r.D+q.r.u*(d-1),q.r.w+q.r.u,q.r.A,q.A+q.r.u*a⟩ ∧
  ∀ J, pts J → eval J p = 0 → ∀ j ≤ q.r.g, eval (spin J) (hasseZ4 j Q) = 0

variable {q : Device} {p f Q : Poly4} {d a a0 r l : ℕ} {pts : (Fin 4 → BaseField) → Prop}

lemma obtain_source (hp : Triad p d a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a)
    (hmin : a0 ≤ a) (hmax : a ≤ 490) (hsup : seen q pts) (hfirst : direct q a0) :
    ∃ Q, sourceOf q p d a pts Q :=
  hp.partner ha hp0 (hmax.trans_lt (by decide)) hsup
    (Or.imp_right (Or.imp_right (fun h => h.trans_le (Nat.mul_le_mul_left _ hmin))) hfirst)

lemma usable (hp : Triad p d a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a)
    (hmin : a0 ≤ a) (hmax : a ≤ 490) (hsup : seen q pts) (hopen : opens q a0 r l)
    (hr : (box f).r = r) (hr0 : 1 ≤ r) (hl : l ≤ (box f).a) (hb : 1 ≤ (box f).a)
    (hi : Irreducible f) (hz : 1 ≤ (box f).b) (hbf : (box f).b < p7000) : ∃ Q, sourceOf q p d a pts Q ∧ ¬ f^(q.r.g+1) ∣ Q := by
  rcases hopen with ⟨h0,h1⟩|⟨hm,hg,ht,hu⟩|⟨hm,hg,ht,hu,hw,hs⟩
  · obtain ⟨Q,hQ⟩ := obtain_source hp ha hp0 hmin hmax hsup h0
    refine ⟨Q,hQ,?_⟩
    intro hd
    have hle := (box_dvd hQ.1 hd).trans hQ.2.1
    rw [box_pow hi.ne_zero] at hle
    exact h1.elim (fun h => h.not_ge (hr ▸ (show (q.r.g+1)*(box f).r ≤ q.r.w+q.r.u from hle.2.1)))
      (fun h => h.not_ge ((Nat.mul_le_mul_left _ hl).trans hle.2.2.1))
  · obtain ⟨Q,hbox,hv,hnd⟩ := hp.last_escape (by omega)
      (by rw [ha];exact hmax.trans_lt (by decide)) hi (by omega) hb hsup hm hg ht hu
    exact ⟨Q,⟨fun he => hnd (by rw [he];exact dvd_zero _),hbox,hv⟩,hnd⟩
  · obtain ⟨Q,hbox,hv,hnd⟩ := hp.joint_escape (by omega)
      (by rw [ha];exact hmax.trans_lt (by decide)) hi (by omega) hb hsup hm hg ht hu hw hs hz hbf
    exact ⟨Q,⟨fun he => hnd (by rw [he];exact dvd_zero _),hbox,hv⟩,hnd⟩


end
end Koala7039.Projection
