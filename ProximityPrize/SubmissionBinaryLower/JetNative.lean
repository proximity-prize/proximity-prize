import ProximityPrize.SubmissionBinaryLower.JetComplete
import ProximityPrize.SubmissionBinaryLower.NativePlaceRationalContact6407

namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
open Polynomial B6407NativePlace
noncomputable section

variable {F : Type*} [Field F]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E

def finite (x : F) : Place E where
  ord := B6407NativePlace.ord x
  mul := fun hx hy => ord_mul x hx hy
  pow := fun hx n => ord_pow x hx n
  div := fun hx hy => ord_div x hx hy
  add := fun hx hy hs => min_le_ord_add x hx hy hs
  lt := fun hx hy h => ord_add_of_lt x hx hy h

def infinity (F : Type*) [Field F] : Place (FractionRing F[X]) where
  ord := fun x => -spatialDegree x
  mul := fun hx hy => by rw [spatialDegree_mul hx hy]; ring
  pow := fun hx n => by rw [spatialDegree_pow hx n]; ring
  div := fun hx hy => by rw [spatialDegree_div hx hy]; ring
  add := fun _ _ hs => by
    have := spatialDegree_add_le hs
    omega
  lt := by
    intro x y hx hy h
    obtain ⟨hn,he⟩ := spatialDegree_add_of_lt hy hx (by omega)
    rw [add_comm]
    exact ⟨hn,congrArg Neg.neg he⟩

variable [CharP F 2] [PerfectRing F 2]

def nativeDerivative (F : Type*) [Field F] [CharP F 2] [PerfectRing F 2] :
    Rules (FractionRing F[X]) where
  dx := rationalDerivative
  add := rationalDerivative_add
  mul := rationalDerivative_mul
  sq := rationalDerivative_square
  div := rationalDerivative_div

theorem native_certificate (J e : F[X]) (hJ : J ≠ 0) (he : e ≠ 0)
    (ha : (J*e).derivative ≠ 0)
    (cop : ∀ x : F, (J.rootMultiplicity x : ℤ)=1 → (e.rootMultiplicity x : ℤ)=0)
    (f : E) (fn : f ≠ 0) (fd : rationalDerivative f ≠ 0)
    (H Z Y : ℤ) (hh : 0 < H) (hz : Z=H*(e.natDegree:ℤ)) (hy : 0 ≤ Y)
    (cap : ∀ i : ℕ, 4*H*((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ 8*Z+Y) :
    ∃ (k : Branch) (w : E), w ≠ 0 ∧ H*spatialDegree w ≤ Price k Z Y ∧
      ∀ x : F, Local k (J.rootMultiplicity x : ℤ) (ord x f) (ord x (f+1))
        (ord x (rationalDerivative f / f)) (ord x w) := by
  obtain ⟨d,N⟩ := native_exists F
  have hd : (nativeDerivative F).dx (φ X) = 1 := by
    change rationalDerivative (φ X) = 1
    rw [rationalDerivative_algebraMap,derivative_X,map_one]
  have heq : d.d1 f = rationalDerivative f :=
    N.d1_eq rational_square_parity (nativeDerivative F) hd f
  have hx : ∀ P : F[X], P ≠ 0 → φ P ≠ 0 := fun P hp =>
    (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr hp
  have ip (a : F[X]) : (infinity F).ord (φ a) = -(a.natDegree:ℤ) :=
    congrArg Neg.neg (spatialDegree_algebraMap a)
  have ep (x : F) (a : F[X]) : (finite x).ord (φ a) = (a.rootMultiplicity x : ℤ) :=
    ord_algebraMap x a
  obtain ⟨k,w,wn,deg,localBounds⟩ := N.certificate rational_square_parity
    (infinity F) ip finite ep J e (hx J hJ) (hx e he) ha
    (fun x => by rw [ep,ep]; exact cop x) f fn (by rwa [heq]) H Z Y hh hz hy cap
  refine ⟨k,w,wn,?_,?_⟩
  · change -(H * -spatialDegree w) ≤ _ at deg
    simpa only [mul_neg,neg_neg] using deg
  · intro x
    have L := localBounds x
    rw [ep,heq] at L
    exact L

theorem Local.forget {k : Branch} {m b ν L V : ℤ}
    (h : Local k m b ν L V) : Local k m b 0 L V := by
  cases k <;> simp only [Local] at h ⊢
  · exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun p =>
      ⟨(h.2.2.2.2 p).1,(h.2.2.2.2 p).2.1,(h.2.2.2.2 p).2.2.1,
        fun _ h => by omega,fun _ h => by omega⟩⟩
  · exact h
  · exact h

end
end ProximityPrize.SubmissionBinaryLower.FifthJet
