import ProximityPrize.SubmissionLower.P16Arc024
import ProximityPrize.SubmissionLower.P17HalfContactGroup
import ProximityPrize.SubmissionLower.P16Arc026
import ProximityPrize.SubmissionLower.P16LinearGraph
import ProximityPrize.SubmissionLower.P16Arc037
import ProximityPrize.SubmissionLower.P17Slateord9_17Group
import ProximityPrize.SubmissionLower.P17Vale6x11Group
import ProximityPrize.SubmissionLower.P16BevelTangent
import ProximityPrize.SubmissionLower.P16AffineQuick
import ProximityPrize.SubmissionLower.P16CliffWindow
import ProximityPrize.SubmissionLower.P16Slateord6_19
import ProximityPrize.SubmissionLower.P16BevelQuartic
import ProximityPrize.SubmissionLower.P17CliffCompactGroup

section PackP16GlenNear
set_option linter.all false
set_option Elab.async false

section UnitGlenNear
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {j₀ z₀ : Slot}


def GlenNear (u w v i : ℕ) (y : Slot) (t : Test) :=
  (∀ p ∈ t, p.1.load ≤ v) ∧
  (0 < applyTo y t ∧ applyTo y t < 2130706433) ∧
  ∀ s ∈ bins u, u ≤ s.load+i → (s.load=u → w≤s.size) → s ≠ ⟨0,3,0⟩ →
    applyTo s t = if s=y then applyTo y t else 0

instance (u w v i : ℕ) (y : Slot) (t : Test) : Decidable (GlenNear u w v i y t) := by
  unfold GlenNear
  infer_instance

theorem extractGlenNear [CharP k 2130706433] (hout : pencil F ⟨0,3,0⟩ = 0) (htop : Ceiling F u w) (hu : Raw.index F ≤ u) (hf : lineX α ^ m ∣ tube α β F)
    {t : Test} (ht : GlenNear u w v i j₀ t) (hj : j₀.load=u) (hw : j₀.size=w) (hi : v+n+i < m+u) :
    localX α ^ (i+1) ∣ part F β n j₀ := by
  have hb := blended hu hf t ht.1 hi
  have hm : j₀ ∈ bins u := mem_bins.mpr hj.le
  let f := fun s => level F α β u n s * (applyTo s t : Polynomial k)
  change localX α ^ (i+1) ∣ ∑ s ∈ bins u,f s at hb
  rw [←add_sum_erase _ _ hm] at hb
  have hd : localX α ^ (i+1) ∣ ∑ s ∈ (bins u).erase j₀,f s := by
    refine Finset.dvd_sum fun s hs => ?_
    obtain ⟨hne,hs⟩ := mem_erase.mp hs
    by_cases hr : u ≤ s.load+i
    · by_cases hp : pencil F s=0
      · simp [f,level,part,hp,localCoeff]
      have hs' : s ≠ ⟨0,3,0⟩ := by rintro rfl;contradiction
      simp [f,ht.2.2 _ hs hr (fun h => htop s h hp) hs',hne]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : i+1≤u-s.load)) _) _
  have hx := (dvd_add_left hd).mp hb
  have hx₀ := ht.2.1
  have hc : IsUnit ((applyTo j₀ t : ℤ) : Polynomial k) := by
    obtain ⟨c,hc⟩ : ∃ c : ℕ,applyTo j₀ t = (c:ℤ) := ⟨(applyTo j₀ t).toNat,by omega⟩
    rw [hc,Int.cast_natCast,←Polynomial.C_eq_natCast]
    exact (isUnit_iff_ne_zero.mpr (mt (CharP.cast_eq_zero_iff k 2130706433 c).mp
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))).map Polynomial.C
  simpa only [f,level,hj,tsub_self,pow_zero,one_mul,hc.dvd_mul_right] using hx

def glenReach (u w i : ℕ) := u-w+i+2
def GlenBroad (s : Slot) := ∀ i<s.size, ∃ t,
  GlenNear s.load s.size (glenReach s.load s.size i) i s t

theorem GlenBroad.inverse (hp : GlenBroad j₀) (i : ℕ) :
    ∃ t, GlenNear j₀.load j₀.size (glenReach j₀.load j₀.size i) i j₀ t := by
  by_cases hi : j₀.size ≤ i
  · have hl : j₀.size ≤ j₀.load := by unfold Slot.size Slot.load;omega
    obtain ⟨hu,hv⟩ := diagonal (rfl : j₀.load=j₀.load) i
    exact ⟨_,fun p hp => (hu p hp).trans (by unfold glenReach;omega),by rw [hv j₀ (mem_bins.mpr le_rfl) (by omega),if_pos rfl];decide,
      fun s hs he _ _ => by rw [hv s hs he,hv j₀ (mem_bins.mpr le_rfl) (by omega),if_pos rfl]⟩
  exact hp i (by omega)

theorem glenHigh [CharP k 2130706433] (hc : Ceiling F j₀.load j₀.size)
    (hu : Raw.index F ≤ j₀.load) (hf : lineX α ^ m ∣ tube α β F)
    (hout : pencil F ⟨0,3,0⟩ = 0) (hb : GlenBroad j₀) (j i : ℕ)
    (hi : 2*i+j+2 < m) :
    localX α ^ (i+1) ∣ localCoeff β (pencil F j₀) j := by
  have hl : j₀.size ≤ j₀.load := by unfold Slot.size Slot.load;omega
  obtain ⟨t,ht⟩ := hb.inverse i
  exact remove_units j₀ (extractGlenNear hout hc hu hf ht rfl rfl (by unfold glenReach;omega))

end Pine71.Spire
end
end UnitGlenNear

section UnitGlenTest
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {j₀ z₀ : Slot}


theorem glow77t0 : GlenNear 7 7 2 0 ⟨7,0,0⟩ [⟨⟨0,0,0⟩,1⟩] := by decide +kernel
theorem glow77t1 : GlenNear 7 7 3 1 ⟨7,0,0⟩ [⟨⟨0,0,0⟩,-6⟩,⟨⟨1,0,0⟩,1⟩,⟨⟨0,0,1⟩,1⟩,⟨⟨0,1,0⟩,-1⟩] := by decide +kernel
theorem glow77t2 : GlenNear 7 7 4 2 ⟨7,0,0⟩ [⟨⟨0,0,0⟩,-10⟩,⟨⟨0,0,1⟩,3⟩,⟨⟨0,1,0⟩,-3⟩,⟨⟨3,0,0⟩,-1⟩,⟨⟨2,0,0⟩,-1⟩,⟨⟨1,0,1⟩,-1⟩,⟨⟨1,1,0⟩,1⟩,⟨⟨1,0,0⟩,5⟩,⟨⟨4,0,0⟩,1⟩] := by decide +kernel
theorem glow77t3 : GlenNear 7 7 5 3 ⟨7,0,0⟩ [⟨⟨0,0,0⟩,10⟩,⟨⟨0,0,1⟩,-5⟩,⟨⟨0,1,0⟩,6⟩,⟨⟨3,0,0⟩,-5⟩,⟨⟨2,0,0⟩,8⟩,⟨⟨1,0,1⟩,4⟩,⟨⟨1,1,0⟩,-5⟩,⟨⟨1,0,0⟩,-10⟩,⟨⟨1,2,0⟩,-1⟩,⟨⟨2,1,0⟩,3⟩,⟨⟨0,1,1⟩,-1⟩,⟨⟨0,2,0⟩,2⟩,⟨⟨3,1,0⟩,-1⟩,⟨⟨4,0,0⟩,2⟩,⟨⟨2,0,1⟩,-2⟩] := by decide +kernel
theorem glow77t4 : GlenNear 7 7 6 4 ⟨7,0,0⟩ [⟨⟨0,0,0⟩,9⟩,⟨⟨0,0,1⟩,-6⟩,⟨⟨0,1,0⟩,6⟩,⟨⟨2,0,0⟩,2⟩,⟨⟨1,0,1⟩,3⟩,⟨⟨1,1,0⟩,-3⟩,⟨⟨1,0,0⟩,-5⟩,⟨⟨1,2,0⟩,-2⟩,⟨⟨2,1,0⟩,1⟩,⟨⟨0,1,1⟩,-4⟩,⟨⟨0,2,0⟩,4⟩,⟨⟨4,0,0⟩,-1⟩,⟨⟨2,0,1⟩,-1⟩,⟨⟨5,0,0⟩,1⟩,⟨⟨2,2,0⟩,1⟩,⟨⟨0,0,2⟩,4⟩,⟨⟨1,1,1⟩,2⟩] := by decide +kernel
theorem glow77t5 : GlenNear 7 7 7 5 ⟨7,0,0⟩ [⟨⟨0,0,0⟩,-6⟩,⟨⟨0,0,1⟩,5⟩,⟨⟨0,1,0⟩,-5⟩,⟨⟨2,0,0⟩,-4⟩,⟨⟨1,0,1⟩,-4⟩,⟨⟨1,1,0⟩,4⟩,⟨⟨1,0,0⟩,5⟩,⟨⟨1,2,0⟩,3⟩,⟨⟨2,1,0⟩,-3⟩,⟨⟨0,1,1⟩,4⟩,⟨⟨0,2,0⟩,-4⟩,⟨⟨4,0,0⟩,-2⟩,⟨⟨2,0,1⟩,3⟩,⟨⟨5,0,0⟩,1⟩,⟨⟨0,0,2⟩,-4⟩,⟨⟨1,1,1⟩,-3⟩,⟨⟨3,0,1⟩,-2⟩,⟨⟨3,0,0⟩,3⟩,⟨⟨3,1,0⟩,2⟩,⟨⟨4,1,0⟩,-1⟩,⟨⟨2,2,0⟩,-2⟩] := by decide +kernel
theorem glow77t6 : GlenNear 7 7 8 6 ⟨7,0,0⟩ [⟨⟨0,0,0⟩,1⟩,⟨⟨0,0,1⟩,-1⟩,⟨⟨0,1,0⟩,1⟩,⟨⟨2,0,0⟩,1⟩,⟨⟨1,0,1⟩,1⟩,⟨⟨1,1,0⟩,-1⟩,⟨⟨1,0,0⟩,-1⟩,⟨⟨1,2,0⟩,-1⟩,⟨⟨2,1,0⟩,1⟩,⟨⟨0,1,1⟩,-1⟩,⟨⟨0,2,0⟩,1⟩,⟨⟨4,0,0⟩,1⟩,⟨⟨2,0,1⟩,-1⟩,⟨⟨5,0,0⟩,-1⟩,⟨⟨0,0,2⟩,1⟩,⟨⟨1,1,1⟩,1⟩,⟨⟨3,0,1⟩,1⟩,⟨⟨3,0,0⟩,-1⟩,⟨⟨3,1,0⟩,-1⟩,⟨⟨4,1,0⟩,1⟩,⟨⟨2,2,0⟩,1⟩,⟨⟨6,0,0⟩,1⟩] := by decide +kernel

theorem glow77 : GlenBroad ⟨7,0,0⟩ := by
  intro i hi
  change i<7 at hi
  interval_cases i
  · exact ⟨_,glow77t0⟩
  · exact ⟨_,glow77t1⟩
  · exact ⟨_,glow77t2⟩
  · exact ⟨_,glow77t3⟩
  · exact ⟨_,glow77t4⟩
  · exact ⟨_,glow77t5⟩
  · exact ⟨_,glow77t6⟩

end Pine71.Spire
end
end UnitGlenTest

section UnitThirdTest77
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {j₀ z₀ : Slot}


theorem third77t0 : Near 7 7 1 0 ⟨7,0,0⟩ [⟨⟨0,0,0⟩,1⟩] := by decide +kernel
theorem third77t1 : Near 7 7 3 1 ⟨7,0,0⟩ [⟨⟨0,0,0⟩,-6⟩,⟨⟨1,0,0⟩,1⟩,⟨⟨0,0,1⟩,1⟩,⟨⟨0,1,0⟩,-1⟩] := by decide +kernel
theorem third77t2 : Near 7 7 5 2 ⟨7,0,0⟩ [⟨⟨0,0,0⟩,-30⟩,⟨⟨1,0,0⟩,15⟩,⟨⟨0,0,1⟩,10⟩,⟨⟨0,1,0⟩,-13⟩,⟨⟨1,0,1⟩,-3⟩,⟨⟨1,1,0⟩,5⟩,⟨⟨2,0,0⟩,-5⟩,⟨⟨4,0,0⟩,1⟩,⟨⟨0,1,1⟩,2⟩,⟨⟨0,2,0⟩,-4⟩,⟨⟨2,1,0⟩,-1⟩,⟨⟨1,2,0⟩,1⟩] := by decide +kernel
theorem third77t3 : Near 7 7 6 3 ⟨7,0,0⟩ [⟨⟨0,0,0⟩,-6⟩,⟨⟨1,0,0⟩,5⟩,⟨⟨0,0,1⟩,3⟩,⟨⟨0,1,0⟩,-4⟩,⟨⟨1,0,1⟩,-2⟩,⟨⟨1,1,0⟩,3⟩,⟨⟨4,0,0⟩,-2⟩,⟨⟨0,1,1⟩,1⟩,⟨⟨0,2,0⟩,-2⟩,⟨⟨1,2,0⟩,1⟩,⟨⟨2,0,1⟩,1⟩,⟨⟨3,0,0⟩,3⟩,⟨⟨3,1,0⟩,1⟩,⟨⟨2,1,0⟩,-2⟩,⟨⟨2,0,0⟩,-4⟩,⟨⟨5,0,0⟩,1⟩] := by decide +kernel
theorem third77t4 : Near 7 7 7 4 ⟨7,0,0⟩ [⟨⟨0,0,0⟩,9⟩,⟨⟨1,0,0⟩,-5⟩,⟨⟨0,0,1⟩,-6⟩,⟨⟨0,1,0⟩,6⟩,⟨⟨1,0,1⟩,3⟩,⟨⟨1,1,0⟩,-3⟩,⟨⟨4,0,0⟩,-1⟩,⟨⟨0,1,1⟩,-4⟩,⟨⟨0,2,0⟩,4⟩,⟨⟨1,2,0⟩,-2⟩,⟨⟨2,0,1⟩,-1⟩,⟨⟨2,1,0⟩,1⟩,⟨⟨2,0,0⟩,2⟩,⟨⟨5,0,0⟩,1⟩,⟨⟨2,2,0⟩,1⟩,⟨⟨0,0,2⟩,4⟩,⟨⟨0,3,0⟩,3⟩,⟨⟨1,1,1⟩,2⟩] := by decide +kernel
theorem third77t5 : Near 7 7 8 5 ⟨7,0,0⟩ [⟨⟨0,0,0⟩,-6⟩,⟨⟨1,0,0⟩,5⟩,⟨⟨0,0,1⟩,5⟩,⟨⟨0,1,0⟩,-5⟩,⟨⟨1,0,1⟩,-4⟩,⟨⟨1,1,0⟩,4⟩,⟨⟨4,0,0⟩,-2⟩,⟨⟨0,1,1⟩,4⟩,⟨⟨0,2,0⟩,-4⟩,⟨⟨1,2,0⟩,3⟩,⟨⟨2,0,1⟩,3⟩,⟨⟨2,1,0⟩,-3⟩,⟨⟨2,0,0⟩,-4⟩,⟨⟨5,0,0⟩,1⟩,⟨⟨0,0,2⟩,-4⟩,⟨⟨1,1,1⟩,-3⟩,⟨⟨3,0,1⟩,-2⟩,⟨⟨3,0,0⟩,3⟩,⟨⟨3,1,0⟩,2⟩,⟨⟨4,1,0⟩,-1⟩,⟨⟨0,3,0⟩,-3⟩,⟨⟨2,2,0⟩,-2⟩] := by decide +kernel
theorem third77t6 : Near 7 7 9 6 ⟨7,0,0⟩ [⟨⟨0,0,0⟩,1⟩,⟨⟨1,0,0⟩,-1⟩,⟨⟨0,0,1⟩,-1⟩,⟨⟨0,1,0⟩,1⟩,⟨⟨1,0,1⟩,1⟩,⟨⟨1,1,0⟩,-1⟩,⟨⟨4,0,0⟩,1⟩,⟨⟨0,1,1⟩,-1⟩,⟨⟨0,2,0⟩,1⟩,⟨⟨1,2,0⟩,-1⟩,⟨⟨2,0,1⟩,-1⟩,⟨⟨2,1,0⟩,1⟩,⟨⟨2,0,0⟩,1⟩,⟨⟨5,0,0⟩,-1⟩,⟨⟨0,0,2⟩,1⟩,⟨⟨1,1,1⟩,1⟩,⟨⟨3,0,1⟩,1⟩,⟨⟨3,0,0⟩,-1⟩,⟨⟨3,1,0⟩,-1⟩,⟨⟨4,1,0⟩,1⟩,⟨⟨0,3,0⟩,1⟩,⟨⟨2,2,0⟩,1⟩,⟨⟨6,0,0⟩,1⟩] := by decide +kernel

theorem third77 : Broad ⟨7,0,0⟩ := by
  intro i hi
  change i<7 at hi
  interval_cases i
  · exact ⟨_,third77t0⟩
  · exact ⟨_,third77t1⟩
  · exact ⟨_,third77t2⟩
  · exact ⟨_,third77t3⟩
  · exact ⟨_,third77t4⟩
  · exact ⟨_,third77t5⟩
  · exact ⟨_,third77t6⟩

end Pine71.Spire
end
end UnitThirdTest77

section UnitGlenCollect
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire.Third
open Polynomial Polynomial.Bivariate Finset
open Contact Raw
open scoped Classical

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G : Curve k} {H : Form k} {α β : k}
local notation "XX" => Polynomial.X (R:=k)
local notation "ZZ" => Polynomial.X (R:=Polynomial k)


variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

theorem glen_at [CharP k 2130706433] {j₀ : Slot}
    (hu : Raw.index H ≤ j₀.load) (hf : lineX α ^ m ∣ tube α β H)
    (hc : Ceiling H j₀.load j₀.size)
    (hout : pencil H ⟨0,3,0⟩ = 0) (hp : GlenBroad j₀) (hn : pencil H j₀ ≠ 0) :
    m ≤ pitch 2 α β (pencil H j₀) + 2 := by
  rw [←Nat.sub_le_iff_le_add]
  refine (pitch_iff (by decide) hn).mpr fun i j h => ?_
  have he := glenHigh hc hu hf hout hp j i (by omega)
  rw [localX,X_sub_C_pow_dvd_iff,←taylor_apply,X_pow_dvd_iff] at he
  exact he i (by omega)

theorem collectGlen [CharP k 2130706433] (hp : Prime H) (hl : 2 ≤ H.totalDegree)
    (hb : H.totalDegree < 2130706433)
    (hi : Function.Injective pin) (hn : Fintype.card ι=262144)
    (ht : ∀ i,lineX (pin i) ^ (μ i) ∣ tube (pin i) (msg i) H)
    (h : Comparison pin msg d) {j₀ : Slot}
    (hu : Raw.index H ≤ j₀.load) (hc : Ceiling H j₀.load j₀.size) 
    (hout : pencil H ⟨0,3,0⟩ = 0) (hk : Broad j₀) (hd : GlenBroad j₀) (hj : pencil H j₀ ≠ 0) (hz : j₀.load=7) :
    ∃ s : Split ι,s.Valid H.totalDegree (Raw.index H) j₀.size d (altitude d H) μ ∧
      ∀ i,μ i ≤ 2*s.vertical i+s.full i+2 := by
  let G := pencil H j₀
  have he : G.natDegree+j₀.size ≤ H.totalDegree := by
    have hc : G.coeff G.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hj
    rw [show G=pencil H j₀ from rfl,pencil_read] at hc
    have hd := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
    have hl := triplet_degree (recorded j₀ G.natDegree)
    rw [record_triplet,record_zero] at hl
    exact (Nat.add_comm ..).trans_le (hl.le.trans hd)
  have hg : G ≠ 0 := hj
  obtain ⟨M⟩ := layers_exist hg (by omega)
  have he' : excess d G + d*(G.natDegree+j₀.size) ≤ altitude d H := by
    rw [mul_add,add_comm (excess ..),Nat.add_right_comm,←ridge_split d hg]
    exact ridge_pencil H d j₀ hj
  refine ⟨_,data hb hp hl hi hn ht h hg he he' (fun i => three_at hu (ht i) hc hk hj)
    (fun i => Half.bound (.inr hz) hu (ht i) hc hk hj)
    (fun h => by have h' := h.2.2.2;have : j₀.load ≤ 3*j₀.size := by unfold Slot.load Slot.size;omega
                 omega) M,?_⟩
  intro i
  have hv := M.local_bound (by decide : 0<2) (pin i) (msg i)
  rw [mul_comm _ 2] at hv
  refine (glen_at hu (ht i) hc hout hd hj).trans (Nat.add_le_add_right (hv.trans ?_) _)
  apply Nat.add_le_add_left
  exact le_of_eq (sum_congr rfl fun j hy =>
    congrArg (fun a => j*a) (pitch_add (M.members j hy).ne (pin i) (msg i)).symm)

end Pine71.Spire.Third
end
end UnitGlenCollect

section UnitThirdTest41
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {j₀ z₀ : Slot}


theorem third41t0 : Near 7 4 3 0 ⟨1,3,0⟩ [⟨⟨3,0,0⟩,1⟩,⟨⟨0,0,0⟩,-7⟩,⟨⟨1,0,0⟩,5⟩,⟨⟨2,0,0⟩,-3⟩] := by decide +kernel
theorem third41t1 : Near 7 4 5 1 ⟨1,3,0⟩ [⟨⟨1,0,0⟩,46⟩,⟨⟨2,0,0⟩,-11⟩,⟨⟨0,0,1⟩,34⟩,⟨⟨0,1,0⟩,-46⟩,⟨⟨1,0,1⟩,-7⟩,⟨⟨1,1,0⟩,13⟩,⟨⟨4,0,0⟩,1⟩,⟨⟨1,2,0⟩,2⟩,⟨⟨0,2,0⟩,-12⟩,⟨⟨2,1,0⟩,-2⟩,⟨⟨0,1,1⟩,6⟩,⟨⟨0,0,0⟩,-126⟩] := by decide +kernel
theorem third41t2 : Near 7 4 6 2 ⟨1,3,0⟩ [⟨⟨1,0,0⟩,10⟩,⟨⟨2,0,0⟩,-5⟩,⟨⟨0,0,1⟩,5⟩,⟨⟨0,1,0⟩,-5⟩,⟨⟨1,0,1⟩,-3⟩,⟨⟨1,1,0⟩,3⟩,⟨⟨4,0,0⟩,1⟩,⟨⟨2,1,0⟩,-1⟩,⟨⟨0,0,0⟩,-14⟩,⟨⟨2,0,1⟩,1⟩,⟨⟨3,0,0⟩,1⟩,⟨⟨5,0,0⟩,-1⟩,⟨⟨0,3,0⟩,2⟩] := by decide +kernel
theorem third41t3 : Near 7 4 7 3 ⟨1,3,0⟩ [⟨⟨1,0,0⟩,10⟩,⟨⟨2,0,0⟩,-10⟩,⟨⟨0,0,1⟩,4⟩,⟨⟨0,1,0⟩,-5⟩,⟨⟨1,0,1⟩,-5⟩,⟨⟨1,1,0⟩,6⟩,⟨⟨4,0,0⟩,-5⟩,⟨⟨2,1,0⟩,-5⟩,⟨⟨0,0,0⟩,-7⟩,⟨⟨2,0,1⟩,4⟩,⟨⟨3,0,0⟩,8⟩,⟨⟨0,3,0⟩,1⟩,⟨⟨1,1,1⟩,-1⟩,⟨⟨0,2,0⟩,-2⟩,⟨⟨0,1,1⟩,1⟩,⟨⟨2,2,0⟩,-1⟩,⟨⟨3,1,0⟩,3⟩,⟨⟨4,1,0⟩,-1⟩,⟨⟨3,0,1⟩,-2⟩,⟨⟨5,0,0⟩,2⟩,⟨⟨1,2,0⟩,2⟩] := by decide +kernel

theorem third41 : Broad ⟨1,3,0⟩ := by
  intro i hi
  change i<4 at hi
  interval_cases i
  · exact ⟨_,third41t0⟩
  · exact ⟨_,third41t1⟩
  · exact ⟨_,third41t2⟩
  · exact ⟨_,third41t3⟩

end Pine71.Spire
end
end UnitThirdTest41

section UnitThirdTest42
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {j₀ z₀ : Slot}


theorem third42t0 : Near 7 4 3 0 ⟨2,1,1⟩ [⟨⟨1,1,0⟩,1⟩,⟨⟨1,0,0⟩,9⟩,⟨⟨0,0,0⟩,-21⟩,⟨⟨0,1,0⟩,-4⟩,⟨⟨2,0,0⟩,-2⟩] := by decide +kernel
theorem third42t1 : Near 7 4 5 1 ⟨2,1,1⟩ [⟨⟨0,0,1⟩,-41⟩,⟨⟨1,0,1⟩,8⟩,⟨⟨0,2,0⟩,10⟩,⟨⟨2,0,0⟩,18⟩,⟨⟨0,0,0⟩,168⟩,⟨⟨1,0,0⟩,-63⟩,⟨⟨1,1,0⟩,-14⟩,⟨⟨0,1,0⟩,53⟩,⟨⟨3,0,0⟩,-3⟩,⟨⟨2,1,0⟩,2⟩,⟨⟨1,2,0⟩,-1⟩,⟨⟨0,1,1⟩,-5⟩] := by decide +kernel
theorem third42t2 : Near 7 4 6 2 ⟨2,1,1⟩ [⟨⟨0,0,1⟩,21⟩,⟨⟨1,0,1⟩,-8⟩,⟨⟨0,2,0⟩,-8⟩,⟨⟨2,0,0⟩,-15⟩,⟨⟨0,0,0⟩,-56⟩,⟨⟨1,0,0⟩,30⟩,⟨⟨1,1,0⟩,11⟩,⟨⟨0,1,0⟩,-25⟩,⟨⟨3,0,0⟩,7⟩,⟨⟨2,1,0⟩,-4⟩,⟨⟨1,2,0⟩,2⟩,⟨⟨0,1,1⟩,5⟩,⟨⟨2,0,1⟩,2⟩,⟨⟨3,1,0⟩,1⟩,⟨⟨4,0,0⟩,-3⟩,⟨⟨5,0,0⟩,1⟩,⟨⟨0,3,0⟩,-1⟩,⟨⟨0,0,2⟩,-2⟩] := by decide +kernel
theorem third42t3 : Near 7 4 7 3 ⟨2,1,1⟩ [⟨⟨0,0,1⟩,-24⟩,⟨⟨1,0,1⟩,15⟩,⟨⟨0,2,0⟩,12⟩,⟨⟨2,0,0⟩,20⟩,⟨⟨0,0,0⟩,42⟩,⟨⟨1,0,0⟩,-30⟩,⟨⟨1,1,0⟩,-16⟩,⟨⟨0,1,0⟩,25⟩,⟨⟨3,0,0⟩,-12⟩,⟨⟨1,2,0⟩,-6⟩,⟨⟨2,0,1⟩,-8⟩,⟨⟨3,1,0⟩,-4⟩,⟨⟨4,0,0⟩,6⟩,⟨⟨5,0,0⟩,-2⟩,⟨⟨0,0,2⟩,10⟩,⟨⟨1,1,1⟩,5⟩,⟨⟨4,1,0⟩,1⟩,⟨⟨0,1,1⟩,-11⟩,⟨⟨0,3,0⟩,3⟩,⟨⟨2,2,0⟩,2⟩,⟨⟨3,0,1⟩,3⟩,⟨⟨2,1,0⟩,9⟩] := by decide +kernel

theorem third42 : Broad ⟨2,1,1⟩ := by
  intro i hi
  change i<4 at hi
  interval_cases i
  · exact ⟨_,third42t0⟩
  · exact ⟨_,third42t1⟩
  · exact ⟨_,third42t2⟩
  · exact ⟨_,third42t3⟩

end Pine71.Spire
end
end UnitThirdTest42

section UnitThirdTest53
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {j₀ z₀ : Slot}


theorem third53t0 : Near 7 5 2 0 ⟨3,2,0⟩ [⟨⟨2,0,0⟩,1⟩,⟨⟨0,0,0⟩,14⟩,⟨⟨1,0,0⟩,-5⟩] := by decide +kernel
theorem third53t1 : Near 7 5 4 1 ⟨3,2,0⟩ [⟨⟨2,0,0⟩,-11⟩,⟨⟨0,0,0⟩,-126⟩,⟨⟨1,0,0⟩,46⟩,⟨⟨0,0,1⟩,26⟩,⟨⟨0,1,0⟩,-26⟩,⟨⟨1,0,1⟩,-5⟩,⟨⟨1,1,0⟩,5⟩,⟨⟨4,0,0⟩,1⟩] := by decide +kernel
theorem third53t2 : Near 7 5 5 2 ⟨3,2,0⟩ [⟨⟨2,0,0⟩,-45⟩,⟨⟨0,0,0⟩,-126⟩,⟨⟨1,0,0⟩,80⟩,⟨⟨0,0,1⟩,49⟩,⟨⟨0,1,0⟩,-65⟩,⟨⟨1,0,1⟩,-23⟩,⟨⟨1,1,0⟩,35⟩,⟨⟨4,0,0⟩,-7⟩,⟨⟨0,1,1⟩,12⟩,⟨⟨0,2,0⟩,-24⟩,⟨⟨3,0,0⟩,21⟩,⟨⟨2,1,0⟩,-15⟩,⟨⟨1,2,0⟩,8⟩,⟨⟨2,0,1⟩,7⟩,⟨⟨3,1,0⟩,4⟩,⟨⟨5,0,0⟩,1⟩] := by decide +kernel
theorem third53t3 : Near 7 5 6 3 ⟨3,2,0⟩ [⟨⟨0,0,0⟩,14⟩,⟨⟨1,0,0⟩,-5⟩,⟨⟨0,0,1⟩,-10⟩,⟨⟨0,1,0⟩,10⟩,⟨⟨1,0,1⟩,4⟩,⟨⟨1,1,0⟩,-4⟩,⟨⟨4,0,0⟩,-2⟩,⟨⟨0,1,1⟩,-8⟩,⟨⟨0,2,0⟩,8⟩,⟨⟨3,0,0⟩,2⟩,⟨⟨2,1,0⟩,1⟩,⟨⟨1,2,0⟩,-4⟩,⟨⟨2,0,1⟩,-1⟩,⟨⟨5,0,0⟩,1⟩,⟨⟨0,3,0⟩,7⟩,⟨⟨1,1,1⟩,4⟩,⟨⟨0,0,2⟩,8⟩,⟨⟨2,2,0⟩,2⟩] := by decide +kernel
theorem third53t4 : Near 7 5 7 4 ⟨3,2,0⟩ [⟨⟨0,0,0⟩,14⟩,⟨⟨1,0,0⟩,-9⟩,⟨⟨0,0,1⟩,-10⟩,⟨⟨0,1,0⟩,10⟩,⟨⟨1,0,1⟩,6⟩,⟨⟨1,1,0⟩,-6⟩,⟨⟨0,1,1⟩,-7⟩,⟨⟨0,2,0⟩,7⟩,⟨⟨3,0,0⟩,-2⟩,⟨⟨2,1,0⟩,3⟩,⟨⟨2,0,1⟩,-3⟩,⟨⟨5,0,0⟩,1⟩,⟨⟨0,3,0⟩,5⟩,⟨⟨0,0,2⟩,7⟩,⟨⟨2,2,0⟩,2⟩,⟨⟨3,0,1⟩,1⟩,⟨⟨2,0,0⟩,5⟩,⟨⟨3,1,0⟩,-1⟩,⟨⟨1,2,0⟩,-4⟩,⟨⟨1,1,1⟩,4⟩,⟨⟨6,0,0⟩,-1⟩] := by decide +kernel

theorem third53 : Broad ⟨3,2,0⟩ := by
  intro i hi
  change i<5 at hi
  interval_cases i
  · exact ⟨_,third53t0⟩
  · exact ⟨_,third53t1⟩
  · exact ⟨_,third53t2⟩
  · exact ⟨_,third53t3⟩
  · exact ⟨_,third53t4⟩

end Pine71.Spire
end
end UnitThirdTest53

section UnitThirdTest54
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {j₀ z₀ : Slot}


theorem third54t0 : Near 7 5 2 0 ⟨4,0,1⟩ [⟨⟨0,1,0⟩,1⟩,⟨⟨1,0,0⟩,-1⟩,⟨⟨0,0,0⟩,7⟩] := by decide +kernel
theorem third54t1 : Near 7 5 4 1 ⟨4,0,1⟩ [⟨⟨0,0,1⟩,-12⟩,⟨⟨0,0,0⟩,42⟩,⟨⟨1,0,0⟩,-32⟩,⟨⟨2,0,0⟩,17⟩,⟨⟨0,1,0⟩,12⟩,⟨⟨1,1,0⟩,-7⟩,⟨⟨4,0,0⟩,1⟩,⟨⟨3,0,0⟩,-6⟩,⟨⟨1,0,1⟩,5⟩,⟨⟨2,1,0⟩,2⟩] := by decide +kernel
theorem third54t2 : Near 7 5 5 2 ⟨4,0,1⟩ [⟨⟨0,0,1⟩,-11⟩,⟨⟨1,0,0⟩,-10⟩,⟨⟨2,0,0⟩,-5⟩,⟨⟨0,1,0⟩,15⟩,⟨⟨1,1,0⟩,-1⟩,⟨⟨4,0,0⟩,-7⟩,⟨⟨3,0,0⟩,9⟩,⟨⟨0,1,1⟩,-2⟩,⟨⟨0,2,0⟩,4⟩,⟨⟨2,0,1⟩,3⟩,⟨⟨1,0,1⟩,-1⟩,⟨⟨3,1,0⟩,2⟩,⟨⟨0,0,0⟩,42⟩,⟨⟨2,1,0⟩,-3⟩,⟨⟨5,0,0⟩,3⟩] := by decide +kernel
theorem third54t3 : Near 7 5 6 3 ⟨4,0,1⟩ [⟨⟨0,0,1⟩,19⟩,⟨⟨1,0,0⟩,20⟩,⟨⟨2,0,0⟩,-10⟩,⟨⟨0,1,0⟩,-20⟩,⟨⟨1,1,0⟩,10⟩,⟨⟨4,0,0⟩,-1⟩,⟨⟨3,0,0⟩,4⟩,⟨⟨0,1,1⟩,9⟩,⟨⟨0,2,0⟩,-10⟩,⟨⟨2,0,1⟩,3⟩,⟨⟨1,0,1⟩,-9⟩,⟨⟨3,1,0⟩,1⟩,⟨⟨0,0,0⟩,-35⟩,⟨⟨2,1,0⟩,-4⟩,⟨⟨0,0,2⟩,-8⟩,⟨⟨1,2,0⟩,4⟩,⟨⟨2,2,0⟩,-1⟩,⟨⟨0,3,0⟩,-4⟩,⟨⟨1,1,1⟩,-3⟩] := by decide +kernel
theorem third54t4 : Near 7 5 7 4 ⟨4,0,1⟩ [⟨⟨0,0,1⟩,-5⟩,⟨⟨0,1,1⟩,-3⟩,⟨⟨2,0,1⟩,-3⟩,⟨⟨1,0,1⟩,4⟩,⟨⟨0,0,2⟩,3⟩,⟨⟨1,1,1⟩,2⟩,⟨⟨3,0,1⟩,2⟩,⟨⟨6,0,0⟩,1⟩,⟨⟨0,1,0⟩,5⟩,⟨⟨0,0,0⟩,7⟩,⟨⟨1,0,0⟩,-6⟩,⟨⟨1,1,0⟩,-4⟩,⟨⟨4,0,0⟩,3⟩,⟨⟨2,1,0⟩,3⟩,⟨⟨0,2,0⟩,3⟩,⟨⟨1,2,0⟩,-2⟩,⟨⟨2,0,0⟩,5⟩,⟨⟨0,3,0⟩,1⟩,⟨⟨2,2,0⟩,1⟩,⟨⟨3,0,0⟩,-4⟩,⟨⟨3,1,0⟩,-2⟩,⟨⟨4,1,0⟩,1⟩,⟨⟨5,0,0⟩,-2⟩] := by decide +kernel

theorem third54 : Broad ⟨4,0,1⟩ := by
  intro i hi
  change i<5 at hi
  interval_cases i
  · exact ⟨_,third54t0⟩
  · exact ⟨_,third54t1⟩
  · exact ⟨_,third54t2⟩
  · exact ⟨_,third54t3⟩
  · exact ⟨_,third54t4⟩

end Pine71.Spire
end
end UnitThirdTest54

section UnitThirdTest65
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {j₀ z₀ : Slot}


theorem third65t0 : Near 7 6 2 0 ⟨5,1,0⟩ [⟨⟨1,0,0⟩,1⟩,⟨⟨0,0,0⟩,-7⟩] := by decide +kernel
theorem third65t1 : Near 7 6 4 1 ⟨5,1,0⟩ [⟨⟨0,1,0⟩,8⟩,⟨⟨2,0,0⟩,2⟩,⟨⟨0,0,0⟩,42⟩,⟨⟨1,0,0⟩,-12⟩,⟨⟨0,0,1⟩,-8⟩,⟨⟨1,0,1⟩,1⟩,⟨⟨1,1,0⟩,-1⟩] := by decide +kernel
theorem third65t2 : Near 7 6 5 2 ⟨5,1,0⟩ [⟨⟨0,1,0⟩,1⟩,⟨⟨2,0,0⟩,5⟩,⟨⟨1,0,0⟩,-5⟩,⟨⟨0,0,1⟩,-1⟩,⟨⟨1,0,1⟩,2⟩,⟨⟨1,1,0⟩,-2⟩,⟨⟨2,1,0⟩,1⟩,⟨⟨3,0,0⟩,-3⟩,⟨⟨4,0,0⟩,1⟩,⟨⟨2,0,1⟩,-1⟩] := by decide +kernel
theorem third65t3 : Near 7 6 6 3 ⟨5,1,0⟩ [⟨⟨0,1,0⟩,-18⟩,⟨⟨2,0,0⟩,-20⟩,⟨⟨1,0,0⟩,25⟩,⟨⟨0,0,1⟩,14⟩,⟨⟨1,0,1⟩,-10⟩,⟨⟨1,1,0⟩,14⟩,⟨⟨2,1,0⟩,-9⟩,⟨⟨3,0,0⟩,14⟩,⟨⟨4,0,0⟩,-8⟩,⟨⟨2,0,1⟩,5⟩,⟨⟨3,1,0⟩,4⟩,⟨⟨0,0,0⟩,-28⟩,⟨⟨0,1,1⟩,4⟩,⟨⟨0,2,0⟩,-8⟩,⟨⟨1,2,0⟩,4⟩,⟨⟨5,0,0⟩,3⟩,⟨⟨0,3,0⟩,1⟩] := by decide +kernel
theorem third65t4 : Near 7 6 7 4 ⟨5,1,0⟩ [⟨⟨0,1,0⟩,-14⟩,⟨⟨2,0,0⟩,-10⟩,⟨⟨1,0,0⟩,15⟩,⟨⟨0,0,1⟩,14⟩,⟨⟨1,0,1⟩,-9⟩,⟨⟨1,1,0⟩,9⟩,⟨⟨2,1,0⟩,-5⟩,⟨⟨3,0,0⟩,6⟩,⟨⟨4,0,0⟩,-3⟩,⟨⟨2,0,1⟩,5⟩,⟨⟨3,1,0⟩,2⟩,⟨⟨0,0,0⟩,-21⟩,⟨⟨0,1,1⟩,8⟩,⟨⟨0,2,0⟩,-8⟩,⟨⟨1,2,0⟩,4⟩,⟨⟨5,0,0⟩,1⟩,⟨⟨1,1,1⟩,-4⟩,⟨⟨0,0,2⟩,-8⟩,⟨⟨2,2,0⟩,-1⟩,⟨⟨0,3,0⟩,-3⟩,⟨⟨3,0,1⟩,-2⟩] := by decide +kernel
theorem third65t5 : Near 7 6 8 5 ⟨5,1,0⟩ [⟨⟨0,1,0⟩,6⟩,⟨⟨0,0,1⟩,-6⟩,⟨⟨1,0,1⟩,5⟩,⟨⟨1,1,0⟩,-5⟩,⟨⟨2,1,0⟩,4⟩,⟨⟨2,0,1⟩,-4⟩,⟨⟨3,1,0⟩,-3⟩,⟨⟨0,1,1⟩,-5⟩,⟨⟨0,2,0⟩,5⟩,⟨⟨1,2,0⟩,-4⟩,⟨⟨1,1,1⟩,4⟩,⟨⟨0,0,2⟩,5⟩,⟨⟨2,2,0⟩,3⟩,⟨⟨0,3,0⟩,4⟩,⟨⟨3,0,1⟩,3⟩,⟨⟨4,1,0⟩,2⟩,⟨⟨6,0,0⟩,1⟩,⟨⟨0,0,0⟩,7⟩,⟨⟨2,0,0⟩,5⟩,⟨⟨1,0,0⟩,-6⟩,⟨⟨3,0,0⟩,-4⟩,⟨⟨5,0,0⟩,-2⟩,⟨⟨4,0,0⟩,3⟩] := by decide +kernel

theorem third65 : Broad ⟨5,1,0⟩ := by
  intro i hi
  change i<6 at hi
  interval_cases i
  · exact ⟨_,third65t0⟩
  · exact ⟨_,third65t1⟩
  · exact ⟨_,third65t2⟩
  · exact ⟨_,third65t3⟩
  · exact ⟨_,third65t4⟩
  · exact ⟨_,third65t5⟩

end Pine71.Spire
end
end UnitThirdTest65

section UnitSixthTest31
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {j₀ z₀ : Slot}


theorem sixth31t0 : Near 6 3 3 0 ⟨1,1,1⟩ [⟨⟨1,1,0⟩,1⟩,⟨⟨1,0,0⟩,7⟩,⟨⟨0,0,0⟩,-12⟩,⟨⟨0,1,0⟩,-3⟩,⟨⟨2,0,0⟩,-2⟩] := by decide +kernel
theorem sixth31t1 : Near 6 3 4 1 ⟨1,1,1⟩ [⟨⟨0,0,1⟩,-8⟩,⟨⟨1,0,1⟩,2⟩,⟨⟨0,2,0⟩,2⟩,⟨⟨2,0,0⟩,7⟩,⟨⟨0,0,0⟩,30⟩,⟨⟨1,0,0⟩,-15⟩,⟨⟨1,1,0⟩,-4⟩,⟨⟨0,1,0⟩,11⟩,⟨⟨4,0,0⟩,1⟩,⟨⟨2,1,0⟩,1⟩,⟨⟨3,0,0⟩,-3⟩] := by decide +kernel
theorem sixth31t2 : Near 6 3 5 2 ⟨1,1,1⟩ [⟨⟨0,0,1⟩,15⟩,⟨⟨1,0,1⟩,-8⟩,⟨⟨0,2,0⟩,-6⟩,⟨⟨2,0,0⟩,-12⟩,⟨⟨0,0,0⟩,-30⟩,⟨⟨1,0,0⟩,20⟩,⟨⟨0,1,0⟩,-16⟩,⟨⟨4,0,0⟩,-2⟩,⟨⟨2,1,0⟩,-4⟩,⟨⟨3,0,0⟩,6⟩,⟨⟨0,1,1⟩,5⟩,⟨⟨3,1,0⟩,1⟩,⟨⟨1,2,0⟩,2⟩,⟨⟨2,0,1⟩,3⟩,⟨⟨1,1,0⟩,9⟩] := by decide +kernel

theorem sixth31 : Broad ⟨1,1,1⟩ := by
  intro i hi
  change i<3 at hi
  interval_cases i
  · exact ⟨_,sixth31t0⟩
  · exact ⟨_,sixth31t1⟩
  · exact ⟨_,sixth31t2⟩

end Pine71.Spire
end
end UnitSixthTest31

section UnitSixthTest42
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {j₀ z₀ : Slot}


theorem sixth42t0 : Near 6 4 2 0 ⟨2,2,0⟩ [⟨⟨2,0,0⟩,1⟩,⟨⟨0,0,0⟩,9⟩,⟨⟨1,0,0⟩,-4⟩] := by decide +kernel
theorem sixth42t1 : Near 6 4 4 1 ⟨2,2,0⟩ [⟨⟨2,0,0⟩,-5⟩,⟨⟨0,0,0⟩,-35⟩,⟨⟨1,0,0⟩,15⟩,⟨⟨0,0,1⟩,9⟩,⟨⟨0,1,0⟩,-9⟩,⟨⟨3,0,0⟩,1⟩,⟨⟨1,0,1⟩,-2⟩,⟨⟨1,1,0⟩,2⟩] := by decide +kernel
theorem sixth42t2 : Near 6 4 5 2 ⟨2,2,0⟩ [⟨⟨2,0,0⟩,2⟩,⟨⟨0,0,0⟩,-5⟩,⟨⟨0,0,1⟩,4⟩,⟨⟨0,1,0⟩,-4⟩,⟨⟨1,0,1⟩,-1⟩,⟨⟨1,1,0⟩,1⟩,⟨⟨4,0,0⟩,1⟩,⟨⟨3,0,0⟩,-2⟩,⟨⟨0,2,0⟩,-4⟩,⟨⟨0,1,1⟩,4⟩,⟨⟨1,2,0⟩,2⟩] := by decide +kernel
theorem sixth42t3 : Near 6 4 6 3 ⟨2,2,0⟩ [⟨⟨2,0,0⟩,-2⟩,⟨⟨0,0,0⟩,-9⟩,⟨⟨0,0,1⟩,6⟩,⟨⟨0,1,0⟩,-6⟩,⟨⟨1,0,1⟩,-3⟩,⟨⟨1,1,0⟩,3⟩,⟨⟨4,0,0⟩,1⟩,⟨⟨1,2,0⟩,2⟩,⟨⟨2,0,1⟩,1⟩,⟨⟨1,0,0⟩,5⟩,⟨⟨2,1,0⟩,-1⟩,⟨⟨0,2,0⟩,-4⟩,⟨⟨0,1,1⟩,4⟩,⟨⟨5,0,0⟩,-1⟩] := by decide +kernel

theorem sixth42 : Broad ⟨2,2,0⟩ := by
  intro i hi
  change i<4 at hi
  interval_cases i
  · exact ⟨_,sixth42t0⟩
  · exact ⟨_,sixth42t1⟩
  · exact ⟨_,sixth42t2⟩
  · exact ⟨_,sixth42t3⟩

end Pine71.Spire
end
end UnitSixthTest42

section UnitSixthTest43
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {j₀ z₀ : Slot}


theorem sixth43t0 : Near 6 4 2 0 ⟨3,0,1⟩ [⟨⟨0,1,0⟩,1⟩,⟨⟨1,0,0⟩,-1⟩,⟨⟨0,0,0⟩,6⟩] := by decide +kernel
theorem sixth43t1 : Near 6 4 4 1 ⟨3,0,1⟩ [⟨⟨0,0,1⟩,3⟩,⟨⟨0,0,0⟩,-15⟩,⟨⟨2,0,0⟩,-1⟩,⟨⟨0,1,0⟩,-5⟩,⟨⟨1,1,0⟩,1⟩,⟨⟨1,0,0⟩,5⟩,⟨⟨0,2,0⟩,-1⟩] := by decide +kernel
theorem sixth43t2 : Near 6 4 5 2 ⟨3,0,1⟩ [⟨⟨0,0,1⟩,-9⟩,⟨⟨0,0,0⟩,20⟩,⟨⟨2,0,0⟩,4⟩,⟨⟨0,1,0⟩,10⟩,⟨⟨1,1,0⟩,-4⟩,⟨⟨1,0,0⟩,-10⟩,⟨⟨0,2,0⟩,4⟩,⟨⟨3,0,0⟩,-1⟩,⟨⟨1,0,1⟩,3⟩,⟨⟨2,1,0⟩,1⟩,⟨⟨1,2,0⟩,-1⟩,⟨⟨0,1,1⟩,-3⟩] := by decide +kernel
theorem sixth43t3 : Near 6 4 6 3 ⟨3,0,1⟩ [⟨⟨0,0,1⟩,4⟩,⟨⟨1,0,1⟩,-3⟩,⟨⟨0,1,1⟩,2⟩,⟨⟨2,0,1⟩,2⟩,⟨⟨5,0,0⟩,1⟩,⟨⟨0,1,0⟩,-4⟩,⟨⟨0,0,0⟩,-6⟩,⟨⟨1,1,0⟩,3⟩,⟨⟨1,0,0⟩,5⟩,⟨⟨3,0,0⟩,3⟩,⟨⟨0,2,0⟩,-2⟩,⟨⟨1,2,0⟩,1⟩,⟨⟨2,0,0⟩,-4⟩,⟨⟨2,1,0⟩,-2⟩,⟨⟨3,1,0⟩,1⟩,⟨⟨4,0,0⟩,-2⟩] := by decide +kernel

theorem sixth43 : Broad ⟨3,0,1⟩ := by
  intro i hi
  change i<4 at hi
  interval_cases i
  · exact ⟨_,sixth43t0⟩
  · exact ⟨_,sixth43t1⟩
  · exact ⟨_,sixth43t2⟩
  · exact ⟨_,sixth43t3⟩

end Pine71.Spire
end
end UnitSixthTest43

section UnitSixthTest54
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {j₀ z₀ : Slot}


theorem sixth54t0 : Near 6 5 1 0 ⟨4,1,0⟩ [⟨⟨1,0,0⟩,1⟩,⟨⟨0,0,0⟩,-6⟩] := by decide +kernel
theorem sixth54t1 : Near 6 5 3 1 ⟨4,1,0⟩ [⟨⟨0,1,0⟩,5⟩,⟨⟨2,0,0⟩,-1⟩,⟨⟨0,0,0⟩,25⟩,⟨⟨1,0,0⟩,-5⟩,⟨⟨0,0,1⟩,-5⟩,⟨⟨3,0,0⟩,1⟩] := by decide +kernel
theorem sixth54t2 : Near 6 5 4 2 ⟨4,1,0⟩ [⟨⟨0,1,0⟩,14⟩,⟨⟨2,0,0⟩,14⟩,⟨⟨0,0,0⟩,25⟩,⟨⟨1,0,0⟩,-20⟩,⟨⟨0,0,1⟩,-10⟩,⟨⟨3,0,0⟩,-8⟩,⟨⟨0,2,0⟩,4⟩,⟨⟨1,0,1⟩,5⟩,⟨⟨2,1,0⟩,4⟩,⟨⟨4,0,0⟩,3⟩,⟨⟨1,1,0⟩,-9⟩] := by decide +kernel
theorem sixth54t3 : Near 6 5 5 3 ⟨4,1,0⟩ [⟨⟨0,1,0⟩,9⟩,⟨⟨2,0,0⟩,6⟩,⟨⟨0,0,0⟩,15⟩,⟨⟨1,0,0⟩,-10⟩,⟨⟨0,0,1⟩,-9⟩,⟨⟨3,0,0⟩,-3⟩,⟨⟨0,2,0⟩,4⟩,⟨⟨1,0,1⟩,5⟩,⟨⟨2,1,0⟩,2⟩,⟨⟨4,0,0⟩,1⟩,⟨⟨1,1,0⟩,-5⟩,⟨⟨0,1,1⟩,-4⟩,⟨⟨1,2,0⟩,-1⟩,⟨⟨2,0,1⟩,-2⟩] := by decide +kernel
theorem sixth54t4 : Near 6 5 6 4 ⟨4,1,0⟩ [⟨⟨0,1,0⟩,-5⟩,⟨⟨0,0,1⟩,5⟩,⟨⟨0,2,0⟩,-4⟩,⟨⟨1,0,1⟩,-4⟩,⟨⟨2,1,0⟩,-3⟩,⟨⟨1,1,0⟩,4⟩,⟨⟨0,1,1⟩,4⟩,⟨⟨1,2,0⟩,3⟩,⟨⟨2,0,1⟩,3⟩,⟨⟨3,1,0⟩,2⟩,⟨⟨5,0,0⟩,1⟩,⟨⟨0,0,0⟩,-6⟩,⟨⟨1,0,0⟩,5⟩,⟨⟨2,0,0⟩,-4⟩,⟨⟨4,0,0⟩,-2⟩,⟨⟨3,0,0⟩,3⟩] := by decide +kernel

theorem sixth54 : Broad ⟨4,1,0⟩ := by
  intro i hi
  change i<5 at hi
  interval_cases i
  · exact ⟨_,sixth54t0⟩
  · exact ⟨_,sixth54t1⟩
  · exact ⟨_,sixth54t2⟩
  · exact ⟨_,sixth54t3⟩
  · exact ⟨_,sixth54t4⟩

end Pine71.Spire
end
end UnitSixthTest54

section UnitSixthTest66
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {j₀ z₀ : Slot}


theorem sixth66t0 : Near 6 6 1 0 ⟨6,0,0⟩ [⟨⟨0,0,0⟩,1⟩] := by decide +kernel
theorem sixth66t1 : Near 6 6 3 1 ⟨6,0,0⟩ [⟨⟨0,0,0⟩,-5⟩,⟨⟨1,0,0⟩,1⟩,⟨⟨0,0,1⟩,1⟩,⟨⟨0,1,0⟩,-1⟩] := by decide +kernel
theorem sixth66t2 : Near 6 6 4 2 ⟨6,0,0⟩ [⟨⟨0,0,0⟩,-10⟩,⟨⟨1,0,0⟩,8⟩,⟨⟨0,0,1⟩,4⟩,⟨⟨0,1,0⟩,-5⟩,⟨⟨2,0,0⟩,-5⟩,⟨⟨1,1,0⟩,3⟩,⟨⟨1,0,1⟩,-2⟩,⟨⟨3,0,0⟩,2⟩,⟨⟨2,1,0⟩,-1⟩,⟨⟨0,2,0⟩,-1⟩] := by decide +kernel
theorem sixth66t3 : Near 6 6 5 3 ⟨6,0,0⟩ [⟨⟨0,0,0⟩,-5⟩,⟨⟨1,0,0⟩,2⟩,⟨⟨0,0,1⟩,3⟩,⟨⟨0,1,0⟩,-3⟩,⟨⟨1,1,0⟩,1⟩,⟨⟨1,0,1⟩,-1⟩,⟨⟨3,0,0⟩,-1⟩,⟨⟨0,2,0⟩,-2⟩,⟨⟨4,0,0⟩,1⟩,⟨⟨1,2,0⟩,1⟩,⟨⟨0,1,1⟩,2⟩] := by decide +kernel
theorem sixth66t4 : Near 6 6 6 4 ⟨6,0,0⟩ [⟨⟨0,0,0⟩,5⟩,⟨⟨1,0,0⟩,-4⟩,⟨⟨0,0,1⟩,-4⟩,⟨⟨0,1,0⟩,4⟩,⟨⟨1,1,0⟩,-3⟩,⟨⟨1,0,1⟩,3⟩,⟨⟨3,0,0⟩,-2⟩,⟨⟨0,2,0⟩,3⟩,⟨⟨4,0,0⟩,1⟩,⟨⟨0,1,1⟩,-3⟩,⟨⟨2,0,1⟩,-2⟩,⟨⟨2,0,0⟩,3⟩,⟨⟨2,1,0⟩,2⟩,⟨⟨3,1,0⟩,-1⟩,⟨⟨1,2,0⟩,-2⟩] := by decide +kernel
theorem sixth66t5 : Near 6 6 7 5 ⟨6,0,0⟩ [⟨⟨0,0,0⟩,-1⟩,⟨⟨1,0,0⟩,1⟩,⟨⟨0,0,1⟩,1⟩,⟨⟨0,1,0⟩,-1⟩,⟨⟨1,1,0⟩,1⟩,⟨⟨1,0,1⟩,-1⟩,⟨⟨3,0,0⟩,1⟩,⟨⟨0,2,0⟩,-1⟩,⟨⟨4,0,0⟩,-1⟩,⟨⟨0,1,1⟩,1⟩,⟨⟨2,0,1⟩,1⟩,⟨⟨2,0,0⟩,-1⟩,⟨⟨2,1,0⟩,-1⟩,⟨⟨3,1,0⟩,1⟩,⟨⟨1,2,0⟩,1⟩,⟨⟨5,0,0⟩,1⟩] := by decide +kernel

theorem sixth66 : Broad ⟨6,0,0⟩ := by
  intro i hi
  change i<6 at hi
  interval_cases i
  · exact ⟨_,sixth66t0⟩
  · exact ⟨_,sixth66t1⟩
  · exact ⟨_,sixth66t2⟩
  · exact ⟨_,sixth66t3⟩
  · exact ⟨_,sixth66t4⟩
  · exact ⟨_,sixth66t5⟩

end Pine71.Spire
end
end UnitSixthTest66
end PackP16GlenNear

section PackP16SixthCollect
set_option linter.all false
set_option Elab.async false

section UnitSixthCollect
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire.Third
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ} {L : ℕ}

theorem collectPeak [CharP k 2130706433] (hp : Prime H) (hl : 2 ≤ H.totalDegree)
    (hb : H.totalDegree < 2130706433)
    (hi : Function.Injective pin) (hn : Fintype.card ι=262144)
    (ht : ∀ i,lineX (pin i) ^ (μ i) ∣ tube (pin i) (msg i) H)
    (h : Comparison pin msg d) {j₀ : Slot}
    (hu : Raw.index H ≤ j₀.load) (hk : Peak j₀) (hj : pencil H j₀ ≠ 0)
    (hs : middleCase H.totalDegree (Raw.index H) j₀.size → Sparse pin msg d) :
    ∃ s : Split ι,s.Valid H.totalDegree (Raw.index H) j₀.size d (altitude d H) μ := by
  obtain ⟨F₀,hf,hw,he,hm⟩ := Pine71.Spire.source d hu hk hj ht
  obtain ⟨M⟩ := layers_exist hf (by omega)
  refine ⟨_,data hb hp hl hi hn ht h hf hw he (fun i => ?_) (fun i => ?_) hs M⟩
  · have hc := compare hf (pin i) (msg i)
    have hc' := (hm i).2
    exact ⟨(hm i).1,by omega,by omega⟩
  have ht := Half.sandwich hf (pin i) (msg i)
  have := hm i
  unfold Half.adjust
  split <;> omega

end Pine71.Spire.Third
end
end UnitSixthCollect

section UnitGladeOrigin
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Spire
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Contact
open scoped Classical
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {j₀ z₀ : Slot}



theorem enough (s : Slot) (hu : s.load=6 ∨ s.load=7) : Broad s := by
  obtain ⟨a,b,c⟩ := s
  change a+2*b+3*c=6 ∨ a+2*b+3*c=7 at hu
  have hc : c≤2 := by omega
  interval_cases c
  · have hb : b≤3 := by omega
    interval_cases b
    · rcases hu with h|h
      · have : a=6 := by omega
        subst a;exact sixth66
      have : a=7 := by omega
      subst a;exact third77
    · rcases hu with h|h
      · have : a=4 := by omega
        subst a;exact sixth54
      have : a=5 := by omega
      subst a;exact third65
    · rcases hu with h|h
      · have : a=2 := by omega
        subst a;exact sixth42
      have : a=3 := by omega
      subst a;exact third53
    · rcases hu with h|h
      · have : a=0 := by omega
        subst a;exact Peak.broad (Or.inr (Or.inr (Or.inr rfl)))
      have : a=1 := by omega
      subst a;exact third41
  · have hb : b≤2 := by omega
    interval_cases b
    · rcases hu with h|h
      · have : a=3 := by omega
        subst a;exact sixth43
      have : a=4 := by omega
      subst a;exact third54
    · rcases hu with h|h
      · have : a=1 := by omega
        subst a;exact sixth31
      have : a=2 := by omega
      subst a;exact third42
    have : a=0 := by omega
    subst a;exact Peak.broad (Or.inr (Or.inr (Or.inl rfl)))
  have : b=0 := by omega
  subst b
  rcases hu with h|h
  · have : a=0 := by omega
    subst a;exact Peak.broad (Or.inl rfl)
  have : a=1 := by omega
  subst a;exact Peak.broad (Or.inr (Or.inl rfl))

theorem located {s : Slot} (hj : pencil F s ≠ 0) : ∃ x ∈ F.support,triplet x=s := by
  by_contra! h
  apply hj
  exact Finset.sum_eq_zero fun x hx => if_neg (h x hx)

def Station (F : Form k) (v : ℕ) :=
  ∃ s : Slot,s.load=Raw.index F ∧ s.size=v ∧ pencil F s ≠ 0 ∧
    (Peak s ∨ Ceiling F (Raw.index F) v)

theorem origin (hn : F≠0) : ∃ v,Station F v ∧ Ceiling F (Raw.index F) v ∧ v ≤ F.totalDegree := by
  let top := F.support.filter (fun x => ord x=Raw.index F)
  have ht : top.Nonempty := by
    obtain ⟨x,hx,he⟩ := F.support.exists_mem_eq_sup (support_nonempty.mpr hn) ord
    exact ⟨x,mem_filter.mpr ⟨hx,he.symm⟩⟩
  obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image top (fun y => (triplet y).size) ht
  obtain ⟨hx',he⟩ := mem_filter.mp hx
  have hh : Ceiling F (Raw.index F) (triplet x).size := by
    intro s hs hp
    obtain ⟨y,hy,rfl⟩ := located hp
    exact hmin y (mem_filter.mpr ⟨hy,(triplet_load y).symm.trans hs⟩)
  refine ⟨_,⟨triplet x,(triplet_load x).trans he,rfl,pencil_ne hx',.inr hh⟩,hh,?_⟩
  have hm : x.degree ≤ F.totalDegree := Finset.le_sup (f:=fun y => y.degree) hx'
  have := triplet_degree x
  omega

end Pine71.Spire
end
end UnitGladeOrigin
end PackP16SixthCollect

section PackP16SeventhPlane
set_option linter.all false
set_option Elab.async false

section UnitSeventhPlane
set_option autoImplicit false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
noncomputable section
namespace Pine71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}


/-- In a linear equation of index seven, reaching width seven forces
the top coefficient to depend on the second derivative. -/
theorem full_seven [CharP E 2130706433] (hw : Banner.width H=7)
    (htop : Clipped.endWeight H ≤ 1) : pderiv 2 (pderiv 3 H)≠0 := by
  intro hd
  have ht : Banner.width H ≤ 6 := by
    refine Koala73.Loom.cap_equiv.mpr fun x hx => ?_
    have h₁ : Banner.tail x≤7 := (Koala73.Loom.highest Banner.scale H _ hx).trans hw.le
    have h₂ : Finsupp.weight Clipped.tag x≤1 := (Koala73.Loom.highest Clipped.tag H _ hx).trans htop
    rw [Clipped.tag_eq] at h₂
    change Banner.tail x ≤ 6
    rw [Banner.tail_eq] at h₁ ⊢
    by_contra! h
    obtain ⟨y,rfl⟩ := lower_term (show 0<x 3 by omega)
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne
      (show (2:Coord)≠3 by decide)] at h h₁ h₂
    obtain ⟨z,rfl⟩ := lower_term (show 0<y 2 by omega)
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne
      (show (3:Coord)≠2 by decide)] at h h₁ h₂
    have hz : z 2 = 1 := by omega
    have hz' : z 3 = 0 := by omega
    have hh := congrArg (fun f : MvPolynomial Coord E => f.coeff z) hd
    have htwo : (2:E)≠0 := by
      have hh' : (↑(2:ℕ) : E) ≠ 0 := by rw [Ne,CharP.cast_eq_zero_iff E 2130706433];decide
      simpa using hh'
    apply MvPolynomial.mem_support_iff.mp hx
    simpa [coeff_pderiv,Finsupp.single_apply,hz,hz',one_add_one_eq_two,htwo] using hh
  omega

theorem seven_axis (hp : Banner.principal φ H) (htop : Clipped.endWeight H≤1)
    (hn : φ (pderiv 3 H)≠0) : axis φ 3 ∈ roofField φ := by
  have he := (hp H).mpr (dvd_refl _)
  obtain ⟨ha,hb⟩ := split_linear htop
  have h₁ := floor_le (floor_active φ ha)
  have h₂ := floor_le (floor_active φ hb)
  rw [map_sub,map_mul,he,zero_sub] at h₂
  have hm := div_mem (neg_mem h₂) h₁
  rw [neg_neg,mul_div_cancel_left₀ _ hn] at hm
  exact hm

theorem seven_all (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H)≠0) (htop : Clipped.endWeight H≤1) (z : Φ) : z∈roofField φ := by
  have hi (i : Coord) : axis φ i∈roofField φ := by
    by_cases h : i=3
    · subst i
      exact seven_axis hp htop hn
    exact floor_le (floor_axis φ (by omega))
  have hv (P : MvPolynomial Coord E) : φ P∈roofField φ := by
    induction P using MvPolynomial.induction_on with
    | C e => exact floor_le (floor_active φ (kept_iff.mp (WeightCap.const _)))
    | add P Q hP hQ => rw [map_add];exact add_mem hP hQ
    | mul_X P i hP => rw [map_mul];exact mul_mem hP (hi i)
  obtain ⟨P,Q,hq,he⟩ := hφ z
  exact ((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)

theorem seven_multiplicity [CharP E 2130706433] (hp : Banner.principal φ H)
    (hφ : Fractions φ.toRingHom) (hn : φ (pderiv 3 H)≠0) (hd : Follows φ H d₀ δ)
    (hw : Banner.width H=7) (htop : Clipped.endWeight H ≤ 1) :
    Multiplicity φ δ 2 := by
  obtain ⟨D,hD,hf⟩ := has_flow hd hn
  have hx : Transcendental (base φ 2) (axis φ 2) := axis_trans (independent hp hn) 2
  refine double (fun z hz ht h => ?_)
  have hh := polynomial_motion hx ht h (seven_all hp hφ hn htop z) hD.polynomial (hf z hz)
  rw [hD.next 2 (by decide)] at hh
  exact proper_pole hp (full_seven hw htop) hh

end Pine71.Plane
end
end
end UnitSeventhPlane

section UnitBirchSelect
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Timber
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

variable {v₁ : ℕ}

theorem selectBirch (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hx' : b ≤ 20 ∧ 6 ≤ u₁ ∧ u₁ ≤ 7 ∧ 90000000000 ≤ fuel b u₁)
    (htop : Clipped.endWeight H ≤ 1)
    (hm : v₁=5 → pderiv 2 (pderiv 3 H)≠0 ∨ Banner.width H=7)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius v₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel b u₁:ℚ)+4) < shared l k μ τ (timberPrice b u₁ a w)
      (timberPrice b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hx' htop hφ hf
  have hv : Plane.Multiplicity φ δ (radius v₁) := by
    unfold radius
    split
    · rename_i h₅
      rcases hm h₅ with h|h
      · exact Plane.linear_multiplicity hφ hf hsep hd htop h
      · exact Plane.seven_multiplicity hφ hf hsep hd h htop
    · exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [Tile.timberPrice_eq hB,Tile.timberPrice_eq hB] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectBirchF (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hx' : b ≤ 20 ∧ 6 ≤ u₁ ∧ u₁ ≤ 7 ∧ 90000000000 ≤ fuel b u₁)
    (htop : Clipped.endWeight H ≤ 1)
    (hm : v₁=5 → pderiv 2 (pderiv 3 H)≠0 ∨ Banner.width H=7)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius v₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel b u₁:ℚ)+4) < sharpened l k μ τ (timberPrice b u₁ a w)
      (timberPrice b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hx' htop hφ hf
  have hv : Plane.Multiplicity φ δ (radius v₁) := by
    unfold radius
    split
    · rename_i h₅
      rcases hm h₅ with h|h
      · exact Plane.linear_multiplicity hφ hf hsep hd htop h
      · exact Plane.seven_multiplicity hφ hf hsep hd h htop
    · exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [Tile.timberPrice_eq hB,Tile.timberPrice_eq hB] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectBirch (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hx' : b ≤ 20 ∧ 6 ≤ u₁ ∧ u₁ ≤ 7 ∧ 90000000000 ≤ fuel b u₁)
    (htop : Clipped.endWeight H ≤ 1)
    (hm : v₁=5 → pderiv 2 (pderiv 3 H)≠0 ∨ Banner.width H=7)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : Quote v₁ b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1069) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47234*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  obtain ⟨k,y,hu,hy,ho|ho⟩ := hs
  · obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectBirch hh g hn page.floor hp hr hx' htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectBirchF hh g hn page.floor hp hr hx' htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Pine71.Swell.Timber
end
end
end UnitBirchSelect

section UnitBirchTrace
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Spire.Third.Cliff

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}




variable {T : Pay}
local notation "alt" => altitude (131071+D.natDegree) H
local notation "sz" => H.totalDegree
local notation "wt" => Raw.index H
local notation "bw" => Banner.width (toE H)
local notation "tp" => Bevel.topPair H

theorem row_loose (h : a+w≤s) :
    SlopeTrim.row ⟨a,w,z₀,p,s⟩ Banner.scale q t = DoubleCut.rowC a w z₀ p 3 q t := by
  ext x
  simp only [SlopeTrim.row,SlopeTrim.FrameBounds.cells,mem_filter,Bevel.tile,DoubleCut.rowC,Hinge.inside]
  have hr : DoubleCut.rate 3=Banner.scale := by funext i;simp [DoubleCut.rate]
  rw [DoubleCut.mark,hr,ord_eq]
  omega

theorem birch_wide :
    SlopeTrim.roof φ l ⟨a,w,z₀,p,s⟩ Banner.scale t ≤ Banner.roof φ l a w t := by
  refine palette_mono le_rfl (Submodule.map_mono ?_)
  intro F hF
  refine Banner.tail_mem.mpr fun x hx => ?_
  obtain ⟨ha,hw,_,_,_,ht⟩ := SlopeTrim.mem_strip.mp (SlopeTrim.mem_box.mp hF x hx)
  exact Banner.strip_mem.mpr ⟨ha,hw,ht⟩

theorem Trace.birch (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hw : endWeight H=1)
    (hx : sz ≤ 20 ∧ 6 ≤ wt ∧ wt ≤ 7 ∧ 90000000000 ≤ Timber.fuel sz wt)
    (hm : v=5 → pderiv 2 (pderiv 3 (toE H))≠0 ∨ bw=7)
    (payment : award T sz alt (131071+D.natDegree) μ)
    (page : Timber.Settle v sz wt 1 tp bw a w z₀ p l d c)
    (walk : Grove T sz wt a w z₀ p 1 tp l d c i j) (hi : i≤alt) (hj : alt<j) :
    False := by
  obtain ⟨hs,ht⟩ := slope_range H
  obtain ⟨t,⟨x,σ⟩,hlo,hhi,he,hwin⟩ := walk (topSlope H-sz) (by omega) _ hi hj
  simp only [Slip.test,if_true] at hwin
  dsimp only at hlo hhi he
  have hd := altitude_degree (131071+D.natDegree) hh.prime.ne_zero
  obtain ⟨hguard,hstep,hallow,plan⟩ := Bevel.Window.wing_sound hwin τ.short hlo hhi hd
  have hpay := Bevel.Window.grantedStream hguard hhi τ.short hd payment
  obtain ⟨L,hL,hAL,φ,hφ,hf⟩ := field hh.full.prime
  obtain ⟨table⟩ := g.table
  obtain ⟨r,hc,hval⟩ := page.supply
  let A : SlopeTrim.FrameBounds := ⟨a,w,z₀,p,a+w+topSlope H⟩
  have charge : ∑ t ∈ range (w+1),SlopeTrim.increment A (A.residual (toE H)) Banner.scale
      (Banner.width (toE H)) t*r t ≤ c := by
    have h₀ : a+w≤a+w+topSlope H := by omega
    have h₁ : a-sz+(w-wt)≤a+w+topSlope H-topSlope H := by omega
    simp only [SlopeTrim.increment,SlopeTrim.FrameBounds.residual,A,base_degree,base_index,
      Clipped.base_top,SlopeTrim.base_pair,SlopeTrim.base_slope,hw,row_loose h₀,row_loose h₁]
    exact hc
  have hs' : topSlope H≤sz+t := by omega
  have hs₁ : topSlope H = sz+t ∨ a-sz+(w-wt)≤a+w-x.trim-(sz+t) := by
    rcases he with he|⟨he,hz'⟩
    · exact .inl (by omega)
    have := plan.meter.size
    have := plan.meter.width
    exact .inr (by omega)
  have hω : ∀ x : Shape,Finsupp.weight Banner.scale x≤ord x := by
    intro x
    change Banner.tail x≤ord x
    rw [Banner.tail_eq,ord_eq]
    omega
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := SlopeTrim.weighted_wind hh.toAtom τ.positive
    hw.le (Or.inl hw) le_rfl (Or.inl rfl) hs' hs₁
    (by omega : a+w-x.trim≤a+w+topSlope H) hω (bdr:=r) (π:=S.swap l)
    (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
  have hoff : (fun i => payAt x.level x.stride 0 (μ i)) = fun i => x.level-x.stride*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  have htop : endWeight (toE H) ≤ 1 := (DoubleCut.base_top H).le.trans hw.le
  exact Timber.rejectBirch hh.full table hh.large hh.band (hh.toAtom.short g.seed) hx htop hm hφ hf
    ρ h₀ (birch_wide hroof) page.toBasics (hval n hn) τ.short hstep
    (fun z hz i j h₁ h₂ => τ.further hh (by omega) hμ hφ hallow hy hz h₁ h₂)
end Pine71.Swell
end
end
end UnitBirchTrace
end PackP16SeventhPlane

section PackP16GapRoll
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace Pine71.Swell.Affine
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z χ : ℕ} {xs : List Node}

def lane (χ : ℕ) : Scheme := ((if χ%2=1 then 31 else 30,0,false),false)
theorem laneStride (χ : ℕ) : stride (lane χ)=1 := by
  unfold stride lane
  split_ifs <;> simp_all

def lineChain (χ b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*radius u)≤ i) &&
      (nodeTest (lane χ) b u a 0 l e i x || nodeTestF (lane χ) b u a 0 l e i x)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && pairTest (lane χ) b u a 0 l e i x j y &&
      lineChain χ b u a w l e j y xs

theorem line_march (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : lineChain χ b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (Offer (lane χ) b u a 0 l e s z ∨ OfferF (lane χ) b u a 0 l e s z) := by
  induction xs generalizing i x with
  | nil =>
    rw [lineChain,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    refine ⟨i,x,hk.trans h.1,by rw [march];linarith,?_⟩
    exact h.2.imp (node_sound he) (node_soundF he)
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [lineChain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    next hkj =>
      rw [pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
      rcases hj with h₀|h₁
      · obtain ⟨s,z,hk,hz,ho⟩ := Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
        exact ⟨s,z,hk,hz,Or.inl ho⟩
      obtain ⟨s,z,hk,hz,ho⟩ := OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
      exact ⟨s,z,hk,hz,Or.inr ho⟩
    exact ih hh

def MixedLin (χ b u a w l e t r : ℕ) :=
  ∃ (k:ℕ) (y:ℚ), 3*t<4*(k+1) ∧ y<r+1 ∧ (Offer (lane χ) b u a w l e k y ∨ OfferF (lane χ) b u a w l e k y)

def linearPage (χ b u a w l e z i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤fuel (lane χ) b u ∧ b*a<2130706433 ∧ a≤l ∧ l<18000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b ∧ LinearPermit b u a w z) && lineChain χ b u z w l e i x xs

theorem linearPage_basic (h : linearPage χ b u a w l e z i x xs=true) :
    Basics (lane χ) b u a w l e ∧ LinearPermit b u a w z ∧ lineChain χ b u z w l e i x xs=true := by
  rw [linearPage,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht,hp⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hp,hn⟩

structure LineCardM (χ b u a w l e c : ℕ) : Prop extends Basics (lane χ) b u a w l e where
  supply : ∃ z : ℕ, LinearPermit b u a w z ∧ ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementLin a w b u 3 t*r t)≤c ∧
      ∀ t≤w,MixedLin χ b u z 0 l e t (r t)

theorem lineCardM (h : linearPage χ b 6 a w l e z i x xs=true)
    (hs : rowSeries (LinearRows.simple a w b 6 3) (2*w/3) 5 9 0 i x xs≤c) :
    LineCardM χ b 6 a w l e c := by
  obtain ⟨ha,hp,hc⟩ := linearPage_basic h
  refine ⟨ha,z,hp,bdr 5 9 i x xs,?_,?_⟩
  · rw [←cropRow,LinearRows.simple_eq ha.large ha.residual,
      rowSeries_eq _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hs
    simp_rw [LinearRows.count_eq ha.large ha.residual]
    exact hs
  intro t ht
  have hk : 3*t/4≤6*w/(6*radius 6) := by rw [show 6*radius 6=6 by decide];omega
  obtain ⟨s,y,hs,hy,hO⟩ := line_march ha.positive hk hc
  rw [bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by omega]
  exact ⟨s,y,by omega,hy,hO⟩

end Pine71.Swell.Affine
end

namespace Pine71.Bevel
open Swell

def GapM (b u χ : ℕ) := ∃ a w l d c, Affine.LineCardM χ b u a w l d c ∧
  Tilt.MapReady b u a w w w u u l d c χ

end Pine71.Bevel

noncomputable section
namespace Pine71.Bevel
variable {ξ χ : ℕ}
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {bdr : ℕ → ℕ}


variable [Fintype ι] [CharP k 2130706433]
theorem extraLin (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H ≤ t₀) (hz₀ : w-Raw.index H≤z-t₀) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
    (hφ : principal φ (toE H))
    (hM : Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      incrementLin a w H.totalDegree (Raw.index H) (widthLin (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roofLin φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
  have h₁ := archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hr (t : ℕ) := roof_incrementLin hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width) l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inr hz₀) (Or.inr hp₀) hs store_le
    (roof_startLin φ l a w) (roof_monoLin φ l a w)
    (fun _ => roof_finiteLin) (fun t _ => hr t)
    (fun P hP => project_capLin φ (shelf_full (palette_mono le_rfl stock_le (store_le hP)))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩



end Pine71.Bevel
end

noncomputable section
namespace Pine71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

variable {χ : ℕ}

theorem selectMExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hx : floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    {z₀ : ℕ} (permit : LinearPermit b u₁ a w z₀)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roofLin φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.widthLin H*n<2*2*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18) < shared l k μ τ (price b u₁ z₀ 0)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := linearRegular hh g hn hgate hp hr permit.1 htop hφ hf
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hm
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guardLin hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ (Plane.bend_full hroof) (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  have hA := linearPrice hp hB permit.2.1
  have hC := linearPrice hp hB permit.2.2
  refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
  have hτ₀ := lt_of_le_of_lt (Nat.cast_nonneg k) hk
  have hτ₁ := sub_pos.mpr hk
  unfold shared
  gcongr


theorem selectMFExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hx : floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    {z₀ : ℕ} (permit : LinearPermit b u₁ a w z₀)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roofLin φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.widthLin H*n<2*2*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ z₀ 0)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := linearRegular hh g hn hgate hp hr permit.1 htop hφ hf
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hm
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guardLin hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ (Plane.bend_full hroof) (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  have hA := linearPrice hp hB permit.2.1
  have hC := linearPrice hp hB permit.2.2
  refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
  have hτ₀ := lt_of_le_of_lt (Nat.cast_nonneg k) hk
  have hτ₁ := sub_pos.mpr hk
  unfold sharpened
  gcongr


theorem rejectMExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    {z₀ : ℕ} (permit : LinearPermit b u₁ a w z₀)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0) (hW : Banner.widthLin H=3)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roofLin φ l a w (n+1))
    (page : Affine.Basics (Affine.lane χ) b u₁ a w l e)
    (hs : Affine.MixedLin χ b u₁ z₀ 0 l e n r)
    (hd : d≤1069) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47234*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  obtain ⟨k,y,hu,hy,ho|ho⟩ := hs
  · rw [←hW] at hu
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectMExtra hh g hn hgate hinc page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · rw [←hW] at hu
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectMFExtra hh g hn hgate hinc page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Pine71.Swell
end

noncomputable section
namespace Pine71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

open Pine71.Contact.Triple
section
variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ} [Fintype ι]
theorem spill_crest (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=b) (hu : Raw.index H=u) (hs : b+j ≤ topSlope H)
    (hl : 1≤b) (hm : b < m+j) (d : ℕ) :
    262144 + (b+j-u)*d ≤ (∑ i,(m-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  have ha : x.degree ≤ b := (le_totalDegree hx).trans hb.le
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := ht
  rw [slope_eq,deg_eq] at hz
  have he' := deg_eq x
  rw [ord_eq] at hw
  rw [Nat.mul_comm]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left d (by omega : b+j-u≤x.degree)) _).trans
    (crest_bound hi hc hp hx ht (by omega : x 0 < m) _)

end

theorem Trace.split_labels (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hi : Raw.index H=6 ∨ Raw.index H=7) :
    ∃ χ : ℕ, (χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6)) ∧
      Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card ∧
      (χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0) := by
  by_cases hg : ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0
  · refine ⟨31+2*(Raw.index H-6),Or.inr rfl,?_,fun _ => hg⟩
    have he : (31+2*(Raw.index H-6))%2=1 := by omega
    simpa only [Affine.budget,Affine.lane,he,if_true,show 30≤31 by decide] using hh.large
  refine ⟨30+2*(Raw.index H-6),Or.inl rfl,?_,by omega⟩
  have he : (30+2*(Raw.index H-6))%2≠1 := by omega
  have hv : 264930000000000000 < (hits fam jets H).card := by
    push Not at hg
    refine lt_of_lt_of_le (show 264930000000000000 < fam.labels.card by
      rw [←g.seed.count];decide) (Finset.card_le_card ?_)
    intro z hz
    exact mem_filter.mpr ⟨hz,hg z hz⟩
  simpa only [Affine.budget,Affine.lane,if_neg he,show 30≤30 by decide,if_true,if_neg (show (30:ℕ)≠31 by decide)] using hv

theorem Trace.spill_reserve {χ L₀ L₁ y : ℕ} (τ : Trace ρ fam D S)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 8≤H.totalDegree)
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hs : topSlope H=L₁ ∨ y≤L₀-L₁)
    (wide : Raw.index H=6 → 12≤H.totalDegree := by omega) :
    Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree L₁ (L₀-L₁) y μ := by
  refine ⟨?_,by omega⟩
  intro M
  have hu : (if χ≤31 then 6 else 7)=Raw.index H := by split <;> omega
  rw [Bevel.credit,if_pos (by omega : χ<100),Bevel.baseCredit,if_neg (show ¬χ<10 by omega),if_pos (show 30≤χ by omega),spill]
  try dsimp only
  rw [hu,if_neg (by omega : ¬(Raw.index H=6 ∧ H.totalDegree≤11)),Nat.zero_max,max_le_iff,max_le_iff]
  have hv : ∀ n : ℕ, 1≤n → n≤(if L₀-L₁<y then L₁-H.totalDegree else 0) →
      H.totalDegree+n≤topSlope H := by
    intro n hn hn'
    split at hn' <;> omega
  generalize (if L₀-L₁<y then L₁-H.totalDegree else 0)=G at hv ⊢
  refine ⟨?_,?_,?_⟩
  · split
    next ht =>
      obtain ⟨z,hz,hz'⟩ := hg ht
      obtain ⟨J,hc,hs'⟩ := chosen ρ fam hz
      exact Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
        hs' hc hp (fun he => hz' (read_zero.mpr he)) M
    exact Nat.zero_le _
  · split
    next h =>
      have hin := spill_crest (m:=M) (j:=G) (grid_inj ρ) IRSProfile.card_index hp rfl rfl
        (hv G (by omega) le_rfl) (by omega) h.2 (131071+D.natDegree)
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) _) hin
    exact Nat.zero_le _
  · split
    next h =>
      have hin := slope_four (m:=M) (grid_inj ρ) IRSProfile.card_index hp rfl h.1
        (hv 4 (by decide) h.2.1) hb h.2.2.1 h.2.2.2 (131071+D.natDegree) (by have := τ.short;omega)
      rw [Nat.mul_comm (H.totalDegree-1)]
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _) hin
    exact Nat.zero_le _

theorem Trace.gapLine {χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hu₆ : Raw.index H = 6) (htop : Clipped.endWeight (toE H) ≤ 1)
    (hmix : pderiv 2 (pderiv 3 (toE H))≠0)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 8≤H.totalDegree)
    (hgate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hinc : Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (hp : Bevel.GapM H.totalDegree (Raw.index H) χ) (wide : 12≤H.totalDegree := by omega) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132140 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178305 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ := Bevel.Tilt.choose_funds hfund
    τ.short (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
  have hξ : ξ=0 := by omega
  subst ξ
  simp only [Nat.mul_zero,Nat.add_zero] at he
  have hq : Banner.widthLin (toE H) ≤ 3 := by
    refine Koala73.Loom.cap_equiv.mpr fun x hx => ?_
    have h₁ : Contact.ord x≤6 := (Koala73.Loom.highest Fin.val (toE H) _ hx).trans
      (hh.full.index.le.trans hu₆.le)
    have h₂ : Finsupp.weight Clipped.tag x≤1 := (Koala73.Loom.highest Clipped.tag (toE H) _ hx).trans htop
    rw [Clipped.tag_eq] at h₂
    rw [Contact.ord_eq] at h₁
    change Banner.tailLin x ≤ 3
    rw [Banner.tail_eqLin]
    omega
  have hw := le_antisymm hq (Plane.mixed_widthLin hmix)
  obtain ⟨z₀,pay,r,hr,hs⟩ := p.supply
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.extraLin hh.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
      (τ.spill_reserve hi hb hm hg hμ hS') hφ hF (by rw [hw];exact hr)
  have hoff : (fun i => payAt m e 0 (μ i)) = fun i => m-e*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  obtain ⟨table⟩ := g.table
  exact rejectMExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) pay htop hmix hw hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further hh (by omega) hμ hφ hallow hy hz h₁ h₂)



end Pine71.Swell
end
end PackP16GapRoll

section PackP16LinearMotion107
set_option linter.all false
set_option Elab.async false

section UnitLinearMotion107
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.SlopeTrim
open Contact Bevel Banner MvPolynomial Finset Module Swell
open Layers Raw Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a b w z p q r i j t l y g s L₀ : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  {φ : MvPolynomial (Fin 4) E →ₐ[E] L} {H : MvPolynomial (Fin 4) E}

theorem widen_tag :
    roof φ l ⟨a,w,w,w,L₀⟩ DoubleCut.tag (t+1) ≤ DoubleCut.roofC φ l a w w w 2 (2*t+1) := by
  refine palette_mono le_rfl (Submodule.map_mono ?_)
  intro F hF
  refine DoubleCut.tail_memC.mpr fun x hx => ?_
  obtain ⟨ha,hw,hz,hp,_,ht⟩ := mem_strip.mp (mem_box.mp hF x hx)
  apply DoubleCut.strip_memC.mpr
  refine ⟨ha,hw,(Clipped.tag_eq x).symm.le.trans hz,(DoubleCut.tag_eq x).symm.le.trans hp,?_⟩
  rw [DoubleCut.tag_eq] at ht
  rw [DoubleCut.mark_eq,if_pos rfl]
  omega

theorem tag_ord (x : Shape) : Finsupp.weight DoubleCut.tag x≤ord x := by
  rw [DoubleCut.tag_eq,ord_eq]
  omega

namespace Bare
open Swell.PairCalc
def zone (a w z p : ℕ) := w≤a ∧ w≤2*min p (w/2)+min z (w/3)
instance : Decidable (zone a w z p) := by unfold zone;infer_instance

theorem raw (ha : w≤a) (hL : a+w≤L₀) (z p q t : ℕ) :
    whole a w (min z (w/3)) (min p (w/2)) q t =
      12*((row ⟨a,w,z,p,L₀⟩ Banner.scaleLin q t).card:ℤ) := by
  have he : row ⟨a,w,z,p,L₀⟩ Banner.scaleLin q t =
      bareRow a w (min z (w/3)) (min p (w/2)) Banner.scaleLin q t := by
    ext x
    simp only [row,FrameBounds.cells,Bevel.tiles,bareRow,mem_filter,Hinge.inside,Bevel.slope_eq,ord_eq]
    constructor
    · rintro ⟨⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩,h₆⟩
      exact ⟨⟨h₁,h₂,by omega,by omega⟩,h₆⟩
    · rintro ⟨⟨h₁,h₂,h₃,h₄⟩,h₆⟩
      exact ⟨⟨⟨h₁,h₂,by omega,by omega⟩,by omega⟩,h₆⟩
  rw [he,paired_bare ha]
  rfl

def plan (a w z p b r : ℕ) : RowPlan :=
  let Z₁ := min z (w/3)
  let P₁ := min p (w/2)
  let Z₂ := min (z-1) ((w-6)/3)
  let P₂ := min (p-r) ((w-6)/2)
  { eval := fun t => whole a w Z₁ P₁ 0 t - whole (a-b) (w-6) Z₂ P₂ 3 t
    stride := 2
    valid := fun i j => gate w Z₁ P₁ 0 i j && gate (w-6) Z₂ P₂ 3 i j
    breaks := sorted (edges w Z₁ P₁ 0 ++ edges (w-6) Z₂ P₂ 3) }

theorem sound (ha : zone a w z p) (hb : zone (a-b) (w-6) (z-1) (p-r))
    (hs : a-b+(w-6)≤L₀)
    (h : ∀ t,(row ⟨a-b,w-6,z-1,p-r,L₀⟩ Banner.scaleLin 3 t).card ≤
      (row ⟨a,w,z,p,a+w⟩ Banner.scaleLin 0 t).card) :
    (plan a w z p b r).Sound
      (fun t => 2*increment ⟨a,w,z,p,a+w⟩ ⟨a-b,w-6,z-1,p-r,L₀⟩ Banner.scaleLin 3 t) := by
  refine ⟨by change 0<2;decide,?_,?_⟩
  · intro t
    dsimp only [plan]
    rw [raw ha.1 le_rfl,raw hb.1 hs,increment,Nat.cast_mul,Nat.cast_sub (h t)]
    norm_num
    ring
  intro i j hj
  dsimp only [plan] at hj
  rw [Bool.and_eq_true] at hj
  exact (phase ha.1 (by omega) (by omega) ha.2 hj.1).sub (phase hb.1 (by omega) (by omega) hb.2 hj.2)

theorem direct (ha : zone a w z p) (hb : zone (a-b) (w-6) (z-1) (p-r))
    (hw : 6≤w) (hd : b≤a) (hg : g≤6) (hp : principal φ H) (hh : H≠0)
    (hf : FrameBounds.allows ⟨a,w,z,p,a+w⟩ H)
    (hdg : H.totalDegree=b) (hind : idx H=6) (hZ : Clipped.endWeight H=1)
    (hP : Bevel.topPair H=r) (hS : Bevel.topSlope H=b+g) (hT : Banner.widthLin H=3) :
    (plan a w z p b r).Sound (fun t => 2*increment ⟨a,w,z,p,a+w⟩
      (FrameBounds.residual ⟨a,w,z,p,a+w⟩ H) Banner.scaleLin (Banner.widthLin H) t) := by
  have hm := row_order (ω:=Banner.scaleLin) hp hh hf
  change ∀ t,(row _ _ (Banner.widthLin H) t).card ≤ _ at hm
  simp only [FrameBounds.residual,hdg,hind,hZ,hP,hS,hT] at hm ⊢
  exact sound ha hb (by omega) hm

end Bare

namespace PairOrder
theorem direct (ha : w≤a) (hy : y≤a-w) (hY : 2*y≤w)
    (ha' : w-6≤a-b) (hy' : y+g-6≤a-b-(w-6)) (hY' : 2*(y+g-6)≤w-6)
    (hw : 6≤w) (hd : b≤a) (hg : 6≤y+g) (hp : principal φ H) (hh : H≠0)
    (hf : FrameBounds.allows ⟨a,w,w,w,a+w-y⟩ H)
    (hdg : H.totalDegree=b) (hind : idx H=6) (hZ : Clipped.endWeight H=1)
    (hP : Bevel.topPair H=2) (hS : Bevel.topSlope H=b+g) :
    (plan a w b y g).Sound (increment ⟨a,w,w,w,a+w-y⟩
      (FrameBounds.residual ⟨a,w,w,w,a+w-y⟩ H) DoubleCut.tag (Bevel.topPair H)) := by
  have hm := row_order (ω:=DoubleCut.tag) hp hh hf
  change ∀ t,(row _ _ (Bevel.topPair H) t).card ≤ _ at hm
  have hs : a+w-y-(b+g)=a-b+(w-6)-(y+g-6) := by omega
  simp only [FrameBounds.residual,hdg,hind,hZ,hP,hS,hs] at hm ⊢
  exact sound ha hy hY le_rfl le_rfl ha' hy' hY' (by omega) (by omega) hm

end PairOrder
end Pine71.SlopeTrim
end
end UnitLinearMotion107

section UnitGuard107
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

variable {χ : ℕ}


def Affine.MixedPair (χ b u a w l e t r : ℕ) :=
  ∃ (k:ℕ) (y:ℚ), t<k+1 ∧ y<r+1 ∧
    (Affine.Offer (Affine.lane χ) b u a w l e k y ∨ Affine.OfferF (Affine.lane χ) b u a w l e k y)

theorem selectPairExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hx : floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    {z₀ : ℕ} (permit : LinearPermit b u₁ a w z₀)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w w w 2 (2*n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hW : DoubleCut.spanIndex 2 H=4) (hu : n<k+1)
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18) < shared l k μ τ (price b u₁ z₀ 0)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := linearRegular hh g hn hgate hp hr permit.1 htop hφ hf
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hm
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hu' : 6*(2*n)<6*2*(k+1) := by omega
  have hguard := Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof (Or.inl rfl) hW
  have hfull : h∈Banner.roof φ l a w (w+1) := by
    refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
    intro F hF
    refine Banner.tail_mem.mpr fun x hx => ?_
    obtain ⟨h1,h2,_,_,_⟩ := DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
    refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
    rw [Banner.tail_eq]
    rw [Contact.ord_eq] at h2
    omega
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  have hA := linearPrice hp hB permit.2.1
  have hC := linearPrice hp hB permit.2.2
  refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
  have hτ₀ := lt_of_le_of_lt (Nat.cast_nonneg k) hk
  have hτ₁ := sub_pos.mpr hk
  unfold shared
  gcongr


theorem selectPairFExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hx : floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    {z₀ : ℕ} (permit : LinearPermit b u₁ a w z₀)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w w w 2 (2*n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hW : DoubleCut.spanIndex 2 H=4) (hu : n<k+1)
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ z₀ 0)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := linearRegular hh g hn hgate hp hr permit.1 htop hφ hf
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hm
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hu' : 6*(2*n)<6*2*(k+1) := by omega
  have hguard := Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof (Or.inl rfl) hW
  have hfull : h∈Banner.roof φ l a w (w+1) := by
    refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
    intro F hF
    refine Banner.tail_mem.mpr fun x hx => ?_
    obtain ⟨h1,h2,_,_,_⟩ := DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
    refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
    rw [Banner.tail_eq]
    rw [Contact.ord_eq] at h2
    omega
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  have hA := linearPrice hp hB permit.2.1
  have hC := linearPrice hp hB permit.2.2
  refine lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 (hsum.trans ?_)
  have hτ₀ := lt_of_le_of_lt (Nat.cast_nonneg k) hk
  have hτ₁ := sub_pos.mpr hk
  have hW : (0:ℚ)<2*k := by positivity
  unfold sharpened
  gcongr


theorem rejectPairExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    {z₀ : ℕ} (permit : LinearPermit b u₁ a w z₀)
    (htop : Clipped.endWeight H ≤ 1) (hm : pderiv 2 (pderiv 3 H)≠0) (hW : DoubleCut.spanIndex 2 H=4)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w w w 2 (2*n+1))
    (page : Affine.Basics (Affine.lane χ) b u₁ a w l e)
    (hs : Affine.MixedPair χ b u₁ z₀ 0 l e n r)
    (hd : d≤1069) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47234*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  obtain ⟨k,y,hu,hy,ho|ho⟩ := hs
  · obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectPairExtra hh g hn hgate hinc page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hW hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectPairFExtra hh g hn hgate hinc page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hW hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Pine71.Swell
end
noncomputable section
namespace Pine71.Swell.Affine
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)


variable {σ : Scheme}
open Plane
theorem rejectWide {z₀ p₀ r₂ : ℕ} (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget σ b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hpath : Path σ φ δ g.d H b)
    (he₂ : ∀ z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hW : DoubleCut.spanIndex r₂ H = 2*r₂) (h₆ : u₁=6)
    (page : Basics σ b u₁ a w l e) (hRule : r₂=2 ∨ r₂=3)
    (hs : Mixed σ b u₁ a w l e u₁ n r)
    (hd : d≤1069) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47234*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectD hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hRule hW h₆ page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectDF hh g hn page.floor hp hr hpath he₂ hφ hf ρ h₀ hroof hRule hW h₆ page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Pine71.Swell.Affine
end
end UnitGuard107

section UnitPrice107
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Pine71.Step14
open Swell Finset Bevel
open scoped Classical
variable {a b w z p r u i j t l y g d c q v χ : ℕ}

structure Nodes where
  origin : ℕ
  rest : List Node

def Nodes.cost (n : Nodes) (v q t : ℕ) := bdr v q 0 n.origin n.rest t

def Nodes.test (n : Nodes) (P : RowPlan) (w v q c : ℕ) :=
  match P.scaled w v q 0 0 n.origin n.rest with
  | some x => decide (x ≤ c)
  | none => false

theorem Nodes.bound {n : Nodes} {P : RowPlan} {f : ℕ → ℕ}
    (h : P.Sound f) (hq : 0<q) (hc : n.test P w v q c=true) :
    ∑ t ∈ range (w+1),f t*n.cost v q t ≤ c := by
  unfold test at hc
  split at hc
  · rename_i x hx
    rw [decide_eq_true_eq] at hc
    rw [range_eq_Ico]
    exact (RowPlan.scaled_sound h (Nat.zero_le _) hq hx).trans hc
  contradiction

theorem Nodes.double_bound {n : Nodes} {P : RowPlan} {f : ℕ → ℕ}
    (h : P.Sound (fun t => 2*f t)) (hq : 0<q) (hc : n.test P w v q (2*c)=true) :
    ∑ t ∈ range (w+1),f t*n.cost v q t ≤ c := by
  have hh := bound h hq hc
  simp_rw [mul_assoc,←mul_sum] at hh
  omega

structure Info where
  b : ℕ
  u : ℕ
  r : ℕ
  family : ℕ
  gap : ℕ
  parity : ℕ

def Info.lane (k : Info) := if k.gap=2 then 30 else 31
def Info.quick (k : Info) := decide (k.u=6 ∧ 8≤k.b ∧ k.b≤16)
def Info.prefix (k : Info) (rapid m : Bool) : Affine.Scheme :=
  ((10,k.r,if rapid=true ∧ k.r=2 then m else false),rapid)

structure Sheet where
  a : ℕ
  w : ℕ
  z : ℕ
  p : ℕ
  R : ℕ
  l : ℕ
  d : ℕ
  c : ℕ
  alt : ℕ
  cut : ℕ
  fast : Nodes
  slow : Nodes

variable {k : Info} {s : Sheet} {n : Nodes} {σ : Affine.Scheme}

def Sheet.quadPage (s : Sheet) (k : Info) (σ : Affine.Scheme) (n : Nodes) :=
  Affine.pageMix σ k.b k.u s.a s.w s.l s.d 0 n.origin n.rest

def Sheet.quadPrice (s : Sheet) (k : Info) (n : Nodes) (v q : ℕ) :=
  n.test (FourthMotion.plan s.a s.w s.z s.p s.R k.b k.u k.r q) s.w v q s.c

instance {a w z p R : ℕ} : Decidable (FourthMotion.zone a w z p R) := by unfold FourthMotion.zone;infer_instance

def Sheet.quad (s : Sheet) (k : Info) :=
  let a := s.a
  let w := s.w
  let z := s.z
  let p := s.p
  let R := s.R
  decide (FourthMotion.zone a w z p R ∧ FourthMotion.zone (a-k.b) (w-k.u) (z-2) (p-k.r) (R-4)) &&
  s.quadPrice k s.fast 6 6 &&
  (if k.u=7 ∧ k.r=3 then s.quadPrice k s.fast 6 7 else true) &&
  (if k.quick then
    s.quadPage k (k.prefix true false) s.fast && s.quadPage k (k.prefix true true) s.fast &&
    s.quadPage k (k.prefix false false) s.slow && s.quadPrice k s.slow 5 6
   else s.quadPage k (Affine.lane k.lane) s.fast)

def Sheet.linearPage (s : Sheet) (k : Info) :=
  Affine.linearPage k.lane k.b 6 s.a s.w s.l s.d s.alt 0 s.fast.origin s.fast.rest

def Sheet.paired (s : Sheet) (k : Info) (g : ℕ) :=
  let a := s.a
  let w := s.w
  let b := k.b
  let y := s.cut
  decide (k.r=2 ∧ s.z=w ∧ s.p=w ∧ y≤a-w ∧ 2*y≤w ∧
    y+g-6≤a-b-(w-6) ∧ 2*(y+g-6)≤w-6 ∧ 6≤y+g) &&
  s.fast.test (SlopeTrim.PairOrder.plan a w b y g) w 6 6 s.c

def Sheet.bare (s : Sheet) (k : Info) :=
  decide (SlopeTrim.Bare.zone s.a s.w s.z s.p ∧
    SlopeTrim.Bare.zone (s.a-k.b) (s.w-6) (s.z-1) (s.p-k.r)) &&
  s.fast.test (SlopeTrim.Bare.plan s.a s.w s.z s.p k.b k.r) s.w 5 9 (2*s.c)

def Sheet.line (s : Sheet) (k : Info) (g : ℕ) :=
  decide (k.u=6 ∧ k.b≤s.a ∧ 6≤s.w ∧ g≤6) && s.linearPage k &&
    if s.cut=0 then s.bare k else s.paired k g

def simpleGross (b u a w : ℕ) :=
  let v := u-2
  let h := if u=5 then 88520 else rate b u
  h^2*v*((6*u*a+6*w*b)*v+12*u*w*(b-1)-11*u*w*v)

def simplePermit (b u a w z : ℕ) :=
  simpleGross b u a w ≤ gross b u z 0 ∧ simpleGross b u (b-1) (u-2) ≤ gross b u (b-1) (u-2)
instance : Decidable (simplePermit b u a w z) := by unfold simplePermit;infer_instance

def Sheet.simple (s : Sheet) (k : Info) :=
  decide (floorCash k.u≤Affine.fuel (Affine.lane k.lane) k.b k.u ∧
    k.b*s.a<2130706433 ∧ s.a≤s.l ∧ s.l<18000000 ∧ 0<s.d ∧ s.w≤s.a ∧
    s.w-k.u≤s.a-k.b ∧ k.b≤s.a ∧ k.u≤s.w ∧ s.z=s.w ∧ s.p=s.w ∧
    simplePermit k.b k.u s.a s.w s.alt) &&
  Affine.lineChain k.lane k.b k.u s.alt s.w s.l s.d 0 s.fast.origin s.fast.rest &&
  (if k.u=5 ∨ k.b≤14 then s.fast.test (ordinaryPlan s.a s.w k.b k.u 5) s.w k.u 5 s.c else true) &&
  (if k.u=7 then s.fast.test (ordinaryPlan s.a s.w k.b k.u 6) s.w k.u 6 s.c else true)

def Sheet.test (s : Sheet) (k : Info) (g : ℕ) :=
  if k.family=2 then s.quad k else if k.family=1 then s.line k g else s.simple k

end Pine71.Step14
end
end UnitPrice107

section UnitBand107
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Pine71.Step14
open Bevel Swell
variable {a b w z p r u i j t l y g d c q v χ L h M : ℕ}
variable {k : Info} {s : Sheet} {x : Window}

def Info.common (k : Info) (M : ℕ) :=
  if k.gap=1 then M*178305 else 0
def Info.double (k : Info) (M : ℕ) :=
  if k.u=6 ∧ k.b≤9 ∧ M=7 then 1284933 else
  if k.u=6 ∧ k.b≤10 ∧ M=8 then 1441783 else 0
def Info.linear (k : Info) (M : ℕ) :=
  if k.b≤10 then (if M=7 then 1310710 else if M=8 then 1441781 else if M=9 then 1572852 else 0) else 0
def Info.summit (k : Info) (M : ℕ) :=
  if k.parity=1 then (if M=8 then 1572852 else if M=10 then 1834996 else 0) else
  if k.parity=2 then (if M=9 then 1703923 else if M=10 then 1757234 else 0) else 0
def Info.slope (k : Info) (g M : ℕ) :=
  if 7≤k.b ∧ k.b≤13 ∧ 4≤g ∧ k.b-3=M then 262144+(k.b-1)*131071 else 0
def Info.depth (k : Info) (M : ℕ) :=
  if k.family=1 ∧ k.parity=2 ∧ M=10 then 6 else 0
def Info.fund (k : Info) (g : ℕ) : Stipend :=
  ⟨fun M => max (k.common M) (if k.family=2 then k.double M else if k.family=1 then
      max (k.linear M) (max (k.summit M) (k.slope g M)) else 0), k.depth⟩

def Sheet.tip (s : Sheet) (k : Info) := if s.z=s.w then k.u else 1
def Sheet.edge (s : Sheet) (k : Info) := if s.z=s.w then k.u else k.r
def Sheet.check (s : Sheet) (k : Info) (g : ℕ) (x : Window) :=
  s.test k g && decide (s.cut≤x.trim ∧ (s.z=s.w → s.p=s.w)) &&
    (if k.family=2 then x.quad (k.fund g) k.b k.u g s.a s.w s.z s.p s.R k.r s.l s.d s.c
     else x.basic (k.fund g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)

def Covered (k : Info) (g i j : ℕ) : Prop :=
  ∀ L, i≤L → L<j → ∃ s : Sheet,∃ x : Window, x.lower≤L ∧ L≤x.upper ∧ s.check k g x=true

def scan (k : Info) (g i j : ℕ) : List (Sheet × Window) → Bool
  | [] => decide (j≤ i)
  | (s,x)::rest =>
    decide (x.lower≤ i) && s.check k g x && scan k g (x.upper+1) j rest

theorem scanned {xs : List (Sheet × Window)} (hx : scan k g i j xs=true) :
    Covered k g i j := by
  intro L hl hr
  induction xs generalizing i with
  | nil =>
    simp only [scan,decide_eq_true_eq] at hx
    omega
  | cons x xs ih =>
    obtain ⟨s,x⟩ := x
    rw [scan,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hx
    by_cases hu : L≤x.upper
    · exact ⟨s,x,hx.1.1.trans hl,hu,hx.1.2⟩
    exact ih hx.2 (by omega)

theorem Covered.join (ha : Covered k g i j) (hb : Covered k g j l) : Covered k g i l := by
  intro L hl hr
  by_cases hx : L<j
  · exact ha L hl hx
  exact hb L (by omega) hr

theorem Sheet.terms (hc : s.check k g x=true) :
    s.test k g=true ∧ s.cut≤x.trim ∧ (s.z=s.w → s.p=s.w) ∧
    (if k.family=2 then x.quad (k.fund g) k.b k.u g s.a s.w s.z s.p s.R k.r s.l s.d s.c
      else x.basic (k.fund g) k.b k.u g s.a s.w s.z s.p (s.tip k) (s.edge k) s.l s.d s.c)=true := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact ⟨hc.1.1,hc.1.2.1,hc.1.2.2,hc.2⟩
end Pine71.Step14
end UnitBand107

section UnitHemlockPage
section Hemlock
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}


namespace Hemlock

variable {g y₀ : ℕ} {x : Bevel.Window}
def empty : Stipend := ⟨fun _ => 0, fun _ => 0⟩
def test (a w z p b u f q i x c : ℕ) (xs : List Node) :=
  match (FourthMotion.plan a w z p (2*z) b u f q).scaled w u q 0 i x xs with
  | none => false
  | some v => decide (v ≤ c)

def clearAt (a w z p b u f q : ℕ) :=
  ∀ t,(FourthMotion.row ⟨a-b,w-u,z-2,p-f,2*z-4⟩ Banner.scale q t).card ≤
    (FourthMotion.row ⟨a,w,z,p,2*z⟩ Banner.scale 0 t).card
structure Page (b u f v a w z p l d c : ℕ) : Prop extends Basics b u a w l d where
  supply : ∀ q, 6≤q → q≤v → clearAt a w z p b u f q →
    ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),FourthMotion.increment ⟨a,w,z,p,2*z⟩ ⟨a-b,w-u,z-2,p-f,2*z-4⟩ Banner.scale q t*r t)≤c ∧
      ∀ t≤w,Mixed b u a w l d q t (r t)

theorem page {xs : List Node} (h : pageMix b u a w l d i j xs=true)
    (ok : FourthMotion.zone a w z₀ p (2*z₀) ∧ FourthMotion.zone (a-b) (w-u) (z₀-2) (p-f) (2*z₀-4) ∧
      v≤u ∧ v≤7)
    (hc : test a w z₀ p b u f 6 i j c xs && (if v=7 then test a w z₀ p b u f 7 i j c xs else true) = true) :
    Page b u f v a w z₀ p l d c := by
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',?_⟩
  intro q hq hv hn
  refine ⟨bdr u q i j xs,?_,fun t ht => bdr_mix ha'.positive (hv.trans ok.2.2.1) ht hc'⟩
  have he : test a w z₀ p b u f q i j c xs = true := by
    rw [Bool.and_eq_true] at hc
    rcases (show q=6 ∨ q=7 ∧ v=7 by have := ok.2.2.2;omega) with rfl|⟨rfl,rfl⟩
    · exact hc.1
    simpa using hc.2
  unfold test at he
  split at he
  · contradiction
  rename_i a ha
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound (FourthMotion.sound ok.1 ok.2.1 hn) (Nat.zero_le _) (by omega) ha).trans
    (of_decide_eq_true he)

def steps (mask : Bool) (b u a w z p f l d c g i j : ℕ) : List Bevel.Window → Bool
  | [] => decide (j≤ i)
  | y :: ys => decide (y.lower≤ i ∧ i≤y.upper ∧ (mask=true → y.trim=0)) && y.quad empty b u g a w z p (2*z) f l d c &&
    steps mask b u a w z p f l d c g (y.upper+1) j ys
def Reach (mask : Bool) (b u a w z p f l d c g i j : ℕ) :=
  ∀ L, i≤L → L<j → ∃ x : Bevel.Window, x.quad empty b u g a w z p (2*z) f l d c=true ∧ x.lower≤L ∧ L≤x.upper ∧ (mask=true → x.trim=0)
theorem reach {mask : Bool} {xs : List Bevel.Window} (h : steps mask b u a w z₀ p f l d c g i j xs=true) :
    Reach mask b u a w z₀ p f l d c g i j := by
  intro L hl hr
  induction xs generalizing i with
  | nil => simp only [steps,decide_eq_true_eq] at h;omega
  | cons y ys ih =>
    simp only [steps,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hm : L≤y.upper
    · exact ⟨y,h.1.2,h.1.1.1.trans hl,hm,h.1.1.2.2⟩
    exact ih h.2 (by omega)

def Block (b u a w z p f l d c i j : ℕ) :=
  ∀ L g, i≤L → L<j → g≤u → ∃ (t : ℕ) (x : Bevel.Window), x.quad empty b u t a w z p (2*z) f l d c=true ∧
    x.lower≤L ∧ L≤x.upper ∧ g≤t ∧ (t=g ∨ t=u ∧ x.trim=0)

theorem wide (h : Reach true b u a w z₀ p f l d c u i j) :
    Block b u a w z₀ p f l d c i j := by
  intro L g hl hr hg
  obtain ⟨x,hx,h₁,h₂,h₃⟩ := h L hl hr
  exact ⟨u,x,hx,h₁,h₂,hg,.inr ⟨rfl,h₃ rfl⟩⟩
theorem narrow (h : ∀ g≤u,Reach false b u a w z₀ p f l d c g i j) :
    Block b u a w z₀ p f l d c i j := by
  intro L g hl hr hg
  obtain ⟨x,hx,h₁,h₂,_⟩ := h g hg L hl hr
  exact ⟨g,x,hx,h₁,h₂,le_rfl,.inl rfl⟩
theorem glue (ha : Block b u a w z₀ p f l d c i j) (hb : Block b u a w z₀ p f l d c j i') :
    Block b u a w z₀ p f l d c i i' := by
  intro L g hl hr hg
  rcases lt_or_ge L j with he|he
  · exact ha L g hl he hg
  exact hb L g he hr hg
end Hemlock
end Pine71.Swell
end
end Hemlock
end UnitHemlockPage

section PackP16GladeYield
set_option linter.all false
set_option Elab.async false

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Spire.Third.Cliff

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}




variable {T : Pay}
local notation "alt" => altitude (131071+D.natDegree) H
local notation "sz" => H.totalDegree
local notation "wt" => Raw.index H
local notation "bw" => Banner.width (toE H)
local notation "tp" => Bevel.topPair H

open Spire Spire.Third

theorem Trace.comparison (τ : Trace ρ fam D S) :
    Comparison (grid ρ) (word ρ fam) (131071+D.natDegree) := by
  intro A B hB
  have pick : ∃ z∈fam.labels,(fam.g z).map ρ*B≠A := by
    by_contra! h
    obtain ⟨x,hx,y,hy,he⟩ := Finset.one_lt_card.mp fam.many
    have hm := mul_right_cancel₀ hB ((h x hx).trans (h y hy).symm)
    exact fam.distinct hx hy he (Polynomial.map_injective ρ ρ.injective hm)
  obtain ⟨z,hz,he⟩ := pick
  obtain ⟨J,hJ,hv⟩ := Contact.chosen ρ fam hz
  exact ⟨_,(Polynomial.natDegree_map_le ..).trans (τ.fits z hz),he,J,hJ.ge,hv⟩

theorem Trace.receive (τ : Trace ρ fam D S) (hh : PrimeCase fam jets R H)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hl : 2≤sz) (hr : sz≤17) (hu : 6≤wt ∧ wt≤7)
    (hs : Station H v) (hv : l≤v ∧ v≤h) (pay : Credit T sz wt (endWeight H) tp l h)
    (hrare : Spire.Third.middleCase sz wt v → Spire.Sparse (grid ρ) (word ρ fam) (131071+D.natDegree)) :
    award T sz alt (131071+D.natDegree) μ := by
  obtain ⟨s,hs,rfl,hj,hc⟩ := hs
  have ht := fun i => (hμ i).divides
  have hb : sz < 2130706433 := by omega
  have hd : 131071+D.natDegree ≤ 132140 := by have := τ.short;omega
  have bs : Broad s := enough s (by omega)
  specialize pay _ hv.1 hv.2
  split at pay
  next rule =>
    have h₀ : s=⟨7,0,0⟩ := by
      obtain ⟨a,b,c⟩ := s
      simp only [Slot.mk.injEq]
      simp only [Slot.load] at hs
      simp only [Slot.size] at rule
      omega
    subst s
    have hh₀ : Ceiling H 7 7 := by
      rcases hc with hy|hy
      · simp [Spire.Peak] at hy
      rw [rule.1] at hy
      exact hy
    have hout : pencil H ⟨0,3,0⟩ = 0 := by
      by_contra hn
      obtain ⟨x,hx,he⟩ := located hn
      have hh₁ : Finsupp.weight DoubleCut.tag x ≤ tp := Finset.le_sup hx
      rw [DoubleCut.tag_eq] at hh₁
      simp only [triplet,Slot.mk.injEq] at he
      omega
    obtain ⟨U,hU,hg⟩ := collectGlen hh.prime hl hb (grid_inj ρ) IRSProfile.card_index ht τ.comparison
      hs.ge hh₀ hout bs glow77 hj (by decide)
    exact pay hU hg IRSProfile.card_index hd
  next rule =>
    have hall : ∃ U : Spire.Third.Split I, U.Valid sz wt s.size (131071+D.natDegree) alt μ := by
      rcases hc with hk|hc
      · exact collectPeak hh.prime hl hb (grid_inj ρ) IRSProfile.card_index ht τ.comparison hs.ge hk hj hrare
      rw [←hs] at hc
      exact Spire.Third.collect hh.prime hl hb (grid_inj ρ) IRSProfile.card_index ht τ.comparison hs.ge hc bs hj (by omega) hrare
    obtain ⟨U,hU⟩ := hall
    exact pay hU IRSProfile.card_index hd

end Pine71.Swell
end
end
end PackP16GladeYield


section UnitHemlockLane
section Hemlock
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}



open Bevel.Tilt Bevel.Tilt.Four
theorem hemlockTag (he : Clipped.endWeight H=2) (hi : Raw.index H≤7) : topTag H=4 := by
  have hu : topTag H ≤ 4 := by
    refine Finset.sup_le fun x hx => ?_
    have ht : Contact.ord x ≤ Raw.index H := le_sup (f:=Finsupp.weight Fin.val) hx
    rw [tag4_eq]
    rw [Contact.ord_eq] at ht
    omega
  have hl : Clipped.endWeight H ≤ topTag H / 2 := by
    refine Finset.sup_le fun x hx => ?_
    have ht : Finsupp.weight tag4 x ≤ topTag H := le_sup (f:=Finsupp.weight tag4) hx
    rw [Clipped.tag_eq]
    rw [tag4_eq] at ht
    omega
  omega


theorem widthSix (P : MvPolynomial Coord E) (hh : P≠0) :
    3*Clipped.endWeight P≤Banner.width P := by
  obtain ⟨x,hx,he⟩ := P.support.exists_mem_eq_sup (support_nonempty.mpr hh)
    (fun x => Finsupp.weight Clipped.tag x)
  have he' : endWeight P = Finsupp.weight Clipped.tag x := he
  have hw : Finsupp.weight Banner.scale x ≤ Banner.width P := Finset.le_sup hx
  rw [he',Clipped.tag_eq]
  change Banner.tail x ≤ Banner.width P at hw
  rw [Banner.tail_eq] at hw
  omega

open Spire Spire.Third Spire.Third.Cliff
def HemlockLane (b u r f q i j : ℕ) :=
  ∀ h L g, h≤1069 → (131071+h)*b≤L → i≤L → L<j → g≤u →
  (∃ a w z₀ p l d c v i₀ j₀, ∃ P : Pay,
    r=2 ∧ u=7 ∧ 2≤b ∧ b≤17 ∧ 6≤q ∧ q≤v ∧ Hemlock.Page b u f v a w z₀ p l d c ∧
    Credit P b u r f 3 7 ∧ Grove P b u a w z₀ p 2 f l d c i₀ j₀ ∧ i₀≤L ∧ L<j₀) ∨
  (∃ a w z₀ p l d c v t, ∃ x : Bevel.Window,
    r=2 ∧ u≤7 ∧ 6≤q ∧ q≤v ∧ Hemlock.Page b u f v a w z₀ p l d c ∧
    x.quad Hemlock.empty b u t a w z₀ p (2*z₀) f l d c=true ∧
    x.lower≤L ∧ L≤x.upper ∧ g≤t ∧ (t=g ∨ t=u ∧ x.trim=0)) ∨
  (∃ a w z₀ p l d c, (b≤20 ∧ 6≤u ∧ u≤7 ∧ 90000000000≤Timber.fuel b u) ∧ r≤1 ∧
    Timber.Brook b u r f q a w z₀ p l d c ∧
    FundsBF b u a w z₀ p r f l d c g L h) ∨
  (  (∃ a w z₀ l d c, (StreamCard b u r q a w z₀ l d c ∨
     (b≤20 ∧ 6≤u ∧ u≤7 ∧ 90000000000≤Timber.fuel b u) ∧ r≤1 ∧ Timber.StreamCard b u r q a w z₀ l d c) ∧
     FundsBF b u a w z₀ w r u l d c g L h) ∨
  ∃ a w z₀ p t s l d c,
    (((z₀=w ∧ p=w ∧ t=u ∧ s=u ∧ Card b u a w l d c) ∨
     (p=w ∧ t=r ∧ s=u ∧ StreamCard b u r q a w z₀ l d c)) ∧ FundsB b u a w z₀ p t s l d c g L h) ∨
     (t=r ∧ s=f ∧ Brook b u r f q a w z₀ p l d c) ∧
    FundsBF b u a w z₀ p t s l d c g L h)

def HemlockPlan (b u : ℕ) :=
  ∀ r f q,1≤r → 3*r≤u → 3≤q → q≤u → 2*f≤q → q≤2*f+r → q≤3*f → 3*r≤q →
    HemlockLane b u r f q (131071*b) ((b+u)*178324+1)

theorem HemlockLane.lift (t : ShoreLane b u r f q i j) : HemlockLane b u r f q i j :=
  fun h L g hh hd hl hr hg => .inr (.inr (.inr (t h L g hh hd hl hr hg)))

theorem HemlockLane.card (hc : Hemlock.Page b u f v a w z₀ p l d c)
    (hx : Hemlock.Block b u a w z₀ p f l d c i j) (h : r=2 ∧ u≤7 ∧ 6≤q ∧ q≤v) :
    HemlockLane b u r f q i j := by
  intro h₀ L g hh hd hl hr hg
  obtain ⟨t,x,hm⟩ := hx L g hl hr hg
  exact .inr (.inl ⟨a,w,z₀,p,l,d,c,v,t,x,h.1,h.2.1,h.2.2.1,h.2.2.2,hc,hm⟩)
theorem HemlockLane.joint (hc : Timber.Brook b u r f q a w z₀ p l d c)
    (hx : Bevel.CoverF b u a w z₀ p r f l d c i j 0 u)
    (ht : (b≤20 ∧ 6≤u ∧ u≤7 ∧ 90000000000≤Timber.fuel b u)) (hr' : r≤1) :
    HemlockLane b u r f q i j := by
  intro h L g hh hd hl hr hg
  exact .inr (.inr (.inl ⟨a,w,z₀,p,l,d,c,ht,hr',hc,hx h L g hh hd hl hr (Nat.zero_le _) hg⟩))

theorem HemlockLane.branch {P : Pay} (money : Credit P b u 2 f 3 7)
    (hc : Hemlock.Page b u f v a w z₀ p l d c)
    (hx : Grove P b u a w z₀ p 2 f l d c i j) (h : r=2 ∧ u=7 ∧ 2≤b ∧ b≤17 ∧ 6≤q ∧ q≤v) :
    HemlockLane b u r f q i j := by
  intro h₀ L g hh hd hl hr hg
  obtain ⟨rfl,rfl,hb,ht,h₆,hv⟩ := h
  exact .inl ⟨a,w,z₀,p,l,d,c,v,i,j,P,rfl,rfl,hb,ht,h₆,hv,hc,money,hx,hl,hr⟩

theorem HemlockLane.join (p : HemlockLane b u r f q i j) (h : HemlockLane b u r f q j i') :
    HemlockLane b u r f q i i' := by
  intro h' L g hh hd hl hr hg
  rcases lt_or_ge L j with he|he
  · exact p h' L g hh hd hl he hg
  exact h h' L g hh hd he hr hg

theorem Trace.haltHemlock (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : HemlockPlan H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132140 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178305 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨hl,hr⟩ := ends hh
  have hw := (Banner.width_bound (toE H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hspan := brook_span (toE H) hh.full.prime.ne_zero
  rw [DoubleCut.base_pair,DoubleCut.base_top] at hspan
  have hd' := altitude_degree d hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  have hsix := widthSix _ hh.full.prime.ne_zero
  rw [base_top] at hsix
  have hchoose := hp _ _ _ hl hr hm hw hspan.1 hspan.2.1 hspan.2.2 hsix D.natDegree (altitude d H)
    (topSlope H-H.totalDegree) τ.short hd'
    ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd') (Nat.lt_succ_of_le (hL.trans (Nat.mul_le_mul_left _ (by decide : 178305 ≤ 178324)))) (by omega)
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  rcases hchoose with ⟨a,w,z₀,p,l,d₀,c,v,i₀,j₀,P,hz,hu₇,hb,hb',h₆,hv,page,funds,walk,hi,hj⟩|hchoose
  · have hpair : Bevel.topPair H = DoubleCut.topPair H := rfl
    have ht₄ := hemlockTag hz hu₇.le
    obtain ⟨v₀,hpeak,_,_⟩ := origin hh.prime.ne_zero
    have hsize : 3≤v₀ ∧ v₀≤7 := by
      obtain ⟨s,hs',hs'',_⟩ := hpeak
      unfold Slot.load at hs'
      unfold Slot.size at hs''
      omega
    have payment := τ.receive hh hμ hb hb' ⟨by omega,hu₇.le⟩ hpeak hsize funds (fun h => by unfold Spire.Third.middleCase at h;omega)
    obtain ⟨t,⟨x,α⟩,hlo,hhi,he,hwin⟩ := walk (topSlope H-H.totalDegree) (by omega) _ hi hj
    simp only [Slip.test,if_neg (by decide : ¬(2:ℕ)=1)] at hwin
    dsimp only at hlo hhi he
    obtain ⟨hguard,hstep,hallow,plan⟩ := Bevel.Window.swing_sound hwin τ.short hlo hhi hd'
    have hpay := Bevel.Window.grantedStream hguard hhi τ.short hd' payment
    let A : FourthMotion.FrameBounds := ⟨a,w,z₀,p,2*z₀⟩
    have hA : A.allows (toE H) := by
      unfold FourthMotion.FrameBounds.allows
      dsimp only [A]
      rw [base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,hz,hpair,ht₄]
      exact ⟨plan.meter.size,plan.meter.width,plan.meter.cap,plan.meter.joint,plan.meter.fourth⟩
    have ho := FourthMotion.row_order (ω:=Banner.scale) hφ (base_ne hh.prime.ne_zero) hA
    change ∀ t,(FourthMotion.row _ _ (Banner.width (toE H)) t).card ≤ _ at ho
    simp only [FourthMotion.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
      SlopeTrim.base_pair,FourthMotion.base_tag,hz,hpair,ht₄] at ho
    obtain ⟨r,hc,hval⟩ := page.supply _ h₆ hv ho
    have charge : ∑ t ∈ range (w+1),FourthMotion.increment A (A.residual (toE H)) Banner.scale
        (Banner.width (toE H)) t*r t ≤ c := by
      simp only [FourthMotion.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
        SlopeTrim.base_pair,FourthMotion.base_tag,hz,hpair,ht₄]
      exact hc
    have hs' : topSlope H≤H.totalDegree+t := by omega
    have hs₁ : topSlope H = H.totalDegree+t ∨
        a-H.totalDegree+(w-Raw.index H)≤a+w-x.trim-(H.totalDegree+t) := by
      rcases he with he|⟨he,hz'⟩
      · exact .inl (by omega)
      have := plan.meter.size
      have := plan.meter.width
      exact .inr (by omega)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.Tilt.Four.interpolateFlight hh.toAtom τ.positive
      hz hpair ht₄ hs' hs₁ (bdr:=r) (π:=S.swap l)
      (fun P hv => Bevel.Tilt.Four.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan (fun _ hP => FourthMotion.into_roof φ hP) charge
    have hoff : (fun i => payAt x.level x.stride 0 (μ i)) = fun i => x.level-x.stride*μ i := by
      funext i
      simp [payAt,Sprig.supplement]
    rw [hoff] at hy
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ (FourthMotion.ordinary hroof) page.toBasics (hval n hn) τ.short hstep
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  rcases hchoose with ⟨a,w,z₀,p,l,d₀,c,v,t,x,hz,hu₇,h₆,hv,page,hwin,hlo,hhi,hg,he⟩|hchoose
  · have hpair : Bevel.topPair H = DoubleCut.topPair H := rfl
    have ht₄ := hemlockTag hz hu₇
    obtain ⟨hguard,hstep,hallow,plan⟩ := Bevel.Window.quad_sound hwin τ.short hlo hhi hd'
    have hpay := Bevel.Window.licensed hguard hhi (h:=D.natDegree) (μ:=μ) (fun _ => Nat.zero_le _)
    let A : FourthMotion.FrameBounds := ⟨a,w,z₀,p,2*z₀⟩
    have hA : A.allows (toE H) := by
      unfold FourthMotion.FrameBounds.allows
      dsimp only [A]
      rw [base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,hz,hpair,ht₄]
      exact ⟨plan.meter.size,plan.meter.width,plan.meter.cap,plan.meter.joint,plan.meter.fourth⟩
    have ho := FourthMotion.row_order (ω:=Banner.scale) hφ (base_ne hh.prime.ne_zero) hA
    change ∀ t,(FourthMotion.row _ _ (Banner.width (toE H)) t).card ≤ _ at ho
    simp only [FourthMotion.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
      SlopeTrim.base_pair,FourthMotion.base_tag,hz,hpair,ht₄] at ho
    obtain ⟨r,hc,hval⟩ := page.supply _ h₆ hv ho
    have charge : ∑ t ∈ range (w+1),FourthMotion.increment A (A.residual (toE H)) Banner.scale
        (Banner.width (toE H)) t*r t ≤ c := by
      simp only [FourthMotion.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
        SlopeTrim.base_pair,FourthMotion.base_tag,hz,hpair,ht₄]
      exact hc
    have hs' : topSlope H≤H.totalDegree+t := by omega
    have hs₁ : topSlope H = H.totalDegree+t ∨
        a-H.totalDegree+(w-Raw.index H)≤a+w-x.trim-(H.totalDegree+t) := by
      rcases he with he|⟨he,hz'⟩
      · exact .inl (by omega)
      have := plan.meter.size
      have := plan.meter.width
      exact .inr (by omega)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.Tilt.Four.interpolateSliding hh.toAtom τ.positive
      hz hpair ht₄ hs' hs₁ (bdr:=r) (π:=S.swap l)
      (fun P hv => Bevel.Tilt.Four.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
    have hoff : (fun i => payAt x.level x.stride 0 (μ i)) = fun i => x.level-x.stride*μ i := by
      funext i
      simp [payAt,Sprig.supplement]
    rw [hoff] at hy
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ (FourthMotion.ordinary hroof) page.toBasics (hval n hn) τ.short hstep
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  rcases hchoose with ⟨a,w,z₀,x,l,d₀,c,hx',htop,p,hfund⟩|hchoose
  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFlex hh.toAtom τ.positive
      rfl rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF (by erw [DoubleCut.span_brook p.main]; exact hr)
    have htop' : endWeight (toE H) ≤ 1 := (DoubleCut.base_top H).le.trans htop
    exact Timber.rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hx' htop' hh.mixed hφ hf
      ρ h₀ (DoubleCut.roof_brook φ p.main hroof) p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  rcases hchoose with ⟨a,w,z₀,l,d₀,c,p|⟨hx',htop,p⟩,hfund⟩|⟨a,w,z₀,x,t,s,l,d₀,c,hchoice⟩
  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateShore hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateShore hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    have htop' : endWeight (toE H) ≤ 1 := (DoubleCut.base_top H).le.trans htop
    exact Timber.rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hx' htop' hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  rcases hchoice with ⟨⟨rfl,rfl,rfl,rfl,p⟩|⟨rfl,rfl,rfl,p⟩,hfund⟩|⟨⟨rfl,rfl,p⟩,hfund⟩
  · rw [Bevel.FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh (hu.trans (by decide))) hq
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
      (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)
  · rw [Bevel.FundsB,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
    obtain ⟨r,hr,hs⟩ := p.supply _ hm (le_min hq le_rfl)
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateR hh.toAtom τ.positive
      rfl (Bevel.index_caps H).2 le_rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ hroof p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

  · rw [FundsBF,Nat.add_sub_of_le hs] at hfund
    obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := hfund
    obtain ⟨r,hr,hs⟩ := p.supply
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFlex hh.toAtom τ.positive
      rfl rfl hS hS'
      (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF (by erw [DoubleCut.span_brook p.main]; exact hr)
    exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
      ρ h₀ (DoubleCut.roof_brook φ p.main hroof) p.toBasics (hs n hn) τ.short he
      (fun z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow hy hz h₁ h₂)

end Pine71.Swell
end
end Hemlock
end UnitHemlockLane

section UnitDuoTrace
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Spire.Third.Cliff

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}




variable {T : Pay}
local notation "alt" => altitude (131071+D.natDegree) H
local notation "sz" => H.totalDegree
local notation "wt" => Raw.index H
local notation "bw" => Banner.width (toE H)
local notation "tp" => Bevel.topPair H

open Bevel.Tilt Bevel.Tilt.Four
open FourthMotion in
theorem into_duo {R₀ L₀ : ℕ} {P : Labels k} (φ : MvPolynomial Coord E →ₐ[E] Φ)
    (hP : P ∈ Four.shelf k l a w z₀ p R₀ L₀) :
    Banner.project k φ P∈FourthMotion.roof φ l ⟨a,w,z₀,p,R₀⟩ (DoubleCut.rate 2) (w+1) := by
  obtain ⟨hd,hf⟩ := Four.in_shelf.mp hP
  refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i => ?_⟩
  rw [project_coeff]
  refine ⟨toE (P.coeff i),?_,rfl⟩
  apply FourthMotion.mem_box.mpr
  intro x hx
  rw [Raw.base_support] at hx
  obtain ⟨hv,hR,_⟩ := mem_filter.mp (Four.member.mp (hf i) _ hx)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hv,hR⟩,?_⟩
  have hw := (Hinge.inside.mp hv).2.1
  change DoubleCut.mark 2 x<w+1
  rw [DoubleCut.mark_eq,if_pos rfl]
  rw [ord_eq] at hw
  omega


theorem Trace.aspen (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hw : endWeight H=2)
    (hu : 6≤wt ∧ wt≤7) (hb : sz≤17)
    (hplus : Affine.extraIncome sz wt < (hits fam jets H).card)
    (hfast : m≠0 → 8≤sz ∧ (wt=7 → bw=7 ∨ tp=3 ∧ Plane.Lone (toE H) ∧ 7≤(toE H).degreeOf 1))
    (hwt : tp=2 → bw=6)
    (payment : award T sz alt (131071+D.natDegree) μ)
    (firm : Affine.Firm m sz wt tp bw a w z₀ p l d c)
    (walk : Grove T sz wt a w z₀ p 2 tp l d c i j) (hi : i≤alt) (hj : alt<j) :
    False := by
  obtain ⟨hs,ht⟩ := slope_range H
  obtain ⟨t,⟨x,α⟩,hlo,hhi,he,hwin⟩ := walk (topSlope H-sz) (by omega) _ hi hj
  simp only [Slip.test,if_neg (by decide : ¬(2:ℕ)=1)] at hwin
  dsimp only at hlo hhi he
  have hd := altitude_degree (131071+D.natDegree) hh.prime.ne_zero
  obtain ⟨hguard,hstep,hallow,plan⟩ := Bevel.Window.swing_sound hwin τ.short hlo hhi hd
  have hpay := Bevel.Window.grantedStream hguard hhi τ.short hd payment
  obtain ⟨L,hL,hAL,φ,hφ,hf⟩ := field hh.full.prime
  obtain ⟨table⟩ := g.table
  obtain ⟨σ,B,δ',hmode,hB,hcard,hpath⟩ := Affine.onStage g hh table hw hu hb hplus hfast hφ hf
  have page := firm σ hmode
  have ht₄ := hemlockTag hw hu.2
  let A : FourthMotion.FrameBounds := ⟨a,w,z₀,p,2*z₀⟩
  have hA : A.allows (toE H) := by
    unfold FourthMotion.FrameBounds.allows
    dsimp only [A]
    rw [base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,FourthMotion.base_tag,hw,ht₄]
    exact ⟨plan.meter.size,plan.meter.width,plan.meter.cap,plan.meter.joint,plan.meter.fourth⟩
  have hdeg : weightedTotalDegree (Affine.scaleV tp) (toE H)=Affine.shiftV tp bw := by
    unfold Affine.scaleV Affine.shiftV
    by_cases h : tp=2
    · rw [if_pos h,if_pos h,SlopeTrim.span_two,SlopeTrim.base_pair,h]
    rw [if_neg h,if_neg h]
    rfl
  have ho : Affine.orderV sz wt tp bw a w z₀ p := by
    have hr := FourthMotion.row_order (ω:=Affine.scaleV tp) hφ (base_ne hh.prime.ne_zero) hA
    simp only [FourthMotion.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
      SlopeTrim.base_pair,FourthMotion.base_tag,hw,ht₄,hdeg] at hr
    exact hr
  obtain ⟨r,hc,hval⟩ := page.supply ho
  have charge : ∑ t ∈ range (w+1),FourthMotion.increment A (A.residual (toE H)) (Affine.scaleV tp)
      (weightedTotalDegree (Affine.scaleV tp) (toE H)) t*r t ≤ c := by
    simp only [FourthMotion.FrameBounds.residual,A,base_degree,base_index,Clipped.base_top,
      SlopeTrim.base_pair,FourthMotion.base_tag,hw,ht₄,hdeg]
    exact hc
  have hs' : topSlope H≤sz+t := by omega
  have hs₁ : topSlope H = sz+t ∨ a-sz+(w-wt)≤a+w-x.trim-(sz+t) := by
    rcases he with he|⟨he,hz'⟩
    · exact .inl (by omega)
    have := plan.meter.size
    have := plan.meter.width
    exact .inr (by omega)
  have home : ∀ P∈Four.shelf k l a w z₀ p (2*z₀) (a+w-x.trim),
      Banner.project k φ P∈FourthMotion.roof φ l A (Affine.scaleV tp) (w+1) := by
    intro P hP
    unfold Affine.scaleV
    split
    · exact into_duo φ hP
    exact FourthMotion.into_roof φ hP
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.Tilt.Four.interpolateFlight hh.toAtom τ.positive
    hw rfl ht₄ hs' hs₁ (bdr:=r) (π:=S.swap l)
    (fun P hv => Bevel.Tilt.Four.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan home charge
  have hoff : (fun i => payAt x.level x.stride 0 (μ i)) = fun i => x.level-x.stride*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  have hW : tp=2 → DoubleCut.spanIndex 2 (toE H)=4 ∧ bw=6 := by
    intro h
    refine ⟨?_,hwt h⟩
    rw [DoubleCut.spanIndex,SlopeTrim.span_two,SlopeTrim.base_pair,h]
  have sub := hh.full.restrict hB (card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard))
  apply Affine.rejectDuo sub table hcard hh.band (hh.toAtom.short g.seed) hpath hφ hf
    ρ h₀ hroof hW page.toBasics (hval n hn) τ.short hstep
  intro z hz i j h₁ h₂
  obtain ⟨hz',hr⟩ := mem_filter.mp hz
  exact τ.further hh (by omega) hμ hφ hallow hy (mem_filter.mpr ⟨hB hz',hr⟩) h₁ h₂

end Pine71.Swell
end
end
end UnitDuoTrace

section UnitCedarPage
section Hemlock
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

variable {f z₀ i' : ℕ}


namespace Cedar
open Hemlock
structure Page (b u f v a w z p l d c : ℕ) : Prop extends Basics b u a w l d where
  supply : ∀ q, 6≤q → q≤v → clearAt a w z p b u f q →
    ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),FourthMotion.increment ⟨a,w,z,p,2*z⟩ ⟨a-b,w-u,z-2,p-f,2*z-4⟩ Banner.scale q t*r t)≤c ∧
      ∀ t≤w,Mixed b u a w l d q t (r t)

theorem page {xs : List Node} (h : pageMix b u a w l d i j xs=true)
    (ok : FourthMotion.zone a w z₀ p (2*z₀) ∧ FourthMotion.zone (a-b) (w-u) (z₀-2) (p-f) (2*z₀-4) ∧
      v≤u ∧ v≤7)
    (hc : test a w z₀ p b u f 6 i j c xs && (if v=7 then test a w z₀ p b u f 7 i j c xs else true) = true) :
    Page b u f v a w z₀ p l d c := by
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',?_⟩
  intro q hq hv hn
  refine ⟨bdr u q i j xs,?_,fun t ht => bdr_mix ha'.positive (hv.trans ok.2.2.1) ht hc'⟩
  have he : test a w z₀ p b u f q i j c xs = true := by
    rw [Bool.and_eq_true] at hc
    rcases (show q=6 ∨ q=7 ∧ v=7 by have := ok.2.2.2;omega) with rfl|⟨rfl,rfl⟩
    · exact hc.1
    simpa using hc.2
  unfold test at he
  split at he
  · contradiction
  rename_i a ha
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound (FourthMotion.sound ok.1 ok.2.1 hn) (Nat.zero_le _) (by omega) ha).trans
    (of_decide_eq_true he)

end Cedar
end Pine71.Swell
end
end Hemlock
end UnitCedarPage
end PackP16LinearMotion107

