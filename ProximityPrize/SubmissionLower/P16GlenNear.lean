import ProximityPrize.SubmissionLower.P16Arc024
import ProximityPrize.SubmissionLower.P16SpireChange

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
    (hout : pencil H ⟨0,3,0⟩ = 0) (hk : Broad j₀) (hd : GlenBroad j₀) (hj : pencil H j₀ ≠ 0) :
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
  refine ⟨_,data hb hp hl hi hn ht h hg he he' (fun i => three_at hu (ht i) hc hk hj) M,?_⟩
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
