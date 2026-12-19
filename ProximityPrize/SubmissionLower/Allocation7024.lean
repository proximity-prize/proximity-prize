import ProximityPrize.SubmissionLower.LateCount7024

/-! Share the first donor between static factors, light moving factors
with their multiplicities, and a full jet order of copies of each heavy W factor. -/

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7024
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (Poly4 p7000)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob (hasseZ4 hasCap4_hasseZ4)
open Koala7000.MiddleBanks (WindowCert)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024.Contact
open scoped Classical

noncomputable section

variable {P : Poly4} (f : Factors P)

def light (W : WindowCert) : Finset Poly4 := f.s.filter fun p => 1 ≤ p.degreeOf 3 ∧ 1 ≤ (exactClass4 p).1.2.1 ∧ f.m p ≤ depth W
def fixedPrimes := f.s.filter fun p => (exactClass4 p).2 = 0 ∧ 1 ≤ (exactClass4 p).1.2.2.1
def zOnly := f.s.filter fun p => (exactClass4 p).1.1 = 0
def lowerStatic := f.s.filter fun p =>
  1 ≤ (exactClass4 p).1.1 ∧ (exactClass4 p).2 = 0 ∧ (exactClass4 p).1.2.2.1 = 0
def movingValue := f.s.filter fun p =>
  1 ≤ (exactClass4 p).1.1 ∧ 1 ≤ (exactClass4 p).2 ∧ (exactClass4 p).1.2.1 = 0

def allocated (W : WindowCert) (E : Finset Poly4) : Class4 :=
  addClass4 (addClass4 (mass (light f W) f.m) (volume (fixedPrimes f)))
    (scaleClass4 (order W) (volume (heavy W f \ E)))

lemma mass_coord (W : WindowCert) (i : Fin 5) :
    coord5 (mass (light f W) f.m) i + coord5 (volume (fixedPrimes f)) i +
      order W * coord5 (volume (heavy W f)) i ≤ coord5 (mass f.s f.m) i := by
  have hn : ∀ p ∈ f.s, p ≠ 0 := fun p hp => (f.irr p hp).ne_zero
  rw [coord_mass (light f W) f.m (fun p hp => hn p (Finset.mem_filter.mp hp).1),
    coord_vol (fixedPrimes f) (fun p hp => hn p (Finset.mem_filter.mp hp).1),
    coord_vol (heavy W f) (fun p hp => hn p (Finset.mem_filter.mp hp).1),coord_mass _ _ hn]
  unfold light fixedPrimes heavy
  simp only [Finset.sum_filter,Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpos := f.pos p hp
  have ha : (exactClass4 p).2 = p.degreeOf 3 := rfl
  have hlt : coord5 (exactClass4 p) i ≤ f.m p * coord5 (exactClass4 p) i :=
    Nat.le_mul_of_pos_left _ hpos
  have hbig : order W ≤ f.m p → order W * coord5 (exactClass4 p) i ≤ f.m p * coord5 (exactClass4 p) i :=
    fun h => Nat.mul_le_mul_right _ h
  unfold order at *
  split_ifs <;> omega

variable {W : WindowCert} {A : Finset K} {J : Marks}
variable (D : Donors W A J) (F : Factors (D.G 4)) {e : Reserve} {E : Finset Poly4}

lemma allocation_bound (r : Reserved D F e E) : leClass4 (allocated F W E) (firstCap W e) := by
  have hch : Chamber4 (allocated F W E).1 :=
    chamber4_add (chamber4_add (chamber4_exactClass4 _) (vol_ch _)) (chamber4_scale (vol_ch _) (order W))
  refine trim_upper hch (of_coord_le fun i => ?_)
  have hdiff := vol_diff (through_ne D F 0) r.heavy i
  change coord5 (volume (heavy W F \ E)) i + coord5 (volume E) i = coord5 (volume (heavy W F)) i at hdiff
  have htotal : coord5 (mass F.s F.m) i ≤ coord5 (base W) i :=
    coord_le (mass_le F (D.ne 4) (D.cap 4)) i
  have h := mass_coord F W i
  rw [← hdiff, Nat.mul_add] at h
  have hl := Nat.mul_le_mul_left (order W) (coord_le r.loss i)
  rw [allocated,coord_add,coord_add,coord_scale,coord_sub,coord_scale]
  omega

lemma allocation_le {W : WindowCert} {x y z t : Class4}
    (h : leClass4 (addClass4 (addClass4 x y) (scaleClass4 (order W) z)) t) :
    leClass4 x t ∧ leClass4 y t := by
  have hh := coord_le h
  constructor <;> refine of_coord_le fun i => ?_ <;>
    have h' := hh i <;> rw [coord_add,coord_add] at h' <;> omega

lemma fee_total (W : WindowCert) (r : Rate) (E : Finset Poly4) :
    fee r (allocated f W E) = fee r (mass (light f W) f.m) + fee r (volume (fixedPrimes f)) +
      order W * fee r (volume (heavy W f \ E)) := by
  simp only [fee_eq,allocated,coord_add,coord_scale,Nat.mul_add,Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

def loci (A : Finset K) (J : Marks) (S : Finset Poly4) : Finset K :=
  S.biUnion (locus A J)

lemma in_loci {S : Finset Poly4} {p : Poly4} {γ : K} (hp : p ∈ S)
    (hγ : γ ∈ A) (hv : p ∈ J γ) : γ ∈ loci A J S :=
  Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hγ,hv⟩⟩

def cheap (A : Finset K) (J : Marks) : Finset K :=
  (loci A J (zOnly f) ∪ loci A J (lowerStatic f)) ∪ loci A J (movingValue f)

lemma active_light {γ : K} (hγ : γ ∈ A) (hc : γ ∉ cheap f A J)
    (hs : γ ∉ loci A J (fixedPrimes f)) (hh : γ ∉ loci A J (heavy W f))
    (p : Poly4) (hp : p ∈ f.s) (hv : p ∈ J γ) : p ∈ light f W := by
  have hd : (exactClass4 p).1.1 ≠ 0 := fun h => hc (Finset.mem_union_left _
    (Finset.mem_union_left _ (in_loci (S := zOnly f) (Finset.mem_filter.mpr ⟨hp,h⟩) hγ hv)))
  have ha : 1 ≤ (exactClass4 p).2 := by
    by_contra! h
    by_cases hu : (exactClass4 p).1.2.2.1 = 0
    · exact hc (Finset.mem_union_left _ (Finset.mem_union_right _
        (in_loci (S := lowerStatic f) (Finset.mem_filter.mpr ⟨hp,by omega,by omega,hu⟩) hγ hv)))
    · exact hs (in_loci (Finset.mem_filter.mpr ⟨hp,by omega,by omega⟩) hγ hv)
  have ht : 1 ≤ (exactClass4 p).1.2.1 := by
    by_contra! h
    exact hc (Finset.mem_union_right _ (in_loci (S := movingValue f)
      (Finset.mem_filter.mpr ⟨hp,by omega,ha,by omega⟩) hγ hv))
  refine Finset.mem_filter.mpr ⟨hp,ha,ht,?_⟩
  by_contra! h
  exact hh (in_loci (Finset.mem_filter.mpr ⟨hp,ha,ht,h⟩) hγ hv)

end
end Koala7024
