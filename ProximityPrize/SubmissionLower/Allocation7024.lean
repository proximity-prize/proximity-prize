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

/-- Split `fixedPrimes f` into factors dividing and not dividing `G0`. -/
def fixedDiv (G0 : Poly4) : Finset Poly4 :=
  (fixedPrimes f).filter fun p => p ∣ G0

def fixedNdiv (G0 : Poly4) : Finset Poly4 :=
  (fixedPrimes f).filter fun p => ¬ p ∣ G0

def allocatedMov (W : WindowCert) (E : Finset Poly4) (G0 : Poly4) : Class4 :=
  addClass4 (addClass4 (mass (light f W) f.m) (volume (fixedNdiv f G0)))
    (scaleClass4 (order W) (volume (heavy W f \ E)))

lemma fixedDiv_sub (G0 : Poly4) : fixedDiv f G0 ⊆ fixedPrimes f := Finset.filter_subset _ _

lemma fixedNdiv_sub (G0 : Poly4) : fixedNdiv f G0 ⊆ fixedPrimes f := Finset.filter_subset _ _

lemma fixedDiv_disj (G0 : Poly4) : Disjoint (fixedDiv f G0) (fixedNdiv f G0) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  exact (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hp).2

lemma fixedDiv_union_ndiv (G0 : Poly4) : fixedDiv f G0 ∪ fixedNdiv f G0 = fixedPrimes f := by
  ext p
  simp only [fixedDiv, fixedNdiv, Finset.mem_union, Finset.mem_filter]
  tauto

lemma coord_fixedDiv_add_ndiv (G0 : Poly4) (i : Fin 5) :
    coord5 (volume (fixedDiv f G0)) i + coord5 (volume (fixedNdiv f G0)) i =
      coord5 (volume (fixedPrimes f)) i := by
  have hn : ∀ p ∈ fixedPrimes f, p ≠ 0 := fun p hp => (f.irr p (Finset.mem_filter.mp hp).1).ne_zero
  rw [coord_vol _ (fun p hp => hn p (fixedDiv_sub f G0 hp)),
    coord_vol _ (fun p hp => hn p (fixedNdiv_sub f G0 hp)),
    coord_vol _ hn, ← Finset.sum_union (fixedDiv_disj f G0), fixedDiv_union_ndiv]

lemma coord_fixedDiv_add_mov (W : WindowCert) (E : Finset Poly4) (G0 : Poly4) (i : Fin 5) :
    coord5 (volume (fixedDiv f G0)) i + coord5 (allocatedMov f W E G0) i =
      coord5 (allocated f W E) i := by
  rw [allocatedMov, allocated]
  simp only [coord_add, coord_scale]
  have h := coord_fixedDiv_add_ndiv f G0 i
  omega

lemma allocatedMov_ch (W : WindowCert) (E : Finset Poly4) (G0 : Poly4) :
    Chamber4 (allocatedMov f W E G0).1 :=
  chamber4_add (chamber4_add (chamber4_exactClass4 _) (vol_ch _))
    (chamber4_scale (vol_ch _) (order W))

lemma fee_total_mov (W : WindowCert) (r : Rate) (E : Finset Poly4) (G0 : Poly4) :
    fee r (allocatedMov f W E G0) = fee r (mass (light f W) f.m) +
      fee r (volume (fixedNdiv f G0)) + order W * fee r (volume (heavy W f \ E)) := by
  simp only [fee_eq, allocatedMov, coord_add, coord_scale, Nat.mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma fixedDiv_zfree (G0 : Poly4) : (volume (fixedDiv f G0)).2 = 0 := by
  have hn : ∀ p ∈ fixedDiv f G0, p ≠ 0 :=
    fun p hp => (f.irr p (Finset.mem_filter.mp (fixedDiv_sub f G0 hp)).1).ne_zero
  change coord5 (volume (fixedDiv f G0)) 4 = 0
  rw [coord_vol _ hn]
  exact Finset.sum_eq_zero fun p hp => (Finset.mem_filter.mp (fixedDiv_sub f G0 hp)).2.1

lemma fixedDiv_le_zero :
    leClass4 (volume (fixedDiv F (D.G 0))) ((rowClass4 (W.ones 0)).1, 0) := by
  have hsub : fixedDiv F (D.G 0) ⊆ F.s :=
    (fixedDiv_sub F (D.G 0)).trans (Finset.filter_subset _ _)
  have hn : ∀ p ∈ fixedDiv F (D.G 0), p ≠ 0 := fun p hp => (F.irr p (hsub hp)).ne_zero
  refine of_coord_le fun i => ?_
  by_cases hi : i = 4
  · subst hi
    change (volume (fixedDiv F (D.G 0))).2 ≤ 0
    rw [fixedDiv_zfree]
  · have hmd := mass_dvd F hsub (D.ne 0) (D.cap 0) 1
      (fun p hp => by simpa only [pow_one] using (Finset.mem_filter.mp hp).2) i
    rw [one_mul, ← coord_vol _ hn] at hmd
    fin_cases i
    · exact hmd
    · exact hmd
    · exact hmd
    · exact hmd
    · exact (hi rfl).elim

lemma allocatedMov_le_firstCap (r : Reserved D F e E) :
    leClass4 (allocatedMov F W E (D.G 0)) (firstCap W e) := by
  refine of_coord_le fun i => ?_
  have h1 := coord_fixedDiv_add_mov F W E (D.G 0) i
  have h2 := coord_le (allocation_bound D F r) i
  omega

lemma fixedDiv_le_firstCap (r : Reserved D F e E) :
    leClass4 (volume (fixedDiv F (D.G 0))) (firstCap W e) := by
  refine of_coord_le fun i => ?_
  have h1 := coord_fixedDiv_add_mov F W E (D.G 0) i
  have h2 := coord_le (allocation_bound D F r) i
  omega

lemma fixedDiv_nonempty_bounds {G0 : Poly4} (hne : (fixedDiv f G0).Nonempty) :
    let V := volume (fixedDiv f G0)
    1 ≤ V.1.1 ∧ 2 ≤ V.1.2.2.2 ∧ V.1.2.2.2 ≤ 2 * V.1.1 ∧
      1 ≤ V.1.2.2.1 ∧ (V.1.2.2.2 + 1) / 2 ≤ V.1.2.1 := by
  obtain ⟨p0, hp0⟩ := hne
  have hn : ∀ p ∈ fixedDiv f G0, p ≠ 0 :=
    fun p hp => (f.irr p (Finset.mem_filter.mp (fixedDiv_sub f G0 hp)).1).ne_zero
  have hu0 : 1 ≤ (exactClass4 p0).1.2.2.1 :=
    (Finset.mem_filter.mp (fixedDiv_sub f G0 hp0)).2.2
  have hle := vol_single hn hp0
  have hch := vol_ch (fixedDiv f G0)
  unfold Chamber4 at hch
  unfold leClass4 leCap4 at hle
  dsimp only
  omega

lemma heavy_le_div_mov (W : WindowCert) (E : Finset Poly4) (G0 : Poly4) {vm : Class4}
    (hvm : leClass4 (allocatedMov f W E G0) vm) :
    leClass4 (volume (heavy W f \ E)) (divClass vm (order W)) := by
  refine of_coord_le fun i => ?_
  rw [coord_div, Nat.le_div_iff_mul_le (show 0 < order W from Nat.succ_pos _), mul_comm]
  have hi := coord_le hvm i
  rw [allocatedMov, coord_add, coord_scale] at hi
  omega

end
end Koala7024
