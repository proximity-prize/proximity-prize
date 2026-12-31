import ProximityPrize.SubmissionLower.P16FourthRight0
import ProximityPrize.SubmissionLower.P16FourthRight2
import ProximityPrize.SubmissionLower.P16Arc035
import ProximityPrize.SubmissionLower.P16FourthLeft1

set_option linter.all false
set_option Elab.async false

section UnitFourthRightSum
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000
noncomputable section
namespace Pine71.Contact.JointSeed.FourthRight
open Finset
open scoped Classical

theorem table (g : ℕ → ℕ → ℕ → ℕ) (data : ℕ → ℕ) (h : ∀ i : ℕ,i<31 → subtotal g i = data i) :
    rows 92 25 g = loop data 31 := by
  unfold rows
  rw [show 92/3+1=31 by decide,loop_eq,loop_eq]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

def value0 (i : ℕ) := ([4499654237244,4246227312570,3998346622083,3756136067973,3519719552430,3289220977644,3064764245805,2846473259103,2634471919728,2428884129870,2229833791719,2037444807465,1849648177314,1668736569195,1494833753196,1328063499405,1168549577910,1016415758799,871785812160,734783508081,605532902436,484159657905,370791550800,265558471065,168592422276,80027521641,0,0,0,0,0] : List ℕ)[i]?.getD 0
def value1 (i : ℕ) := ([15352451,14702252,14054023,13407502,12762547,12119136,11477367,10837458,10199747,9564692,8932871,8304982,7671874,7044053,6422590,5808662,5203552,4608649,4025448,3455550,2900671,2362660,1843504,1345328,870395,421106,0,0,0,0,0] : List ℕ)[i]?.getD 0
def value2 (i : ℕ) := ([14432927,13822317,13214137,12608021,12003723,11401117,10800197,10201077,9603991,9009293,8417457,7829077,7235444,6646430,6063002,5486233,4917302,4357494,3808200,3270918,2747271,2239020,1748064,1276440,826323,400026,0,0,0,0,0] : List ℕ)[i]?.getD 0
def value3 (i : ℕ) := ([14208150,13607140,13008683,12412387,11817980,11225310,10634345,10045173,9458002,8873160,8291095,7712375,7128399,6548883,5974768,5407101,4847035,4295829,3754848,3225565,2709581,2208635,1724604,1259503,815485,394841,0,0,0,0,0] : List ℕ)[i]?.getD 0
theorem values (i : ℕ) (hi : i<31) :
    subtotal capacity i = value0 i ∧ subtotal (demand 165) i = value1 i ∧ subtotal (demand 161) i = value2 i ∧ subtotal (demand 160) i = value3 i := by
  interval_cases i
  · exact sum0
  · exact sum1
  · exact sum2
  · exact sum3
  · exact sum4
  · exact sum5
  · exact sum6
  · exact sum7
  · exact sum8
  · exact sum9
  · exact sum10
  · exact sum11
  · exact sum12
  · exact sum13
  · exact sum14
  · exact sum15
  · exact sum16
  · exact sum17
  · exact sum18
  · exact sum19
  · exact sum20
  · exact sum21
  · exact sum22
  · exact sum23
  · exact sum24
  · exact sum25
  · exact sum26
  · exact sum27
  · exact sum28
  · exact sum29
  · exact sum30
theorem calc0 : heightSum 132102 (165*178305-132102) = 50658656105817 := by
  rw [← col_rows (show 0<132102 by decide) _]
  refine Eq.trans (table capacity value0 (fun i hi => (values i hi).1)) ?_
  decide +kernel
theorem calc1 : bill 165 = 195699070 := by
  rw [← fee_rows 165]
  refine Eq.trans (table (demand 165) value1 (fun i hi => (values i hi).2.1)) ?_
  decide +kernel
theorem calc2 : bill 161 = 184365501 := by
  rw [← fee_rows 161]
  refine Eq.trans (table (demand 161) value2 (fun i hi => (values i hi).2.2.1)) ?_
  decide +kernel
theorem calc3 : bill 160 = 181588877 := by
  rw [← fee_rows 160]
  refine Eq.trans (table (demand 160) value3 (fun i hi => (values i hi).2.2.2)) ?_
  decide +kernel

end Pine71.Contact.JointSeed.FourthRight
end
end UnitFourthRightSum

section UnitFourthEquation
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed.Fourth
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
abbrev Pair (α : k) := Image α 165 × Image α 164

def rhs (α : k) : Form k →ₗ[k] Pair α :=
  ((project α 165).comp (LinearMap.mulLeft k (xx 3))).prod (project α 164)

theorem rhs_val (α : k) (G : Form k) :
    rhs α G = (project α 165 (xx 3 * G), project α 164 G) := rfl

def descend (α : k) : Image α 165 →ₗ[k] Pair α :=
  ((closed α 165).restrictScalars k).liftQ (rhs α) (by
    intro G hG
    have h : lineX α^165 ∣ G := Ideal.mem_span_singleton.mp hG
    rw [LinearMap.mem_ker, rhs_val, Prod.mk_eq_zero, project_zero, project_zero]
    exact ⟨dvd_mul_of_dvd_right h _, (pow_dvd_pow _ (by decide : 164 ≤ 165)).trans h⟩)

theorem descend_val (α : k) (G : Form k) : descend α (project α 165 G) = rhs α G := rfl

def up (α : k) : Image α 160 →ₗ[k] Image α 164 :=
  ((closed α 160).restrictScalars k).liftQ
    ((project α 164).comp (LinearMap.mulLeft k (lineX α ^ 4))) (by
      intro G hG
      have h : lineX α^160 ∣ G := Ideal.mem_span_singleton.mp hG
      rw [LinearMap.mem_ker, LinearMap.comp_apply,LinearMap.mulLeft_apply,project_zero]
      rw [show 164=4+160 by decide,pow_add]
      exact mul_dvd_mul dvd_rfl h)

theorem up_val (α : k) (G : Form k) :
    up α (project α 160 G) = project α 164 (lineX α ^ 4 * G) := rfl

def earlyKeys := FourthRight.tiles.sigma fun x => range (min 4 (FourthRight.charge 165 x))

theorem early_count : earlyKeys.card + FourthRight.bill 161 = FourthRight.bill 165 := by
  simp only [earlyKeys,card_sigma,card_range,FourthRight.bill,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold FourthRight.charge Tickets.Fourth.fee
  dsimp only
  omega

def early (α : k) : Submodule k (Pair α) :=
  Submodule.span k (Set.range fun j : ↥earlyKeys => descend α (col α 165 j.val.1 j.val.2))

instance finite_early : Module.Finite k (early α) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem early_bound (α : k) : finrank k (early α) ≤ earlyKeys.card := by
  rw [early,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

def together (α : k) : Submodule k (Pair α) :=
  ((FourthLeft.targets α 165).map (LinearMap.inl k _ _) ⊔
    (FourthRight.targets α 160).map ((LinearMap.inr k _ _).comp (up α))) ⊔ early α

instance finite_together : Module.Finite k (together α) := by
  unfold together
  infer_instance

private theorem sup_le_add {M : Type} [AddCommGroup M] [Module k M] (S T : Submodule k M)
    [Module.Finite k S] [Module.Finite k T] :
    finrank k (S ⊔ T : Submodule k M) ≤ finrank k S + finrank k T :=
  (Nat.le_add_right ..).trans (Submodule.finrank_sup_add_finrank_inf_eq S T).le

theorem together_bound (α : k) :
    finrank k (together α) ≤ FourthLeft.bill 165 + FourthRight.bill 160 + earlyKeys.card := by
  unfold together
  refine (sup_le_add _ _).trans (Nat.add_le_add ?_ (early_bound _))
  refine (sup_le_add _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (Submodule.finrank_map_le _ _).trans (FourthLeft.targets_bound ..)
  · exact (Submodule.finrank_map_le _ _).trans (FourthRight.targets_bound ..)

theorem from_left {v : Image α 165} (h : v ∈ FourthLeft.targets α 165) :
    (v, (0 : Image α 164)) ∈ together α :=
  Submodule.mem_sup_left (Submodule.mem_sup_left ⟨v,h,rfl⟩)

theorem from_right {v : Image α 160} (h : v ∈ FourthRight.targets α 160) :
    ((0 : Image α 165),up α v) ∈ together α :=
  Submodule.mem_sup_left (Submodule.mem_sup_right ⟨v,h,rfl⟩)

theorem spill (α : k) (h : ℕ) (ha : a+b+c+d ≤ 221) (hw : b+2*c+3*d ≤ 92)
    (hd : d ≤ 25) (hc : c+d ≤ 40) (hR : c+2*d ≤ 51) (htop : FourthRight.headroom (a+b+c+d) (b+c+d)) :
    project α 165 (xx 3 * (unitJet α).raw (h+4) a b c d) ∈ FourthLeft.targets α 165 := by
  have hh : a+b+c+d + (b+c+d) ≤ 277 := by
    unfold FourthRight.headroom FourthRight.topCap at htop
    omega
  have M := FourthLeft.raw_tile α h 165 (a:=a+1) (b:=b) (c:=c) (d:=d)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold FourthLeft.headroom FourthLeft.topCap; omega)
  have N := FourthLeft.raw_tile α (h+1) 165 (a:=a) (b:=b+1) (c:=c) (d:=d)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold FourthLeft.headroom FourthLeft.topCap; omega)
  have P := FourthLeft.raw_tile α (h+2) 165 (a:=a) (b:=b) (c:=c+1) (d:=d)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold FourthLeft.headroom FourthLeft.topCap; omega)
  have S := FourthLeft.raw_tile α (h+3) 165 (a:=a) (b:=b) (c:=c) (d:=d+1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold FourthLeft.headroom FourthLeft.topCap; omega)
  have L := Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ M N) P) S
  rw [← map_sub,← map_add,← map_sub] at L
  convert L using 2
  simp only [Jet.raw,unitJet,pow_add,pow_one]
  unfold lead
  ring

theorem late (α : k) (h : ℕ) (ha : a+b+c+d ≤ 221) (hw : b+2*c+3*d ≤ 92)
    (hd : d ≤ 25) (hc : c+d ≤ 40) (hR : c+2*d ≤ 51) (htop : FourthRight.headroom (a+b+c+d) (b+c+d)) :
    rhs α ((unitJet α).raw (h+4) a b c d) ∈ together α := by
  have H := from_left (spill α h ha hw hd hc hR htop)
  have G := from_right (FourthRight.raw_tile α h 160 ha hw hd hc hR htop)
  rw [up_val] at G
  have HH := Submodule.add_mem _ H G
  rw [Prod.mk_add_mk,add_zero,zero_add] at HH
  rw [rhs_val]
  convert HH using 3
  simp only [unitJet,Jet.raw,pow_add]
  ring

theorem descend_targets (α : k) :
    FourthRight.targets α 165 ≤ (together α).comap (descend α) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨x,h⟩,hx⟩,rfl⟩
  rw [FourthRight.keys, mem_sigma,mem_range] at hx
  change descend α (col α 165 x h) ∈ together α
  by_cases hh : h < 4
  · have H : (⟨x,h⟩ : Σ _ : Shape, ℕ) ∈ earlyKeys :=
      mem_sigma.mpr ⟨hx.1,mem_range.mpr (lt_min hh hx.2)⟩
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range.mpr ⟨⟨_,H⟩,rfl⟩))
  obtain ⟨hl,hw,hd,hc,hR,ht⟩ := FourthRight.tile.mp hx.1
  rw [deg_eq] at hl ht
  rw [ord_eq] at hw
  change x 2 + 2*x 3 ≤ 51 at hR
  rw [col,descend_val,←Nat.sub_add_cancel (Nat.le_of_not_gt hh)]
  exact late α (h-4) hl hw hd hc hR ht

def signal (α β : k) : Form k × Form k →ₗ[k] Pair α :=
  ((LinearMap.inl k _ _).comp (channel α β 165)).coprod
    ((descend α).comp (channel α β 165))

theorem signal_val (α β : k) (F G : Form k) :
    signal α β (F,G) =
      (project α 165 (tube α β F + xx 3 * tube α β G), project α 164 (tube α β G)) := by
  rw [map_add]
  change (((project α 165 (tube α β F),0) : Pair α) + rhs α (tube α β G)) = _
  rw [rhs_val,Prod.mk_add_mk,zero_add]

abbrev Left (k : Type) [Field k] := FourthLeft.collect k 132102 (165*178305-0)
abbrev Right (k : Type) [Field k] := FourthRight.collect k 132102 (165*178305-132102)
abbrev Both (k : Type) [Field k] := ↥(Left k) × ↥(Right k)

def send (α β : k) : Both k →ₗ[k] Pair α :=
  (signal α β).comp ((Left k).subtype.prodMap (Right k).subtype)

theorem sent (α β : k) :
    (⊤ : Submodule k (Both k)).map (send α β) ≤ together α := by
  rintro _ ⟨⟨F,G⟩,_,rfl⟩
  have L := FourthLeft.collected α β 165 132102 (165*178305-0) ⟨F.1,F.2,rfl⟩
  have H := FourthRight.collected α β 165 132102 (165*178305-132102) ⟨G.1,G.2,rfl⟩
  exact Submodule.add_mem _ (from_left L) (descend_targets α H)

theorem sent_bound (α β : k) :
    finrank k ↥((⊤ : Submodule k (Both k)).map (send α β)) ≤
      FourthLeft.bill 165 + FourthRight.bill 160 + earlyKeys.card :=
  (Submodule.finrank_mono (sent α β)).trans (together_bound _)


theorem combined_surplus :
    FourthLeft.heightSum 132102 (165*178305-0) +
      FourthRight.heightSum 132102 (165*178305-132102) =
      262144*(FourthLeft.bill 165 + FourthRight.bill 160 + earlyKeys.card) + 5790762349 := by
  have he := early_count
  rw [FourthRight.calc2, FourthRight.calc1] at he
  rw [FourthLeft.calc0, FourthRight.calc0, FourthLeft.calc1, FourthRight.calc3]
  omega

private theorem pair_dimension {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module k U] [Module k V] [Module.Finite k U] [Module.Finite k V] :
    finrank k (U × V) = finrank k U + finrank k V := Module.finrank_prod

theorem interpolate {ι : Type} [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144) :
    ∃ F ∈ Left k, ∃ G ∈ Right k, (F ≠ 0 ∨ G ≠ 0) ∧
      ∀ i, lineX (pin i)^165 ∣ tube (pin i) (msg i) F + xx 3 * tube (pin i) (msg i) G ∧
        lineX (pin i)^164 ∣ tube (pin i) (msg i) G := by
  by_contra he
  have hk (x : Both k) (_ : x ∈ (⊤ : Submodule k (Both k)))
      (hx : ∀ i, send (pin i) (msg i) x = 0) : x ∈ (⊥ : Submodule k (Both k)) := by
    refine (Submodule.mem_bot k).mpr ?_
    by_contra h₀
    apply he
    refine ⟨x.1.1,x.1.2,x.2.1,x.2.2,?_,?_⟩
    · by_contra! h
      exact h₀ (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
    intro i
    have H := hx i
    change signal (pin i) (msg i) (x.1.val,x.2.val) = 0 at H
    rwa [signal_val,Prod.mk_eq_zero,project_zero,project_zero] at H
  let : ∀ i : ι, Module k (Pair (pin i)) := fun i => inferInstanceAs (Module k (Pair (pin i)))
  have H := simultaneous (k:=k) (M:=Both k) (V:=⊤) (W:=⊥) (I:=ι) (P:=fun i => Pair (pin i)) (fun i => send (pin i) (msg i)) hk
  have h₀ : finrank k (Both k) =
      FourthLeft.heightSum 132102 (165*178305-0) +
      FourthRight.heightSum 132102 (165*178305-132102) := by
    exact (pair_dimension (k:=k) (U:=↥(Left k)) (V:=↥(Right k))).trans
      (congrArg₂ Nat.add (series_dim k FourthLeft.tiles (fun x => 165*178305-0-132102*x.degree))
        (series_dim k FourthRight.tiles (fun x => 165*178305-132102-132102*x.degree)))
  rw [finrank_bot,Nat.add_zero,finrank_top,h₀,combined_surplus] at H
  have ht := H.trans (sum_le_sum (fun i _ => sent_bound (pin i) (msg i)))
  rw [sum_const,card_univ,hn,smul_eq_mul] at ht
  omega

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}
variable {P : Polynomial k}

def last (P : Polynomial k) := Polynomial.derivative (state P 3)

theorem higher (α : k) (P : Polynomial k) :
    localX α^5 ∣ 4*defect (localX α) (Polynomial.C (P.eval α)) (state P) + localX α^4*last P := by
  induction P using Polynomial.induction_on with
  | C x => simp [last,defect,state]
  | add P Q hp hq =>
    convert dvd_add hp hq using 1
    simp only [last, Polynomial.eval_add,state_add,defect,map_add,Pi.add_apply]
    ring
  | monomial n x hp =>
    generalize he : Polynomial.C x*Polynomial.X^n = P at hp
    rw [pow_succ _ n,←mul_assoc,he,Polynomial.eval_mul,Polynomial.eval_X]
    have h : 4*defect (localX α) (Polynomial.C (P.eval α*α)) (state (P*Polynomial.X)) +
        localX α^4*last (P*Polynomial.X) = Polynomial.C α *
        (4*defect (localX α) (Polynomial.C (P.eval α)) (state P) + localX α^4 * last P) +
        localX α^5 * last P := by
      rw [last,last,state_mul]
      simp only [defect,tick,Matrix.cons_val,Pi.add_apply,localX,map_mul,
        Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_X,state,
        Polynomial.derivative_ofNat]
      ring
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_right ..)

variable [CharP k 2130706433]

theorem read_four (hp : P.eval α = β)
    (hF : lineX α^165 ∣ tube α β F + xx 3 * tube α β G)
    (hG : lineX α^164 ∣ tube α β G) :
    localX α^165 ∣ 24 * eval (state P) F - last P * eval (state P) G := by
  subst β
  obtain ⟨y,h₁,h₂,h₃,h₄⟩ :=
    (state_moves α P).output (six_unit (RingHom.id (Polynomial k)))
  have ht (U : Form k) : eval y (tube α (P.eval α) U) = eval (state P) U := by
    induction U using MvPolynomial.induction_on with
    | C p => rw [tube_C,eval_C,eval_C]
    | add U V h k => rw [map_add,map_add,map_add,h,k]
    | mul_X U i ih =>
      rw [map_mul,map_mul,map_mul,ih,tube_X,eval_X]
      congr 1
      fin_cases i <;> simp [lead,lineX,eval_C,eval_X,h₁,h₂,h₃,h₄]
  have h := higher α P
  rw [defect,h₁,h₂,h₃,h₄,show localX α^5=localX α^4*localX α by ring] at h
  have he : localX α ∣ 24*y 3 + last P := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero 4 (show localX α ≠ 0 from Polynomial.X_sub_C_ne_zero α))).mp
    convert h using 1
    ring
  have hy := map_dvd (eval y) hF
  rw [map_pow,lineX,eval_C,map_add,map_mul,ht,ht,eval_X] at hy
  have hh := mul_dvd_mul he (read_order (P:=P) rfl hG)
  rw [←pow_succ'] at hh
  convert dvd_sub (dvd_mul_of_dvd_right hy 24) hh using 1
  ring

theorem vanishing (ρ : K →+* k) (fam : Family) (fit : Fits fam 132102)
    (hF : altitude 132102 F < 165*178305)
    (hG : altitude 132102 G < 165*178305-132102)
    (h : ∀ i, lineX (grid ρ i)^165 ∣ tube (grid ρ i) (word ρ fam i) F +
        xx 3 * tube (grid ρ i) (word ρ fam i) G ∧
        lineX (grid ρ i)^164 ∣ tube (grid ρ i) (word ρ fam i) G)
    {z : K} (hz : z ∈ fam.labels) :
    let P := (fam.g z).map ρ
    24 * eval (state P) F = last P * eval (state P) G := by
  intro P
  have hd : P.natDegree ≤ 132102 := (Polynomial.natDegree_map_le ..).trans (fit z hz)
  have he : (last P).natDegree ≤ 132102 :=
    (Polynomial.natDegree_derivative_le ..).trans ((Nat.sub_le ..).trans (state_deg hd 3))
  by_contra ht
  obtain ⟨s,hs,hq⟩ := chosen ρ fam hz
  have hb := roots_bound (J:=s) (μ:=fun _ => 165) (grid_inj ρ) (sub_ne_zero.mpr ht)
    (fun i hi => read_four (hq i hi) (h i).1 (h i).2)
  rw [sum_const,hs,smul_eq_mul] at hb
  have ha := Polynomial.natDegree_sub_le (24 * eval (state P) F) (last P * eval (state P) G)
  have h1 := Polynomial.natDegree_mul_le (p:=(24:Polynomial k)) (q:=eval (state P) F)
  have h2 := Polynomial.natDegree_mul_le (p:=last P) (q:=eval (state P) G)
  have h3 := read_degree hd F
  have h4 := read_degree hd G
  have h₀ : (24:Polynomial k).natDegree = 0 := by
    rw [←map_ofNat (Polynomial.C (R:=k)),Polynomial.natDegree_C]
  omega

structure Result (ρ : K →+* k) (fam : Family) (F G : Form k) : Prop where
  live : F ≠ 0 ∨ G ≠ 0
  left : F.totalDegree ≤ 222 ∧ Raw.index F ≤ 96
  right : G.totalDegree ≤ 221 ∧ Raw.index G ≤ 92
  fh : altitude 132102 F < 165*178305
  gh : altitude 132102 G < 165*178305-132102
  hits : ∀ z ∈ fam.labels, let P := (fam.g z).map ρ
    24 * eval (state P) F = last P * eval (state P) G

theorem exists_equation (ρ : K →+* k) (fam : Family) (fit : Fits fam 132102) :
    ∃ F G, Result ρ fam F G := by
  obtain ⟨F,hF,G,hG,ne,hit⟩ := interpolate (grid ρ) (word ρ fam) IRSProfile.card_index
  obtain ⟨hf,ha⟩ := (physical_iff (by decide : 0 < 165*178305-0)).mp (FourthLeft.collect_physical hF)
  obtain ⟨hg,hb⟩ := (physical_iff (by decide : 0 < 165*178305-132102)).mp (FourthRight.collect_physical hG)
  exact ⟨F,G,ne,full_box.mp (box_mono le_rfl le_rfl (by decide : 26 ≤ 96) hf),
    full_box.mp (box_mono le_rfl le_rfl (by decide : 25 ≤ 92) hg),
    ha,hb,fun _ hz => vanishing ρ fam fit ha hb hit hz⟩
end Pine71.Contact.JointSeed.Fourth
end
end UnitFourthEquation
