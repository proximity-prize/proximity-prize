import ProximityPrize.SubmissionLower.QuadFocusProportional
import ProximityPrize.SubmissionLower.QuadLensWedge
import ProximityPrize.SubmissionLower.QuadTensorTin
import ProximityPrize.SubmissionLower.QuadTensorPlait
import ProximityPrize.SubmissionLower.QuadTensorRock
import ProximityPrize.SubmissionLower.QuadLoomFluxMatch
import ProximityPrize.SubmissionLower.QuadTensorPair
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d q e r c N : ℕ} {L Q R : (Frozen k)[X][X]}
    {U G : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
variable {E D : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
open QuadTaylor.Singular.Fine.Arrow.Origin
set_option maxHeartbeats 2800000
set_option maxRecDepth 25000
theorem surf_normal [Infinite k] (N:ℕ)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (ha : (polar k A).natDegree≤7)
    (hp : Q.natDegree=q)
    (hB : polar k B=C (F.map (Aster71.Plane.Cramer.incl k)*G)*fixedPlane k P₀)
    (hL : swing σ G (polar k A)=Q*L)
    (h₀ : Q≠0)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    L.natDegree≤7-q ∧ weighted (Q*L) N (altitude N (law A B)+G.natDegree) ∧
      ∀ i∈I,Koala29.Contact.Syl.ordinary (moved (Aster71.Plane.Cramer.incl k (site i)) (Aster71.Plane.Cramer.incl k (value i)) (Q*L)) (μ i) := by
  rw [←hL]
  refine ⟨?_,wedge_weight σ G (numerator_weight A B N),?_⟩
  · by_cases hl:L=0
    · simp [hl]
    have h : (swing σ G (polar k A)).natDegree≤7 := (natDegree_sub_le ..).trans (max_le
        ((natDegree_C_mul_le ..).trans (natDegree_map_le.trans ha))
        ((natDegree_C_mul_le ..).trans ha))
    rw [hL,natDegree_mul h₀ hl,hp] at h
    omega
  intro i hi
  by_cases h₁ : μ i=0
  · rw [h₁]
    exact ordinary_zero _
  have hx := (center_contact_pow (ht i hi)).2.2 (by omega)
  rw [hB,show μ i-1+2=μ i+1 by omega] at hx
  exact axis_moved (hσ _) (hσ _) (fixed_plane_map hσ _) (fixed_map hσ _) hx




theorem surf_main [Infinite k] [CharP k 2130706433] (N:ℕ)
    (hl₀:2≤q) (hu₀:q≤5)
    (hp : (fixedPlane k P₀).natDegree=5)
    (hsplit : fixedPlane k P₀=Q*R) (hqd : Q.natDegree=q)
    (ha : (polar k A).natDegree≤7) (hB : polar k B=C U*fixedPlane k P₀)
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hU : U≠0) (hH : 7*N≤ altitude N (law A B))
    (hw : weighted (polar k B) N (altitude N (law A B)-N))
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤7)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE : swing σ U (polar k A)=Q*E) (hD : swing τ U (polar k A)=Q*D)
    (he:E.natDegree=7-q) (hne : resultant E D (7-q) (7-q)≠0)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    surfBill q I μ (altitude N (law A B)) N := by
  have hpn := ne_zero_of_natDegree_gt (by omega:0<(fixedPlane k P₀).natDegree)
  have hrd : R.natDegree=5-q := by
    rw [hsplit] at hpn hp
    rw [natDegree_mul (left_ne_zero_of_mul hpn) (right_ne_zero_of_mul hpn),hqd] at hp
    omega
  have he₅ : ((5:ℕ):Frozen k)≠0 := small_degree Dp Dp
  have he₃ : (q:Frozen k)≠0 := small_degree (by omega) (by omega)
  obtain ⟨hf,hdr,_⟩ := simple_axis Dp hp he₅ hk
  have hks' : IsRelPrime Q Q.derivative := by
    rw [hsplit,mul_comm Q R] at hk
    exact relay_simple hk
  obtain ⟨hfq,hdq,_⟩ := simple_axis hl₀ hqd he₃ hks'
  have hfr : R.IsPrimitive := isPrimitive_of_dvd hf (by rw [hsplit];exact dvd_mul_left ..)
  rw [hsplit] at hdr
  obtain ⟨F,G,rfl,hg⟩ := extract_constants U hU
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i h => center_contact_pow (ht i h)
  rw [hB,hsplit] at hc hw
  have hu := scalar_places hU hi (fun i _ => hg _)
  rw [←natDegree_map (Aster71.Plane.Cramer.incl k) (p:=F)] at hu
  obtain ⟨L,hL,rfl⟩ := tile_trim hσ hfq hU hE
  obtain ⟨M,hM,rfl⟩ := tile_trim hτ hfq hU hD
  rw [resultant_C_mul_left,resultant_C_mul_right] at hne
  rw [natDegree_C_mul (left_ne_zero_of_mul hU)] at he
  obtain ⟨hl,hW,hM₁⟩ := surf_normal N hσ ha hqd hB hL hfq.ne_zero ht
  obtain ⟨hm,hZ,hM₂⟩ := surf_normal N hτ ha hqd hB hM hfq.ne_zero ht
  have hv : Flux.Wedge (Q*L) (Q*M) G := by
    intro i j
    rw [←hL,←hM,swing,swing]
    simp only [coeff_sub,coeff_C_mul]
    set «Y»:=(polar k A).map (mapRingHom σ)
    set «Z»:=(polar k A).map (mapRingHom τ)
    refine ⟨G*tilePair «Y» «Z» i j-(G.map σ)*tilePair (polar k A) «Z» i j-
      (G.map τ)*tilePair «Y» (polar k A) i j,?_⟩
    unfold tilePair
    ring

  exact surf_budget hl₀ hu₀ hqd hrd hfq hfr he₃ he₅ hU hw hH hW hZ he hm
    (right_ne_zero_of_mul (right_ne_zero_of_mul hne))
    ((hv.strip hfq (right_ne_zero_of_mul hU)).result hl) hdq hdr hi' hμ
    (fun i _=>hg _) hc hM₁ hM₂ hu

end
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d q e l r c N : ℕ} {P Q R : (Frozen k)[X][X]}
    {U G : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
variable {E D : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
open QuadTaylor.Singular.Fine.Arrow.Origin
set_option maxHeartbeats 2800000
set_option maxRecDepth 25000
theorem swell_main [Infinite k] [CharP k 2130706433] (N:ℕ)
    (hlo:1≤e) (hhi:e≤2) (hll:l+e≤3)
    (hp : (fixedPlane k P₀).natDegree=5)
    (hsplit : fixedPlane k P₀=Q*R) (hqd : Q.natDegree=4)
    (hp₀:P.natDegree=l) (hfp:P.IsPrimitive) (hrel:IsRelPrime (fixedPlane k P₀) P)
    (ha : (polar k A).natDegree≤7) (hB : polar k B=C U*fixedPlane k P₀)
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hU : U≠0) (hH : 7*N≤ altitude N (law A B))
    (hw : weighted (polar k B) N (altitude N (law A B)-N))
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤7)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE : swing σ U (polar k A)=Q*P*E) (hD : swing τ U (polar k A)=Q*P*D)
    (he:E.natDegree=e) (hd:D.natDegree≤e) (hne : resultant E D e e≠0)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    swellBill l e I μ (altitude N (law A B)) N := by
  have hrP := Koala29.Contact.resultant_ne_of_relPrime hfp.ne_zero hrel.symm hp.le
  rw [hp₀,hsplit] at hrP
  have hpn := ne_zero_of_natDegree_gt (by omega:0<(fixedPlane k P₀).natDegree)
  have hrd : R.natDegree=1 := by
    rw [hsplit] at hpn hp
    rw [natDegree_mul (left_ne_zero_of_mul hpn) (right_ne_zero_of_mul hpn),hqd] at hp
    omega
  have he₅ : ((5:ℕ):Frozen k)≠0 := small_degree Dp Dp
  have he₃ : ((4:ℕ):Frozen k)≠0 := small_degree (by omega) (by omega)
  obtain ⟨hf,hdr,_⟩ := simple_axis Dp hp he₅ hk
  have hks' : IsRelPrime Q Q.derivative := by
    rw [hsplit,mul_comm Q R] at hk
    exact relay_simple hk
  obtain ⟨hfq,hdq,_⟩ := simple_axis Dp hqd he₃ hks'
  have hfr : R.IsPrimitive := isPrimitive_of_dvd hf (by rw [hsplit];exact dvd_mul_left ..)
  have hfg:=hfq.mul hfp
  have hgpl:(Q*P).natDegree=4+l:=by rw [natDegree_mul hfq.ne_zero hfp.ne_zero,hqd,hp₀]
  obtain ⟨F,G,rfl,hg⟩ := extract_constants U hU
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i h => center_contact_pow (ht i h)
  rw [hB,hsplit] at hc hw
  have hu := scalar_places hU hi (fun i _ => hg _)
  rw [←natDegree_map (Aster71.Plane.Cramer.incl k) (p:=F)] at hu
  obtain ⟨L,hL,rfl⟩ := tile_trim hσ hfg hU hE
  obtain ⟨M,hM,rfl⟩ := tile_trim hτ hfg hU hD
  rw [resultant_C_mul_left,resultant_C_mul_right] at hne
  rw [natDegree_C_mul (left_ne_zero_of_mul hU)] at he hd
  obtain ⟨hl,hW,hM₁⟩ := surf_normal N hσ ha hgpl hB hL hfg.ne_zero ht
  obtain ⟨hm,hZ,hM₂⟩ := surf_normal N hτ ha hgpl hB hM hfg.ne_zero ht
  have hv : Flux.Wedge (Q*P*L) (Q*P*M) G := by
    intro i j
    rw [←hL,←hM,swing,swing]
    simp only [coeff_sub,coeff_C_mul]
    set «Y»:=(polar k A).map (mapRingHom σ)
    set «Z»:=(polar k A).map (mapRingHom τ)
    refine ⟨G*tilePair «Y» «Z» i j-(G.map σ)*tilePair (polar k A) «Z» i j-
      (G.map τ)*tilePair «Y» (polar k A) i j,?_⟩
    unfold tilePair
    ring

  exact swell_budget hlo hhi hll hqd hrd hp₀ hfq hfr hfp he₃ hU hw hH hW hZ he hd
    (right_ne_zero_of_mul (right_ne_zero_of_mul hne))
    ((hv.strip hfg (right_ne_zero_of_mul hU)).result he.le) hdq hrP hi' hμ
    (fun i _=>hg _) hc hM₁ hM₂ hu

end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens
set_option backward.isDefEq.respectTransparency true
open Finset Tensor
variable {κ : Type} {I : Finset κ} {μ : κ → ℕ} {H q : ℕ}
set_option maxHeartbeats 2300000
set_option maxRecDepth 25000
private theorem swell01_item (u:ℕ) (hu:u≤7) :
    fee 7 520 255 20814 192 u≤37136657796162+985061538785*swellFee 0 1 u := by
  interval_cases u <;> decide +kernel

private theorem swell01_price (hw:Window I μ (fun _=>192) H 7 520 255 20814 (192*178305))
    (hi:I.card≤262144) (hl:7*132162≤H) (hm:∀i∈I,μ i≤7) (hb:swellBill 0 1 I μ H 132162) : False := by
  change H*28722658114800+973685271063542684400+26733855229515648000≤1013804892018627072000+
    ∑i∈I,fee 7 520 255 20814 192 (μ i) at hw
  have hh:=sum_le_sum (s:=I) fun i h=>swell01_item (μ i) (hm i h)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh
  unfold swellBill at hb
  norm_num [swellCap,swellMax] at hb
  omega

private theorem swell02_item (u:ℕ) (hu:u≤7) :
    fee 7 520 255 20814 192 u≤39349818750087+962967186389*swellFee 0 2 u := by
  interval_cases u <;> decide +kernel

private theorem swell02_price (hw:Window I μ (fun _=>192) H 7 520 255 20814 (192*178305))
    (hi:I.card≤262144) (hl:7*132162≤H) (hm:∀i∈I,μ i≤7) (hb:swellBill 0 2 I μ H 132162) : False := by
  change H*28722658114800+973685271063542684400+26733855229515648000≤1013804892018627072000+
    ∑i∈I,fee 7 520 255 20814 192 (μ i) at hw
  have hh:=sum_le_sum (s:=I) fun i h=>swell02_item (μ i) (hm i h)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh
  unfold swellBill at hb
  norm_num [swellCap,swellMax] at hb
  omega

private theorem swell11_item (u:ℕ) (hu:u≤7) :
    fee 7 520 255 20814 192 u≤39942413941711+370371994765*swellFee 1 1 u := by
  interval_cases u <;> decide +kernel

private theorem swell11_price (hw:Window I μ (fun _=>192) H 7 520 255 20814 (192*178305))
    (hi:I.card≤262144) (hl:7*132162≤H) (hm:∀i∈I,μ i≤7) (hb:swellBill 1 1 I μ H 132162) : False := by
  change H*28722658114800+973685271063542684400+26733855229515648000≤1013804892018627072000+
    ∑i∈I,fee 7 520 255 20814 192 (μ i) at hw
  have hh:=sum_le_sum (s:=I) fun i h=>swell11_item (μ i) (hm i h)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh
  unfold swellBill at hb
  norm_num [swellCap,swellMax] at hb
  omega

private theorem swell12_item (u:ℕ) (hu:u≤7) :
    fee 7 520 255 20814 192 u≤39463109007294+283225643056*swellFee 1 2 u := by
  interval_cases u <;> decide +kernel

private theorem swell12_price (hw:Window I μ (fun _=>192) H 7 520 255 20814 (192*178305))
    (hi:I.card≤262144) (hl:7*132162≤H) (hm:∀i∈I,μ i≤7) (hb:swellBill 1 2 I μ H 132162) : False := by
  change H*28722658114800+973685271063542684400+26733855229515648000≤1013804892018627072000+
    ∑i∈I,fee 7 520 255 20814 192 (μ i) at hw
  have hh:=sum_le_sum (s:=I) fun i h=>swell12_item (μ i) (hm i h)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh
  unfold swellBill at hb
  norm_num [swellCap,swellMax] at hb
  omega

private theorem swell21_item (u:ℕ) (hu:u≤7) :
    fee 7 520 255 20814 192 u≤38707840625830+802472655324*swellFee 2 1 u := by
  interval_cases u <;> decide +kernel

private theorem swell21_price (hw:Window I μ (fun _=>192) H 7 520 255 20814 (192*178305))
    (hi:I.card≤262144) (hl:7*132162≤H) (hm:∀i∈I,μ i≤7) (hb:swellBill 2 1 I μ H 132162) : False := by
  change H*28722658114800+973685271063542684400+26733855229515648000≤1013804892018627072000+
    ∑i∈I,fee 7 520 255 20814 192 (μ i) at hw
  have hh:=sum_le_sum (s:=I) fun i h=>swell21_item (μ i) (hm i h)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh
  unfold swellBill at hb
  norm_num [swellCap,swellMax] at hb
  omega

theorem swell_price {l e:ℕ} (hlo:1≤e) (hhi:e≤2) (hll:l+e≤3)
    (hw:Window I μ (fun _=>192) H 7 520 255 20814 (192*178305))
    (hi:I.card≤262144) (hl:7*132162≤H) (hm:∀i∈I,μ i≤7) (hb:swellBill l e I μ H 132162) : False := by
  have hh:l≤2:=by omega
  interval_cases l <;> interval_cases e
  · exact swell01_price hw hi hl hm hb
  · exact swell02_price hw hi hl hm hb
  · exact swell11_price hw hi hl hm hb
  · exact swell12_price hw hi hl hm hb
  · exact swell21_price hw hi hl hm hb
  omega

end Aster71.Plane.Cramer.Lens
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
section
open Polynomial Finset
section
open scoped Classical
variable {k : Type} [Field k] {P H : k[X][X]} {Q E : (Frozen k)[X][X]}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem fixed_split (hp:(fixedPlane k P).IsPrimitive) (hq:Q∣fixedPlane k P)
    (hr:IsRelPrime (fixedPlane k P) E)
    (hh:fixedPlane k H≠0) (hw:InPencil (Q*E) (fixedPlane k H)) :
    ∃ Q₀ R₀ L₀:k[X][X],P=Q₀*R₀ ∧ H=Q₀*L₀ ∧ (fixedPlane k Q₀).natDegree=Q.natDegree ∧
      IsRelPrime (fixedPlane k P) (fixedPlane k L₀) := by
  have hp₀ : P≠0 := by
    intro h
    apply hp.ne_zero
    rw [h,fixedPlane,Polynomial.map_zero]
  have hf : Q.IsPrimitive := fun g hg => hp _ (hg.trans hq)
  obtain ⟨a,ha,b,hb⟩ := hw
  have h₀ : C b*(Q*E)≠0 := by rw [←hb];exact mul_ne_zero (C_ne_zero.mpr ha) hh
  have h₁ : Q∣fixedPlane k H := (prim_relConst hf ha).dvd_of_dvd_mul_left
    (by rw [hb];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨«X»,«Y»,«Z»,hm,hn,h₃⟩ := root_gcd hp₀ H
  have h₄ := fixed_excision hp₀ hm hn h₃ hf hq h₁
  have hd : fixedPlane k «X»∣fixedPlane k P := by rw [hm,fixed_prod];exact dvd_mul_right ..
  have hv : fixedPlane k H∣C b*(Q*E) := by rw [←hb];exact dvd_mul_left (fixedPlane k H) (C a)
  have h₅ := (prim_relConst hp (C_ne_zero.mp (left_ne_zero_of_mul h₀))).mul_right hr
  rw [hn,fixed_prod,mul_left_comm] at hv
  have h₆ : fixedPlane k «X»∣Q := (h₅.of_dvd_left hd).dvd_of_dvd_mul_right
    ((dvd_mul_right ..).trans hv)
  have hx := ne_zero_of_dvd_ne_zero hp.ne_zero hd
  refine ⟨«X»,«Y»,«Z»,hm,hn,le_antisymm (natDegree_le_of_dvd h₆ hf.ne_zero)
    (natDegree_le_of_dvd h₄ hx),?_⟩
  have h₇ : fixedPlane k «X»*fixedPlane k «Z»∣fixedPlane k «X»*(C b*E) :=
    hv.trans (mul_dvd_mul_right h₄ (C b*E))
  exact h₅.of_dvd_right ((mul_dvd_mul_iff_left hx).mp h₇)

end
section
open QuadTaylor.Singular.Fine.Arrow QuadTaylor.Singular.Fine.Arrow.Origin
open scoped Classical
section
variable {k K : Type} [Field k] [Field K] {A B : MvPolynomial (Fin 4) k} {e:ℕ}
    {Q L : (Frozen k)[X][X]} {U:(Frozen k)[X]} {P₀:k[X][X]}
set_option maxHeartbeats 2200000
set_option maxRecDepth 23000
private theorem split_identity {A W H : (Polynomial K)[X]} {q p u:(Polynomial K)} {i:ℕ}
    (h : C (H.coeff i)*(C (u*p)*W-C q*A)=
      C ((C (u*p)*W-C q*A).coeff i)*H) :
    C (q*H.coeff i)*A=C u*(C (H.coeff i*p)*W)+
      C (-(C (u*p)*W-C q*A).coeff i)*H := by
  rw [map_neg]
  simp only [map_mul] at h ⊢
  linear_combination -h

theorem split_pencil
    (hA : MvPolynomial.degreeOf 2 A≤1 ∧ MvPolynomial.degreeOf 3 A≤1)
    (hb : MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (hp:(fixedPlane k P₀).natDegree=e) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀) (hu:U≠0)
    (hn : angular k A B e≠0)
    (hq : Q∣fixedPlane k P₀) (hr:IsRelPrime (fixedPlane k P₀) L)
    (ha : ∀s t:k,InPencil (Q*L)
      (panel e (polar k A) (polar k B) (panePair A s t) (panePair B s t))) :
    ∃ (D:k[X]) (F Q₀ R₀ L₀:k[X][X]) (M:(Frozen k)[X]),
      D≠0 ∧ M≠0 ∧ L₀≠0 ∧ P₀=Q₀*R₀ ∧ (fixedPlane k Q₀).natDegree=Q.natDegree ∧
      IsRelPrime (fixedPlane k P₀) (fixedPlane k L₀) ∧
      C (D.map (Aster71.Plane.Cramer.incl k))*polar k A=C U*fixedPlane k F+C M*(fixedPlane k Q₀*fixedPlane k L₀) := by
  have hp₀ : (fixedPlane k P₀).coeff e≠0 := by
    rw [←hp,←leadingCoeff];exact leadingCoeff_ne_zero.mpr hf.ne_zero
  have hg : (polar k B).coeff e≠0 := by rw [hB,coeff_C_mul];exact mul_ne_zero hu hp₀
  obtain ⟨P,H,q,i,hq',hi,hn₀,h₁,h₂⟩ := pane_choose hA hb hg hn ha
  have hH : fixedPlane k H≠0 := by intro h;rw [h,coeff_zero] at hi;contradiction
  obtain ⟨Q₀,R₀,L₀,hs,ht,he,hm⟩ := fixed_split hf hq hr hH h₂
  have hpair := h₁.pair h₂ i
  let F := C ((polar k B).coeff e)*fixedPlane k P-C (q.map (Aster71.Plane.Cramer.incl k))*polar k A
  have h₅ : F.coeff i≠0 := by
    have h' : C (F.coeff i)*fixedPlane k H≠0 := by rw [←hpair];exact mul_ne_zero (C_ne_zero.mpr hi) hn₀
    exact C_ne_zero.mp (left_ne_zero_of_mul h')
  refine ⟨q*H.coeff i,C (H.coeff i*P₀.coeff e)*P,Q₀,R₀,L₀,-F.coeff i,
    ?_,neg_ne_zero.mpr h₅,?_,hs,he,hm,?_⟩
  · have hq₀ : q≠0 := by intro h;rw [h,Polynomial.map_zero] at hq';contradiction
    have hi' : H.coeff i≠0 := by intro h;rw [fixedPlane,coeff_map,h,map_zero] at hi;contradiction
    exact mul_ne_zero hq₀ hi'
  · intro h
    rw [ht,h,mul_zero,fixedPlane,Polynomial.map_zero] at hH
    contradiction
  have hh := show C ((fixedPlane k H).coeff i)*F=C (F.coeff i)*fixedPlane k H from hpair
  unfold F at hh ⊢
  rw [hB,coeff_C_mul] at hh ⊢
  have hv := split_identity hh
  rw [←fixed_prod,←ht]
  simp only [fixedPlane,coeff_map,Polynomial.map_mul,map_C,_root_.map_mul] at hv ⊢
  exact hv

end
section
variable {k : Type} [Field k] {A B : MvPolynomial (Fin 4) k} {e:ℕ}
    {Q L J : (Frozen k)[X][X]} {U:(Frozen k)[X]} {P₀:k[X][X]}
set_option maxHeartbeats 2100000
set_option maxRecDepth 23000
def UniformAxis (J : (Frozen k)[X][X]) (U:(Frozen k)[X]) (A:MvPolynomial (Fin 4) k) :=
  ∀ σ : Frozen k→+*Frozen k,(∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) →
    InPencil J (swing σ U (polar k A))

theorem uniform_panel {σ:Frozen k→+*Frozen k} {A' B':MvPolynomial (Fin 4) k}
    (hB:polar k B=C U*fixedPlane k P₀) (hh:UniformAxis J U A) (e:ℕ)
    (hσ : ∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (ha:(polar k A).map (mapRingHom σ)=polar k A')
    (hb:(polar k B).map (mapRingHom σ)=polar k B') :
    InPencil J (panel e (polar k A) (polar k B) (polar k A') (polar k B')) := by
  rw [panel_map hσ hB ha hb]
  exact (hh σ hσ).scale _

theorem pane_split_line
    (hA : MvPolynomial.degreeOf 2 A≤1 ∧ MvPolynomial.degreeOf 3 A≤1)
    (hb : MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (hp:(fixedPlane k P₀).natDegree=e) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀) (hu:U≠0)
    (hn : angular k A B e≠0)
    (hq : Q∣fixedPlane k P₀) (hr:IsRelPrime (fixedPlane k P₀) L)
    (hh : UniformAxis (Q*L) U A) :
    ∃ (D:k[X]) (F Q₀ R₀ L₀:k[X][X]) (M:(Frozen k)[X]),
      D≠0 ∧ M≠0 ∧ L₀≠0 ∧ P₀=Q₀*R₀ ∧ (fixedPlane k Q₀).natDegree=Q.natDegree ∧
      IsRelPrime (fixedPlane k P₀) (fixedPlane k L₀) ∧
      C (D.map (Aster71.Plane.Cramer.incl k))*polar k A=C U*fixedPlane k F+C M*(fixedPlane k Q₀*fixedPlane k L₀) := by
  obtain ⟨σ,hσ,hm⟩ := nudge_lift k
  obtain ⟨τ,hτ,ho⟩ := nudgeT_lift k
  apply split_pencil hA hb hp hf hB hu hn hq hr
  intro s t
  rw [panePair,panePair,pane_shift _ _ hA,pane_shift _ _ hb,panel_span]
  apply InPencil.span
  · rw [panel,sub_self]
    exact InPencil.zero _
  · exact uniform_panel hB hh e hσ (hm A) (hm B)
  · exact uniform_panel hB hh e hτ (ho A) (ho B)
  have hmove (P:MvPolynomial (Fin 4) k) :
      (polar k P).map (mapRingHom (τ.comp σ))=polar k (nudgeT k (nudge k P)) := by
    rw [←mapRingHom_comp,←Polynomial.map_map,hm,ho]
  exact uniform_panel hB hh e
    (fun x=>by simp only [RingHom.comp_apply,hσ,hτ]) (hmove A) (hmove B)

end
section
variable {k : Type} [Field k] {A B : MvPolynomial (Fin 4) k} {e:ℕ}
    {Q L J : (Frozen k)[X][X]} {U:(Frozen k)[X]} {P₀:k[X][X]}
    {σ τ: Frozen k→+*Frozen k}
set_option maxHeartbeats 2300000
set_option maxRecDepth 24000
theorem large_capture {K:Type} [Field K] {P Q W:(Polynomial K)[X]}
    (hn:P≠0) (hi:Irreducible Q) (hq:Q∣P) (hw:W∣P)
    (hh:P.natDegree<W.natDegree+Q.natDegree) : Q∣W := by
  obtain ⟨R,rfl⟩ := hw
  rcases hi.prime.dvd_or_dvd hq with h|h
  · exact h
  have hr:=right_ne_zero_of_mul hn
  have hv:=natDegree_le_of_dvd h hr
  rw [natDegree_mul (left_ne_zero_of_mul hn) hr] at hh
  omega

theorem branch_grab (hf:(fixedPlane k P₀).IsPrimitive) (hi:Irreducible Q)
    (hq:Q∣fixedPlane k P₀) (hw:J∣fixedPlane k P₀)
    (hh:(fixedPlane k P₀).natDegree<J.natDegree+Q.natDegree)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) : Q∣J.map (mapRingHom σ) := by
  have hm := Polynomial.map_dvd (mapRingHom σ) hw
  rw [fixed_plane_map hσ] at hm
  apply large_capture hf.ne_zero hi hq hm
  rwa [natDegree_map_eq_of_injective
    (show Function.Injective (mapRingHom σ) from Polynomial.map_injective _ σ.injective)]

theorem branch_join (hτ : ∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hu:U≠0)
    (hf:(fixedPlane k P₀).IsPrimitive) (hi:Irreducible Q)
    (hq:Q∣fixedPlane k P₀)
    (hh:(fixedPlane k P₀).natDegree<Q.natDegree+Q.natDegree)
    (hs:Q∣swing σ U L) (ht:Q∣swing τ U L) :
    Q∣swing (τ.comp σ) U L := by
  have hq' : Q.IsPrimitive := fun g hg=>hf _ (hg.trans hq)
  have h₀ := (branch_grab hf hi hq hq hh hτ).trans (Polynomial.map_dvd (mapRingHom τ) hs)
  apply (prim_relConst hq' (Polynomial.map_ne_zero (f:=τ) hu)).dvd_of_dvd_mul_left
  rw [swing_join]
  exact dvd_add (dvd_mul_of_dvd_right h₀ _) (dvd_mul_of_dvd_right ht _)

theorem branch_polar (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (A:MvPolynomial (Fin 4) k) :
    (polar k A).map (mapRingHom σ) = planeAt (Aster71.Plane.Cramer.incl k) (σ (atS k)) (σ (atT k)) A := by
  suffices (mapRingHom (mapRingHom σ)).comp (polar k)=
      planeAt (Aster71.Plane.Cramer.incl k) (σ (atS k)) (σ (atT k)) from DFunLike.congr_fun this A
  refine MvPolynomial.ringHom_ext (fun a=>?_) (fun i=>?_)
  · simp [planeAt,polar,hσ]
  fin_cases i <;> simp [planeAt,polar,atS,atT]

theorem branch_shift (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hA : MvPolynomial.degreeOf 2 A≤1 ∧ MvPolynomial.degreeOf 3 A≤1) :
    (polar k A).map (mapRingHom σ) = spanQuad (σ (atS k)-atS k) (σ (atT k)-atT k)
      (polar k A) (polar k (nudge k A)) (polar k (nudgeT k A)) (polar k (nudgeT k (nudge k A))) := by
  rw [branch_polar hσ,span_plane (Aster71.Plane.Cramer.incl k) (atS k) (atT k) _ _ hA]
  change _=spanQuad _ _ _ (planeAt (Aster71.Plane.Cramer.incl k) (atS k) (atT k) (nudge k A))
    (planeAt (Aster71.Plane.Cramer.incl k) (atS k) (atT k) (nudgeT k A))
    (planeAt (Aster71.Plane.Cramer.incl k) (atS k) (atT k) (nudgeT k (nudge k A)))
  rw [pane_s,pane_t,pane_t,pane_s]
  rfl

end
section
variable {k : Type} [Field k] {A B : MvPolynomial (Fin 4) k} {e:ℕ}
    {Q : (Frozen k)[X][X]} {U:(Frozen k)[X]} {P₀:k[X][X]}
    {σ τ: Frozen k→+*Frozen k}
set_option maxHeartbeats 1900000
set_option maxRecDepth 22500
theorem panel_pull (hσ : ∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hB:polar k B=C U*fixedPlane k P₀) (A:MvPolynomial (Fin 4) k) (e:ℕ) :
    panel e (polar k A) (polar k B) ((polar k A).map (mapRingHom σ))
      ((polar k B).map (mapRingHom σ))=
      C ((fixedPlane k P₀).coeff e)*swing σ U (polar k A) := by
  rw [panel,hB,Polynomial.map_mul,map_C,fixed_plane_map hσ,coeff_C_mul,coeff_C_mul,
    swing,map_mul,map_mul]
  change C U * C ((fixedPlane k P₀).coeff e) * _ - C (U.map σ)*C ((fixedPlane k P₀).coeff e)*_ = _
  ring

theorem branch_spread
    (hA : MvPolynomial.degreeOf 2 A≤1 ∧ MvPolynomial.degreeOf 3 A≤1)
    (hb : MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (hp:(fixedPlane k P₀).natDegree=e) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀) (hu:U≠0)
    (hi:Irreducible Q) (hq:Q∣fixedPlane k P₀) (hh:e<Q.natDegree+Q.natDegree)
    (hs:Q∣angular k A B e) (ht:Q∣angularT k A B e)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) :
    Q∣swing σ U (polar k A) := by
  obtain ⟨ρ,hρ,hm⟩ := nudge_lift k
  obtain ⟨τ,hτ,ho⟩ := nudgeT_lift k
  have hp₀ : (fixedPlane k P₀).coeff e≠0 := by
    rw [←hp,←leadingCoeff];exact leadingCoeff_ne_zero.mpr hf.ne_zero
  have hq' : Q.IsPrimitive := fun g hg=>hf _ (hg.trans hq)
  have hrel:=prim_relConst hq' hp₀
  have h₀ : angular k A B e=C ((fixedPlane k P₀).coeff e)*swing ρ U (polar k A) :=
    panel_map hρ hB (hm A) (hm B) e
  have h₁ : angularT k A B e=C ((fixedPlane k P₀).coeff e)*swing τ U (polar k A) :=
    panel_map hτ hB (ho A) (ho B) e
  have hmove (P:MvPolynomial (Fin 4) k) :
      (polar k P).map (mapRingHom (τ.comp ρ))=polar k (nudgeT k (nudge k P)) := by
    rw [←mapRingHom_comp,←Polynomial.map_map,hm,ho]
  have h₂ : Q∣panel e (polar k A) (polar k B) (polar k (nudgeT k (nudge k A)))
      (polar k (nudgeT k (nudge k B))) := by
    rw [panel_map (fun x=>by simp only [RingHom.comp_apply,hρ,hτ]) hB (hmove A) (hmove B)]
    rw [h₀] at hs
    rw [h₁] at ht
    have h₃ := branch_join hτ hu hf hi hq (hp.symm ▸ hh) (hrel.dvd_of_dvd_mul_left hs) (hrel.dvd_of_dvd_mul_left ht)
    obtain ⟨W,hW⟩ := h₃
    rw [hW]
    exact ⟨C ((fixedPlane k P₀).coeff e)*W,mul_left_comm (C ((fixedPlane k P₀).coeff e) : (Frozen k)[X][X]) Q W⟩
  apply hrel.dvd_of_dvd_mul_left
  rw [←panel_pull hσ hB,branch_shift hσ hA,branch_shift hσ hb,panel_span,spanQuad]
  have hz : Q∣panel e (polar k A) (polar k B) (polar k A) (polar k B) :=
    by rw [panel,sub_self];exact dvd_zero _
  exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right hz _)
    (dvd_mul_of_dvd_right hs _)) (dvd_mul_of_dvd_right ht _)) (dvd_mul_of_dvd_right h₂ _)

end
end
section
open scoped Classical
section
variable {K:Type} [Field K] {R E D:(Polynomial K)[X]}
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000
def tipZero (R E:(Polynomial K)[X]) :=
  (R.coeff 2)^2*E.coeff 0-R.coeff 0*(R.coeff 2*E.coeff 2-R.coeff 1*E.coeff 3)

def tipOne (R E:(Polynomial K)[X]) :=
  (R.coeff 2)^2*E.coeff 1-R.coeff 1*(R.coeff 2*E.coeff 2-R.coeff 1*E.coeff 3)-
    R.coeff 0*R.coeff 2*E.coeff 3

def tipRest (R E:(Polynomial K)[X]) := C (tipZero R E)+C (tipOne R E)*«X»

theorem tip_bound (R E:(Polynomial K)[X]) : (tipRest R E).natDegree≤1 :=
  (natDegree_add_le ..).trans (max_le (by rw [natDegree_C];decide) ((natDegree_C_mul_le ..).trans (by simp)))

theorem tip_formula (hr:R.natDegree=2) (he:E.natDegree≤3) :
    C (R.coeff 2^2)*E=R*paneLine 2 R E+tipRest R E := by
  have h₀ : R=C (R.coeff 0)+C (R.coeff 1)*«X»+C (R.coeff 2)*«X»^2 := by
    conv_lhs=> rw [as_sum_range_C_mul_X_pow' R (show R.natDegree<3 by omega)]
    simp [sum_range_succ]
  have h₁ : E=C (E.coeff 0)+C (E.coeff 1)*«X»+C (E.coeff 2)*«X»^2+C (E.coeff 3)*«X»^3 := by
    conv_lhs=> rw [as_sum_range_C_mul_X_pow' E (show E.natDegree<4 by omega)]
    simp [sum_range_succ]
  conv_lhs=>rhs;rw [h₁]
  conv_rhs=>lhs;lhs;rw [h₀]
  simp only [paneLine,tipRest,tipZero,tipOne,map_sub,map_mul,map_pow,show (2:ℕ)-1=1 by rfl,
    show (2:ℕ)+1=3 by rfl]
  ring

theorem tip_nonzero (hr:R.natDegree=2) (hf:R.IsPrimitive) (he:E.natDegree≤3)
    (hp:IsRelPrime R E) : tipRest R E≠0 := by
  have hn : R.coeff 2 ≠ 0 := by rw [←hr,←leadingCoeff];exact leadingCoeff_ne_zero.mpr hf.ne_zero
  intro hz
  have h:=tip_formula hr he
  rw [hz,add_zero] at h
  have hh:=((prim_relConst hf (pow_ne_zero 2 hn)).mul_right hp).isUnit_of_dvd
    (by rw [h];exact dvd_mul_right ..)
  have := natDegree_eq_zero_of_isUnit hh
  omega

theorem tip_tile (R E D:(Polynomial K)[X]) :
    fanCross (tipRest R E) (tipRest R D)= -((R.coeff 2)^2*tile R E D) := by
  simp [fanCross,tipRest,coeff_mul_X,coeff_C]
  unfold tipOne tipZero tile tileItem tilePair
  ring

end
section
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000
theorem tip_depend (hr:R.natDegree=2) (hf:R.IsPrimitive)
    (he:E.natDegree≤3) (hd:D.natDegree≤3)
    (hp:IsRelPrime R E) (ht:tile R E D=0) :
    ∃ a b:(Polynomial K),a≠0 ∧ ∃ L:(Polynomial K)[X], C a*D-C b*E=R*L := by
  have ht' : fanCross (tipRest R E) (tipRest R D)=0 := by rw [tip_tile,ht,mul_zero,neg_zero]
  have hh:=fan_pencil (tip_bound R E) (tip_bound R D) (tip_nonzero hr hf he hp) ht' 1
  rw [one_mul,one_mul] at hh
  obtain ⟨a,ha,b,hb⟩ := hh
  have hc : R.coeff 2 ≠ 0 := by rw [←hr,←leadingCoeff];exact leadingCoeff_ne_zero.mpr hf.ne_zero
  refine ⟨a*R.coeff 2^2,b*R.coeff 2^2,mul_ne_zero ha (pow_ne_zero 2 hc),
    C a*paneLine 2 R D-C b*paneLine 2 R E,?_⟩
  rw [map_mul,map_mul,mul_assoc,mul_assoc (C b),tip_formula hr hd,tip_formula hr he,
    mul_add,mul_add,hb]
  ring

theorem tip_common (hr:R.natDegree=2) (hf:R.IsPrimitive)
    (he:E.natDegree≤3) (hd:D.natDegree≤3)
    (hp:IsRelPrime R E) (ht:tile R E D=0)
    (hx:¬InPencil E D) :
    ∃ L:(Polynomial K)[X], L≠0 ∧ L.natDegree≤1 ∧
      (E.natDegree=3 ∨ D.natDegree=3 ∨ L.natDegree=0) ∧
      (E.natDegree≥2 ∨ D.natDegree≥2) ∧
      ∀T:(Polynomial K)[X],T∣E→T∣D→T∣L := by
  obtain ⟨a,b,ha,L,hL⟩ := tip_depend hr hf he hd hp ht
  have hn : L≠0 := by
    intro hz
    rw [hz,mul_zero] at hL
    exact hx ⟨a,ha,b,sub_eq_zero.mp hL⟩
  have h : R.natDegree+L.natDegree ≤ max D.natDegree E.natDegree := by
    rw [←natDegree_mul hf.ne_zero hn,←hL]
    exact (natDegree_sub_le ..).trans (max_le_max (natDegree_C_mul_le ..) (natDegree_C_mul_le ..))
  refine ⟨L,hn,by omega,by omega,by omega,?_⟩
  intro T h₁ h₂
  apply (hp.symm.of_dvd_left h₁).dvd_of_dvd_mul_left
  rw [←hL]
  exact dvd_sub (dvd_mul_of_dvd_right h₂ _) (dvd_mul_of_dvd_right h₁ _)

end
end
section
variable {K:Type} [Field K] {R E D Q J L:(Polynomial K)[X]} {δ:ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000
theorem tip_result (he:E=J*Q) (hd:D=J*L) (hp:IsRelPrime Q L)
    (hne:E.natDegree=δ) (hnl:D.natDegree≤δ) (hδ:0<δ) (hj:J.natDegree=0) :
    resultant E D δ δ ≠ 0 := by
  have hh := ne_zero_of_natDegree_gt (show 0<E.natDegree by omega)
  rw [he] at hh
  have hJ := left_ne_zero_of_mul hh
  have hQ := right_ne_zero_of_mul hh
  have hq : Q.natDegree=δ := by rw [he,natDegree_mul hJ hQ] at hne; omega
  have hl : L.natDegree≤δ := by
    by_cases hz:L=0
    · simp [hz]
    rw [hd,natDegree_mul hJ hz] at hnl
    omega
  have hr := Koala29.Contact.resultant_ne_of_relPrime hQ hp hl
  rw [hq] at hr
  rw [he,hd,eq_C_of_natDegree_eq_zero hj,resultant_C_mul_left,resultant_C_mul_right]
  have hc : J.coeff 0≠0 := by
    intro h
    apply hJ
    exact (eq_C_of_natDegree_eq_zero hj).trans (by rw [h,map_zero])
  exact mul_ne_zero (pow_ne_zero _ hc) (mul_ne_zero (pow_ne_zero _ hc) hr)

def brokenPair (E D:(Polynomial K)[X]) :=
  ((E.natDegree=3 → resultant E D 3 3=0) ∧ (D.natDegree=3 → resultant D E 3 3=0)) ∧
  ((E.natDegree=2 → D.natDegree≤2 → resultant E D 2 2=0) ∧
    (D.natDegree=2 → E.natDegree≤2 → resultant D E 2 2=0))

theorem tip_linear (hr:R.natDegree=2) (hf:R.IsPrimitive)
    (he:E.natDegree≤3) (hd:D.natDegree≤3)
    (hp:IsRelPrime R E) (ht:tile R E D=0)
    (hx:¬InPencil E D) (hb:brokenPair E D) :
    ∃ T V W:(Polynomial K)[X], T.IsPrimitive ∧ T.natDegree=1 ∧ E=T*V ∧ D=T*W ∧
      IsRelPrime R T ∧ V.natDegree≤2 ∧ W.natDegree≤2 ∧
      ((V.natDegree=2 ∧ resultant V W 2 2≠0) ∨
       (W.natDegree=2 ∧ resultant W V 2 2≠0)) := by
  obtain ⟨L,hL,hl,h₀,h₁,ht'⟩:=tip_common hr hf he hd hp ht hx
  have hen:E≠0 := by
    intro hz
    have hh:=hp.isUnit_of_dvd (show R∣E by rw [hz];exact dvd_zero _)
    have :=natDegree_eq_zero_of_isUnit hh
    omega
  have hdn:D≠0 := by intro hz;rw [hz] at hx;exact hx (InPencil.zero _)
  obtain ⟨J,V,W,hv,hw,hp'⟩:=root_gcd hen D
  have hj:=natDegree_le_of_dvd (ht' J ⟨V,hv⟩ ⟨W,hw⟩) hL
  have hj' : J.natDegree=1 := by
    by_contra! hneq
    have hh:J.natDegree=0:=by omega
    rcases (by omega:E.natDegree=3 ∨ D.natDegree=3 ∨
      E.natDegree=2 ∧ D.natDegree≤2 ∨ D.natDegree=2 ∧ E.natDegree≤2) with h|h|h|h
    · exact tip_result hv hw hp' h hd Dp hh (hb.1.1 h)
    · exact tip_result hw hv hp'.symm h he Dp hh (hb.1.2 h)
    · exact tip_result hv hw hp' h.1 h.2 Dp hh (hb.2.1 h.1 h.2)
    exact tip_result hw hv hp'.symm h.1 h.2 Dp hh (hb.2.2 h.1 h.2)
  have hpair : E.natDegree=3 ∨ D.natDegree=3 := by omega
  rw [J.eq_C_content_mul_primPart,mul_comm (C J.content),mul_assoc] at hv hw
  have ht₀:J.primPart.natDegree=1 := by rw [natDegree_primPart,hj']
  have h₃:=hen
  have h₄:=hdn
  rw [hv] at h₃
  rw [hw] at h₄
  have hv' := natDegree_mul (left_ne_zero_of_mul h₃) (right_ne_zero_of_mul h₃)
  have hw' := natDegree_mul (left_ne_zero_of_mul h₄) (right_ne_zero_of_mul h₄)
  rw [←hv] at hv'
  rw [←hw] at hw'
  refine ⟨J.primPart,_,_,J.isPrimitive_primPart,ht₀,hv,hw,hp.of_dvd_right ⟨_,hv⟩,
    by omega,by omega,?_⟩
  rcases hpair with h|h
  · left
    exact ⟨by omega,tip_result (J:=C J.content) rfl rfl hp' (by omega) (by omega)
      Dp (natDegree_C _)⟩
  right
  exact ⟨by omega,tip_result (J:=C J.content) rfl rfl hp'.symm (by omega) (by omega)
    Dp (natDegree_C _)⟩

end
end
end
section
open Polynomial Finset Koala29.Contact.Syl
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 25000
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] {L Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q e l j u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}


open scoped Classical
theorem swell_pencil_coeff (h:E.natDegree=0) (hd:D.natDegree=0) (he:E≠0) (Q:(Polynomial K)[X]):
    InPencil (Q*E) (Q*D):=by
  have hx:=eq_C_of_natDegree_eq_zero h
  have hy:=eq_C_of_natDegree_eq_zero hd
  have hz:E.coeff 0≠0:=by
    intro ha
    exact he (hx.trans (by rw [ha,map_zero]))
  exact ⟨_,hz,D.coeff 0,by rw [←hx,←hy];ring⟩

theorem swell_cut (he:E≠0) (hn:¬InPencil E D) (h₁:E.natDegree≤q) (h₂:D.natDegree≤q):
    ∃ (L V W:(Polynomial K)[X]) (m:ℕ), L.IsPrimitive ∧ E=L*V ∧ D=L*W ∧
      1≤ m ∧ L.natDegree+m≤q ∧
      (V.natDegree=m ∧ W.natDegree≤ m ∧ resultant V W m m≠0 ∨
       W.natDegree=m ∧ V.natDegree≤ m ∧ resultant W V m m≠0) := by
  have hd:D≠0:=by intro hz;rw [hz] at hn;exact hn (InPencil.zero _)
  obtain ⟨J,V,W,hv,hw,hp⟩:=root_gcd he D
  rw [J.eq_C_content_mul_primPart,mul_comm (C J.content),mul_assoc] at hv hw
  let L:=J.primPart
  let P:=C J.content*V
  let R:=C J.content*W
  change E=L*P at hv
  change D=L*R at hw
  rw [hv] at he h₁ hn
  rw [hw] at hd h₂ hn
  rw [natDegree_mul (left_ne_zero_of_mul he) (right_ne_zero_of_mul he)] at h₁
  rw [natDegree_mul (left_ne_zero_of_mul hd) (right_ne_zero_of_mul hd)] at h₂
  have h0:1≤ max P.natDegree R.natDegree:=by
    by_contra! hh
    exact hn (swell_pencil_coeff (by omega) (by omega) (right_ne_zero_of_mul he) L)
  refine ⟨L,P,R,max P.natDegree R.natDegree,J.isPrimitive_primPart,hv,hw,h0,by omega,?_⟩
  rcases le_total R.natDegree P.natDegree with h|h
  · left
    exact ⟨by omega,by omega,tip_result (J:=C J.content) rfl rfl hp (by omega) (by omega)
      h0 (natDegree_C _)⟩
  right
  exact ⟨by omega,by omega,tip_result (J:=C J.content) rfl rfl hp.symm (by omega) (by omega)
    h0 (natDegree_C _)⟩

theorem swell_untrim (hl:L.IsPrimitive) (h₀:L.natDegree=0)
    (hr:resultant E D e e≠0) : resultant (L*E) (L*D) e e≠0:=by
  have hx:=eq_C_of_natDegree_eq_zero h₀
  have hz:L.coeff 0≠0:=by
    intro ha
    exact hl.ne_zero (hx.trans (by rw [ha,map_zero]))
  rw [hx,resultant_C_mul_left,resultant_C_mul_right]
  exact mul_ne_zero (pow_ne_zero _ hz) (mul_ne_zero (pow_ne_zero _ hz) hr)

end
section
variable {K : Type} [Field K] {E D : (Polynomial K)[X]} {u w p t v r : ℕ} {s : Bool}
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
def lowCost (u:ℕ) := [0,0,2,5,10,15,22].getD u 0

private theorem low_table (s b : Bool) :
    ∀u : Fin 7, ∀w : Fin 3, ∀p : Fin 3,
    cordV s w≤2 → (s=false → 1≤w.val) →
    (b=true → u.val≤w.val+p.val+1) →
    (s=true → b=true → u.val≤w.val+p.val) →
    let t := if b then 0 else max 1 (u.val-1-w.val-p.val)
    lowCost u ≤ floorDisc 2 w (cordV s w)*2+u.val*p.val+6*t := by
  cases s <;> cases b <;> decide +kernel

theorem low_bound (hu : u≤6) (hw : w≤2)
    (hp : p≤2) (hk : cordV s w≤2) (hs : s=false → 1≤w) (ht : u-1≤t+(w+p))
    (hv : s=true → t=0 → u≤w+p) :
    lowCost u ≤ floorDisc 2 w (cordV s w)*2+u*p+6*t := by
  have h (b : Bool) := low_table s b ⟨u,by omega⟩ ⟨w,by omega⟩ ⟨p,by omega⟩ hk hs
  dsimp only at h
  by_cases hz : t=0
  · subst t
    exact h true (fun _ => by omega) (fun a _ => hv a rfl)
  have h₁ := h false (by simp) (by simp)
  simp only [Bool.false_eq_true,if_false] at h₁
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end
section
variable {K : Type} [Field K] {D Q E R A L : (Polynomial K)[X]} {a b : K} {U G V «Z» : (Polynomial K)}
  {u:ℕ}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000
def lowTest (Q R L A : (Polynomial K)[X]) :=
  (polarDisc 2 Q)^2*resultant R A 1 6*resultant L A 1 6

theorem low_line {p : ℕ} (hR : R.natDegree=1) (hD : D.natDegree≤4)
    (ha : A.natDegree≤6) (hp : ExactAt (moved a b R) p) (hp' : p≤1)
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(R*D))) (u-1+2)) :
    («X»-C a)^(u*p) ∣ resultant R A 1 6 := by
  have hx := moved_resultant (R:=R) a b ha
  rw [hR] at hx
  rw [←xd_taylor,←hx]
  rw [map_mul,map_mul,moved_cast,show
      C (taylor a U)*(moved a b R*moved a b D)=
      moved a b R*(C (taylor a U)*moved a b D) by ring] at hc
  have h₁ : (C (taylor a U)*moved a b D).natDegree+2≤6 := by
    exact (Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans
      (by rw [moved_natDegree];omega)
  exact linear_result (by rw [moved_natDegree,hR]) h₁ hp' hp.low hc

theorem low_point (hu : u≤6)
    (hQ : Q.natDegree=2) (hR : R.natDegree=1) (hL : L.natDegree=1)
    (ha : A.natDegree≤6) (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (hl : L.IsPrimitive) (he : ((2:ℕ):K)≠0) (hU : U≠0)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R*L))) (u-1))
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R*L))) (u-1+2)) :
    («X»-C a)^(lowCost u-6*U.rootMultiplicity a) ∣ lowTest Q R L A := by
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hq)
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hr)
  obtain ⟨j,hj,hj'⟩ := pick_exact (moved_full a b hl)
  rw [moved_natDegree,hQ] at hw'
  rw [moved_natDegree,hR] at hp'
  rw [moved_natDegree,hL] at hj'
  obtain ⟨s,hk,hk',hs,hk₁⟩ := cord_exact (e:=2) hw (prim_moved hq a b) (by rw [moved_natDegree,hQ])
  obtain ⟨v,hv,hv',hs',_⟩ := cord_exact (e:=1) hp (prim_moved hr a b) (by rw [moved_natDegree,hR])
  have hv₀ : v=true := by
    cases v
    · have := hv' rfl
      simp [cordV] at hv
      omega
    rfl
  have hsr (hx : s=true) : Sharp (moved a b (Q*R)) (w+p) := by
    rw [map_mul]
    exact (hs hx).mul (hs' hv₀)
  have hlv := cord_live (by omega : L.natDegree≤3) hl hj hU hsr (vertical_contact hc)
  rw [map_mul,moved_cast,map_mul,map_mul] at hB
  have ht := exact_le ((hw.mul hp).mul hj) (ordinary_scalar hU hB)
  have h₁ : («X»-C a)^(floorDisc 2 w (cordV s w)) ∣ polarDisc 2 Q := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=1) hQ he]
    exact floor_disc hw.low hk₁
  have h₂ := low_line hR (D:=Q*L) (natDegree_mul_le.trans (by omega)) ha hp hp'
    (U:=U) (u:=u) (by rw [show R*(Q*L)=Q*R*L by ring];exact hc)
  have h₃ := low_line hL (D:=Q*R) (natDegree_mul_le.trans (by omega)) ha hj hj'
    (U:=U) (u:=u) (by rw [mul_comm L];exact hc)
  have hfee := low_bound hu hw' (by omega : p+j≤2) hk hk'
    (by omega : u-1≤U.rootMultiplicity a+(w+(p+j))) (by
      intro hx ht'
      by_contra! hh
      have hm := hlv ⟨hx,ht',by omega⟩
      omega)
  have h₄ := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₁ 2) h₂) h₃
  rw [←pow_mul,←pow_add,←pow_add] at h₄
  apply dvd_trans _ h₄
  apply pow_dvd_pow
  rw [mul_add u] at hfee
  omega

end
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 25000
section
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] {L Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q e l j u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}


def sliver (u:ℕ):= [0,0,2,5,10,18,27,37].getD u 0
def gem (u:ℕ):= [0,0,0,3,7,14,21,28].getD u 0

private theorem sliver_tab (s b:Bool) :
    ∀u:Fin 8,∀w:Fin 4,∀p:Fin 3,
    cordV s w≤3 → (s=false → 1≤w.val) →
    (b=true → u.val≤w.val+p.val+1) →
    (s=true → b=true → u.val≤w.val+p.val) →
    let t := if b then 0 else max 1 (u.val-1-w.val-p.val)
    sliver u ≤ floorDisc 3 w (cordV s w)*2+u.val*p.val+2*(p.val-1)+9*t := by
  cases s <;> cases b <;> decide +kernel

theorem sliver_bound (hu:u≤7) (hw:w≤3)
    (hp:p≤2) (hk:cordV s w≤3) (hs:s=false → 1≤w) (ht:u-1≤t+(w+p))
    (hv:s=true → t=0 → u≤w+p) :
    sliver u ≤ floorDisc 3 w (cordV s w)*2+u*p+2*(p-1)+9*t := by
  have h (b:Bool):=sliver_tab s b ⟨u,by omega⟩ ⟨w,by omega⟩ ⟨p,by omega⟩ hk hs
  dsimp only at h
  by_cases hz:t=0
  · subst t
    exact h true (fun _ => by omega) (fun a _ => hv a rfl)
  have h₁ := h false (by simp) (by simp)
  simp only [Bool.false_eq_true,if_false] at h₁
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

private theorem gem_tab (s r b:Bool) :
    ∀u:Fin 8,∀w p:Fin 3,∀j:Fin 2,
    cordV s w≤2 → (s=false → 1≤w.val) →
    cordV r p≤2 → (r=false → 1≤p.val) →
    (b=true → u.val≤w.val+p.val+j.val+1) →
    (s=true → r=true → b=true → u.val≤w.val+p.val+j.val) →
    let t := if b then 0 else max 1 (u.val-1-w.val-p.val-j.val)
    gem u ≤ floorDisc 2 w (cordV s w)*3+floorDisc 2 p (cordV r p)*3+u.val*j.val+9*t := by
  cases s <;> cases r <;> cases b <;> decide +kernel

theorem gem_bound {r:Bool} (hu:u≤7) (hw:w≤2)
    (hp:p≤2) (hj:j≤1) (hk:cordV s w≤2) (hs:s=false → 1≤w)
    (hk':cordV r p≤2) (hr:r=false → 1≤p) (ht:u-1≤t+(w+p+j))
    (hv:s=true → r=true → t=0 → u≤w+p+j) :
    gem u ≤ floorDisc 2 w (cordV s w)*3+floorDisc 2 p (cordV r p)*3+u*j+9*t := by
  have h (b:Bool):=gem_tab s r b ⟨u,by omega⟩ ⟨w,by omega⟩ ⟨p,by omega⟩ ⟨j,by omega⟩ hk hs hk' hr
  dsimp only at h
  by_cases hz:t=0
  · subst t
    exact h true (fun _ => by omega) (fun a b _ => hv a b rfl)
  have h₁ := h false (by simp) (by simp)
  simp only [Bool.false_eq_true,if_false] at h₁
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end
section
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] {L Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q e l j u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}

def sliverTest (Q R L A : (Polynomial K)[X]) :=
  (polarDisc 3 Q)^2*resultant R A 1 7*resultant L A 1 7*(resultant R L 1 1)^2

theorem sliver_line {p : ℕ} (hR : R.natDegree=1) (hD : D.natDegree≤5)
    (ha : A.natDegree≤7) (hp : ExactAt (moved a b R) p) (hp' : p≤1)
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(R*D))) (u-1+2)) :
    («X»-C a)^(u*p) ∣ resultant R A 1 7 := by
  have hx := moved_resultant (R:=R) a b ha
  rw [hR] at hx
  rw [←xd_taylor,←hx]
  rw [map_mul,map_mul,moved_cast,show
      C (taylor a U)*(moved a b R*moved a b D)=
      moved a b R*(C (taylor a U)*moved a b D) by ring] at hc
  have h₁ : (C (taylor a U)*moved a b D).natDegree+2≤7 := by
    exact (Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans
      (by rw [moved_natDegree];omega)
  exact linear_result (by rw [moved_natDegree,hR]) h₁ hp' hp.low hc

theorem sliver_point (hu : u≤7)
    (hQ : Q.natDegree=3) (hR : R.natDegree=1) (hL : L.natDegree=1)
    (ha : A.natDegree≤7) (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (hl : L.IsPrimitive) (he : ((3:ℕ):K)≠0) (hU : U≠0)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R*L))) (u-1))
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R*L))) (u-1+2)) :
    («X»-C a)^(sliver u-9*U.rootMultiplicity a) ∣ sliverTest Q R L A := by
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hq)
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hr)
  obtain ⟨j,hj,hj'⟩ := pick_exact (moved_full a b hl)
  rw [moved_natDegree,hQ] at hw'
  rw [moved_natDegree,hR] at hp'
  rw [moved_natDegree,hL] at hj'
  obtain ⟨s,hk,hk',hs,hk₁⟩ := cord_exact (e:=3) hw (prim_moved hq a b) (by rw [moved_natDegree,hQ])
  obtain ⟨v,hv,hv',hs',_⟩ := cord_exact (e:=1) hp (prim_moved hr a b) (by rw [moved_natDegree,hR])
  have hv₀ : v=true := by
    cases v
    · have := hv' rfl
      simp [cordV] at hv
      omega
    rfl
  have hsr (hx : s=true) : Sharp (moved a b (Q*R)) (w+p) := by
    rw [map_mul]
    exact (hs hx).mul (hs' hv₀)
  have hlv := cord_live (by omega : L.natDegree≤3) hl hj hU hsr (vertical_contact hc)
  rw [map_mul,moved_cast,map_mul,map_mul] at hB
  have ht := exact_le ((hw.mul hp).mul hj) (ordinary_scalar hU hB)
  have h₁ : («X»-C a)^(floorDisc 3 w (cordV s w)) ∣ polarDisc 3 Q := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=2) hQ he]
    exact floor_disc hw.low hk₁
  have h₂ := sliver_line hR (D:=Q*L) (natDegree_mul_le.trans (by omega)) ha hp hp'
    (U:=U) (u:=u) (by rw [show R*(Q*L)=Q*R*L by ring];exact hc)
  have h₃ := sliver_line hL (D:=Q*R) (natDegree_mul_le.trans (by omega)) ha hj hj'
    (U:=U) (u:=u) (by rw [mul_comm L];exact hc)
  have hfee := sliver_bound hu hw' (by omega : p+j≤2) hk hk'
    (by omega : u-1≤U.rootMultiplicity a+(w+(p+j))) (by
      intro hx ht'
      by_contra! hh
      have hm := hlv ⟨hx,ht',by omega⟩
      omega)
  have h₀:(«X»-C a)^(p*j)∣resultant R L 1 1:=by
    have hx := moved_resultant (R:=R) a b hL.le
    rw [hR] at hx
    rw [←xd_taylor,←hx]
    exact order_resultant hp' hp.low hj.low
  have h₄ := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₁ 2) h₂) h₃)
    (pow_dvd_pow_of_dvd h₀ 2)
  rw [←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add] at h₄
  apply dvd_trans _ h₄
  apply pow_dvd_pow
  rw [mul_add u] at hfee
  have hj₀:p+j-1≤p*j:=by interval_cases p <;>simp <;> omega
  omega

end
section
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] {L Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q e l j u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}

def gemTest (Q R L A : (Polynomial K)[X]) :=
  (polarDisc 2 Q)^3*(polarDisc 2 R)^3*resultant L A 1 7

theorem gem_point (hu : u≤7)
    (hQ : Q.natDegree=2) (hR : R.natDegree=2) (hL : L.natDegree=1)
    (ha : A.natDegree≤7) (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (hl : L.IsPrimitive) (he : ((2:ℕ):K)≠0) (hU : U≠0)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R*L))) (u-1))
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R*L))) (u-1+2)) :
    («X»-C a)^(gem u-9*U.rootMultiplicity a) ∣ gemTest Q R L A := by
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hq)
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hr)
  obtain ⟨j,hj,hj'⟩ := pick_exact (moved_full a b hl)
  rw [moved_natDegree,hQ] at hw'
  rw [moved_natDegree,hR] at hp'
  rw [moved_natDegree,hL] at hj'
  obtain ⟨s,hk,hk',hs,hk₁⟩ := cord_exact (e:=2) hw (prim_moved hq a b) (by rw [moved_natDegree,hQ])
  obtain ⟨v,hv,hv',hs',hk₂⟩ := cord_exact (e:=2) hp (prim_moved hr a b) (by rw [moved_natDegree,hR])
  have hv₀ (hx:s=true) (hy:v=true) (h₀:U.rootMultiplicity a=0) : u≤w+p+j:=by
    have hh:Sharp (moved a b (Q*R)) (w+p):=by
      rw [map_mul]
      exact (hs hx).mul (hs' hy)
    have hlv:=cord_live (s:=true) (by omega:L.natDegree≤3) hl hj hU
      (fun _=>hh) (vertical_contact hc)
    rw [map_mul,moved_cast,map_mul,map_mul] at hB
    have ht:=exact_le ((hw.mul hp).mul hj) (ordinary_scalar hU hB)
    by_contra! hn
    have :=hlv ⟨rfl,h₀,by omega⟩
    omega
  rw [map_mul,moved_cast,map_mul,map_mul] at hB
  have ht := exact_le ((hw.mul hp).mul hj) (ordinary_scalar hU hB)
  have h₁ : («X»-C a)^(floorDisc 2 w (cordV s w)) ∣ polarDisc 2 Q := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=1) hQ he]
    exact floor_disc hw.low hk₁
  have h₂ : («X»-C a)^(floorDisc 2 p (cordV v p)) ∣ polarDisc 2 R := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=1) hR he]
    exact floor_disc hp.low hk₂
  have h₃ := sliver_line hL (D:=Q*R) (natDegree_mul_le.trans (by omega)) ha hj hj'
    (U:=U) (u:=u) (by rw [mul_comm L];exact hc)
  have hfee := gem_bound hu hw' hp' hj' hk hk' hv hv' (t:=U.rootMultiplicity a) (by omega) hv₀
  have h₄ := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₁ 3) (pow_dvd_pow_of_dvd h₂ 3)) h₃
  rw [←pow_mul,←pow_mul,←pow_add,←pow_add] at h₄
  apply dvd_trans _ h₄
  apply pow_dvd_pow
  omega

end
end
section
variable {K : Type} [Field K] {L E R Q A : (Polynomial K)[X]} {d N H x y z m : ℕ} {j : Bool} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def lowBill (I : Finset ι) (μ : ι→ℕ) (H N : ℕ) : Prop :=
  (∑ i∈I,lowCost (μ i)) + 26*N ≤ 8*H

theorem low_total
    (hQ : Q.natDegree=2) (hR : R.natDegree=1) (hL : L.natDegree=1)
    (ha : A.natDegree≤6) (hf : (Q*R*L).IsPrimitive)
    (he : ((2:ℕ):K)≠0) (hU : U≠0)
    (hH : 6*N≤H) (hA : weighted A N H) (hB : weighted (C U*(Q*R*L)) N (H-N))
    (hk : IsRelPrime (Q*R*L) (Q*R*L).derivative)
    (hrel : IsRelPrime A (C U*(Q*R*L))) (hi : Set.InjOn site ↑I)
    (hμ : ∀i∈I,μ i≤6) (hc : gates I site value μ A (C U*(Q*R*L))) :
    lowBill I μ H N := by
  have hks : IsRelPrime Q Q.derivative := by
    rw [show Q*R*L=R*L*Q by ring] at hk
    exact relay_simple hk
  obtain ⟨hq,hd,_⟩ := simple_axis Dp hQ he hks
  have hr₀ : R∣Q*R*L := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hl₀ : L∣Q*R*L := dvd_mul_left ..
  have hr : R.IsPrimitive := fun _ h => hf _ (h.trans hr₀)
  have hl : L.IsPrimitive := fun _ h => hf _ (h.trans hl₀)
  have hr' := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree)
    ha (fun _ h h' => hrel h' (dvd_mul_of_dvd_right (h.trans hr₀) _))
  have hl' := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<L.natDegree)
    ha (fun _ h h' => hrel h' (dvd_mul_of_dvd_right (h.trans hl₀) _))
  rw [hR] at hr'
  rw [hL] at hl'
  have h₁ := mul_ne_zero (pow_ne_zero 2 hd) hr'
  have hn : lowTest Q R L A≠0 := mul_ne_zero h₁ hl'
  have hh : (∑i∈I,(lowCost (μ i)-6*U.rootMultiplicity (site i))) ≤
      (lowTest Q R L A).natDegree :=
    charge_length hn hi (fun i h =>
      low_point (hμ i h) hQ hR hL ha hq hr hl he hU (hc i h).2.1 (hc i h).2.2)
  rw [lowTest,natDegree_mul h₁ hl',natDegree_mul (pow_ne_zero _ hd) hr',natDegree_pow] at hh
  have hS : ∑ i∈I,U.rootMultiplicity (site i) ≤ U.natDegree :=
    charge_length hU hi (fun i _ => pow_rootMultiplicity_dvd ..)
  have hm : (∑i∈I,lowCost (μ i)) ≤
      (∑i∈I,(lowCost (μ i)-6*U.rootMultiplicity (site i)))+6*(∑i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum,←sum_add_distrib]
    exact sum_le_sum fun i _ => by omega
  have hb := crest_weighted_iff.mpr hB
  rw [crest_mul (C_ne_zero.mpr hU) hf.ne_zero,crest_mul (hq.mul hr).ne_zero hl.ne_zero,
    crest_mul hq.ne_zero hr.ne_zero] at hb
  have h₀ := crest_scalar N hU
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq.ne_zero)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr.ne_zero)
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hl.ne_zero)
  rw [hQ] at hx
  rw [hR] at hy
  rw [hL] at hz
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hH
  rw [ht] at hA
  have h₂ := polarDisc_height (e:=1) (crest_weighted_iff.mp hx.le)
  rw [show 1+1=2 by rfl] at h₂
  have h₃ := degree_resultant (crest_weighted_iff.mp hy.le) hA
  have h₄ := degree_resultant (crest_weighted_iff.mp hz.le) hA
  unfold lowBill
  omega

end
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 25000
section
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] {L Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q e l j u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}

def gemBill (I : Finset ι) (μ : ι→ℕ) (H N : ℕ) : Prop :=
  (∑ i∈I,gem (μ i)) + 42*N ≤ 10*H

theorem gem_total
    (hQ : Q.natDegree=2) (hR : R.natDegree=2) (hL : L.natDegree=1)
    (ha : A.natDegree≤7) (hf : (Q*R*L).IsPrimitive)
    (he : ((2:ℕ):K)≠0) (hU : U≠0)
    (hH : 7*N≤H) (hA : weighted A N H) (hB : weighted (C U*(Q*R*L)) N (H-N))
    (hk : IsRelPrime (Q*R*L) (Q*R*L).derivative)
    (hrel : IsRelPrime A (C U*(Q*R*L))) (hi : Set.InjOn site ↑I)
    (hμ : ∀i∈I,μ i≤7) (hc : gates I site value μ A (C U*(Q*R*L))) :
    gemBill I μ H N := by
  have hks : IsRelPrime Q Q.derivative := by
    rw [show Q*R*L=R*L*Q by ring] at hk
    exact relay_simple hk
  obtain ⟨hq,hd,_⟩ := simple_axis Dp hQ he hks
  have hr₀ : R∣Q*R*L := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hl₀ : L∣Q*R*L := dvd_mul_left ..
  have hr : R.IsPrimitive := fun _ h => hf _ (h.trans hr₀)
  have hl : L.IsPrimitive := fun _ h => hf _ (h.trans hl₀)
  have hks' : IsRelPrime R R.derivative := by
    rw [show Q*R*L=Q*L*R by ring] at hk
    exact relay_simple hk
  have hd' := (simple_axis Dp hR he hks').2.1
  have hl' := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<L.natDegree)
    ha (fun _ h h' => hrel h' (dvd_mul_of_dvd_right (h.trans hl₀) _))
  rw [hL] at hl'
  have h₁ := mul_ne_zero (pow_ne_zero 3 hd) (pow_ne_zero 3 hd')
  have hn : gemTest Q R L A≠0 := mul_ne_zero h₁ hl'
  have hh : (∑i∈I,(gem (μ i)-9*U.rootMultiplicity (site i))) ≤
      (gemTest Q R L A).natDegree :=
    charge_length hn hi (fun i h =>
      gem_point (hμ i h) hQ hR hL ha hq hr hl he hU (hc i h).2.1 (hc i h).2.2)
  rw [gemTest,natDegree_mul h₁ hl',natDegree_mul (pow_ne_zero _ hd) (pow_ne_zero _ hd'),natDegree_pow,natDegree_pow] at hh
  have hS : ∑ i∈I,U.rootMultiplicity (site i) ≤ U.natDegree :=
    charge_length hU hi (fun i _ => pow_rootMultiplicity_dvd ..)
  have hm : (∑i∈I,gem (μ i)) ≤
      (∑i∈I,(gem (μ i)-9*U.rootMultiplicity (site i)))+9*(∑i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum,←sum_add_distrib]
    exact sum_le_sum fun i _ => by omega
  have hb := crest_weighted_iff.mpr hB
  rw [crest_mul (C_ne_zero.mpr hU) hf.ne_zero,crest_mul (mul_ne_zero hq.ne_zero hr.ne_zero) hl.ne_zero,
    crest_mul hq.ne_zero hr.ne_zero] at hb
  have h₀ := crest_scalar N hU
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq.ne_zero)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr.ne_zero)
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hl.ne_zero)
  rw [hQ] at hx
  rw [hR] at hy
  rw [hL] at hz
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hH
  rw [ht] at hA
  have h₂ := polarDisc_height (e:=1) (crest_weighted_iff.mp hx.le)
  rw [show 1+1=2 by rfl] at h₂
  have h₃ := polarDisc_height (e:=1) (crest_weighted_iff.mp hy.le)
  rw [show 1+1=2 by rfl] at h₃
  have h₄ := degree_resultant (crest_weighted_iff.mp hz.le) hA
  unfold gemBill
  omega


end
section
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] {L Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q e l j u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}

def sliverBill (I : Finset ι) (μ : ι→ℕ) (H N : ℕ) : Prop :=
  (∑ i∈I,sliver (μ i)) + 40*N ≤ 11*H

theorem sliver_total
    (hQ : Q.natDegree=3) (hR : R.natDegree=1) (hL : L.natDegree=1)
    (ha : A.natDegree≤7) (hf : (Q*R*L).IsPrimitive)
    (he : ((3:ℕ):K)≠0) (hU : U≠0)
    (hH : 7*N≤H) (hA : weighted A N H) (hB : weighted (C U*(Q*R*L)) N (H-N))
    (hk : IsRelPrime (Q*R*L) (Q*R*L).derivative)
    (hrel : IsRelPrime A (C U*(Q*R*L))) (hi : Set.InjOn site ↑I)
    (hμ : ∀i∈I,μ i≤7) (hc : gates I site value μ A (C U*(Q*R*L))) :
    sliverBill I μ H N := by
  have hks : IsRelPrime Q Q.derivative := by
    rw [show Q*R*L=R*L*Q by ring] at hk
    exact relay_simple hk
  obtain ⟨hq,hd,_⟩ := simple_axis Dp hQ he hks
  have hr₀ : R∣Q*R*L := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have hl₀ : L∣Q*R*L := dvd_mul_left ..
  have hr : R.IsPrimitive := fun _ h => hf _ (h.trans hr₀)
  have hl : L.IsPrimitive := fun _ h => hf _ (h.trans hl₀)
  have hr' := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree)
    ha (fun _ h h' => hrel h' (dvd_mul_of_dvd_right (h.trans hr₀) _))
  have hl' := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<L.natDegree)
    ha (fun _ h h' => hrel h' (dvd_mul_of_dvd_right (h.trans hl₀) _))
  rw [hR] at hr'
  rw [hL] at hl'
  have hrl:IsRelPrime R L:=by
    rw [mul_assoc] at hk
    have hs:=relay_simple hk
    rw [derivative_mul] at hs
    intro «Z» hu hv
    exact hs (dvd_mul_of_dvd_left hu _) (dvd_add (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_left hu _))
  have hn₀:=Koala29.Contact.resultant_ne_of_isRelPrime (by omega:0<R.natDegree) hL.le hrl
  rw [hR] at hn₀
  have h₁ := mul_ne_zero (pow_ne_zero 2 hd) hr'
  have hn : sliverTest Q R L A≠0 := mul_ne_zero (mul_ne_zero h₁ hl') (pow_ne_zero _ hn₀)
  have hh : (∑i∈I,(sliver (μ i)-9*U.rootMultiplicity (site i))) ≤
      (sliverTest Q R L A).natDegree :=
    charge_length hn hi (fun i h =>
      sliver_point (hμ i h) hQ hR hL ha hq hr hl he hU (hc i h).2.1 (hc i h).2.2)
  rw [sliverTest,natDegree_mul (mul_ne_zero h₁ hl') (pow_ne_zero _ hn₀),natDegree_pow,natDegree_mul h₁ hl',natDegree_mul (pow_ne_zero _ hd) hr',natDegree_pow] at hh
  have hS : ∑ i∈I,U.rootMultiplicity (site i) ≤ U.natDegree :=
    charge_length hU hi (fun i _ => pow_rootMultiplicity_dvd ..)
  have hm : (∑i∈I,sliver (μ i)) ≤
      (∑i∈I,(sliver (μ i)-9*U.rootMultiplicity (site i)))+9*(∑i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum,←sum_add_distrib]
    exact sum_le_sum fun i _ => by omega
  have hb := crest_weighted_iff.mpr hB
  rw [crest_mul (C_ne_zero.mpr hU) hf.ne_zero,crest_mul (mul_ne_zero hq.ne_zero hr.ne_zero) hl.ne_zero,
    crest_mul hq.ne_zero hr.ne_zero] at hb
  have h₀ := crest_scalar N hU
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq.ne_zero)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr.ne_zero)
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hl.ne_zero)
  rw [hQ] at hx
  rw [hR] at hy
  rw [hL] at hz
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hH
  rw [ht] at hA
  have h₂ := polarDisc_height (e:=2) (crest_weighted_iff.mp hx.le)
  rw [show 2+1=3 by rfl] at h₂
  have h₃ := degree_resultant (crest_weighted_iff.mp hy.le) hA
  have h₄ := degree_resultant (crest_weighted_iff.mp hz.le) hA
  have h₅ := degree_resultant (crest_weighted_iff.mp hy.le) (crest_weighted_iff.mp hz.le)
  unfold sliverBill
  omega


end
end
end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens
set_option backward.isDefEq.respectTransparency true
open Finset Tensor
variable {κ : Type} {I : Finset κ} {μ : κ → ℕ} {H q : ℕ}
set_option maxHeartbeats 2300000
set_option maxRecDepth 25000
private theorem sliver_item (u:ℕ) (hu:u≤7) :
    fee 7 520 255 20814 192 u≤40312785936478+534981770216*sliver u := by
  interval_cases u <;> decide +kernel

theorem sliver_price (hw:Window I μ (fun _=>192) H 7 520 255 20814 (192*178305))
    (hi:I.card≤262144) (hl:7*132162≤H) (hm:∀i∈I,μ i≤7) (hb:sliverBill I μ H 132162) : False := by
  change H*28722658114800+973685271063542684400+26733855229515648000≤1013804892018627072000+
    ∑i∈I,fee 7 520 255 20814 192 (μ i) at hw
  have hh:=sum_le_sum (s:=I) fun i h=>sliver_item (μ i) (hm i h)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh
  unfold sliverBill at hb
  omega

private theorem gem_item (u:ℕ) (hu:u≤7) :
    fee 7 520 255 20814 192 u≤40312785936487+687833704563*gem u := by
  interval_cases u <;> decide +kernel

theorem gem_price (hw:Window I μ (fun _=>192) H 7 520 255 20814 (192*178305))
    (hi:I.card≤262144) (hl:7*132162≤H) (hm:∀i∈I,μ i≤7) (hb:gemBill I μ H 132162) : False := by
  change H*28722658114800+973685271063542684400+26733855229515648000≤1013804892018627072000+
    ∑i∈I,fee 7 520 255 20814 192 (μ i) at hw
  have hh:=sum_le_sum (s:=I) fun i h=>gem_item (μ i) (hm i h)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh
  unfold gemBill at hb
  omega

end Aster71.Plane.Cramer.Lens
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
section
set_option synthInstance.maxSize 4096
open Polynomial Finset Koala29.Contact.Syl
variable {d u w p t : ℕ} {s : Bool}
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000
def bankA (d : ℕ) := if d=6 then 8 else 7
def bankB (d : ℕ) := if d=6 then 10 else 9
def bankT (d : ℕ) := if d=6 then 61 else 59
def bankM (d : ℕ) := if d=6 then 19 else 14

def bankFee (d u : ℕ) :=
  if d=6 then [0,0,16,44,81,121,169].getD u 0
  else [0,0,14,39,69,112,155,216].getD u 0

def bankExtra (d p : ℕ) :=
  if 2≤p ∧ p+2≤d-3 then min (4*bankB d) (bankB d+bankM d) else bankB d+bankM d

def bankR (d u w p t : ℕ) (s : Bool) :=
  bankB d*(floorDisc (d-3) p 0) +
    (if s=true ∧ t=0 ∧ u=w+p+1 then bankExtra d p else 0)

private theorem bank_table (b : Bool) :
    ∀d : Fin 8, 6≤d.val → ∀u : Fin 9, u.val≤d.val →
    ∀w : Fin 2, ∀p : Fin 5, p.val≤d.val-3 →
    (b=true → u.val≤w.val+p.val+1) →
    (b=true → u.val=w.val+p.val+1 → 1≤p.val ∧ p.val+1≤d.val-3) →
    let t := if b then 0 else max 1 (u.val-1-w.val-p.val)
    bankFee d u ≤ bankA d * (u.val*w.val) + bankR d u w p t true + bankT d*t := by
  cases b <;> decide +kernel

theorem bank_bound (hd : 6≤d) (hd' : d≤7) (hu : u≤d)
    (hw : w≤1) (hp : p≤d-3) 
    (ht : u-1≤t+(w+p))
    (hv : t=0 → u=w+p+1 → 1≤p ∧ p+1≤d-3) :
    bankFee d u ≤ bankA d * (u*w) + bankR d u w p t true + bankT d*t := by
  have h (b : Bool) := bank_table b ⟨d,by omega⟩ hd ⟨u,by omega⟩ hu ⟨w,by omega⟩ ⟨p,by omega⟩ hp
  dsimp only at h
  by_cases hz : t=0
  · rw [hz]
    exact h true (fun _ => by omega) (fun _ => hv hz)
  have h₁ := h false (by simp) (by simp)
  simp only [bankR,Bool.false_eq_true,if_false,show max 1 (u-1-w-p)≠0 by omega,hz,
    false_and,and_false] at h₁ ⊢
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end
section
open Polynomial Finset Koala29.Contact.Syl
section
variable {K : Type} [Field K] {P R Q A : (Polynomial K)[X]} {e d n w u p t N H x y m : ℕ}
    {U F G : (Polynomial K)} {a b : K} {s : Bool}
open scoped Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 22000
theorem bank_order_r (hd : 6≤d) (hr : R.natDegree=d-3)
    (he : ((d-3:ℕ):K)≠0) (hf : R.IsPrimitive)
    (hp : ExactAt (moved a b R) p)
    (hs : s=true → Sharp (moved a b Q) w)
    (hv : s=true → U.rootMultiplicity a=0 → u=w+p+1 →
      vertical_order (moved a b R) (p+1)) :
    («X»-C a)^(bankR d u w p (U.rootMultiplicity a) s -
      (if boundPoint (Q*R) R U a b u then bankM d else 0)) ∣
      (polarDisc (d-3) R)^(bankB d) := by
  have hr' : (moved a b R).natDegree≤d-3 := by rw [moved_natDegree,hr]
  have hf' := prim_moved hf a b
  have hh : (moved a b R).natDegree=d-3 := by rw [moved_natDegree,hr]
  obtain ⟨e,h₀⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d-3≠0)
  rw [Nat.succ_eq_add_one] at h₀
  rw [h₀] at he hr
  rw [←xd_taylor,taylor_pow,bankR,h₀,←polarDisc_moved a b hr he]
  split
  · rename_i hj
    obtain ⟨h₁,h₂,h₃⟩ := hj
    have hV := hv h₁ h₂ h₃
    obtain ⟨h₄,h₅⟩ := fork_active hp hV hr' hf'
    by_cases hb : heavy (moved a b R) p
    · have h₆ := fork_heavy hp hb hr' hf'
      have hx := pow_dvd_pow_of_dvd (polarDisc_heavy h₆.1 (by omega : p<e) hb) (bankB d)
      rw [←pow_mul,mul_comm _ (bankB d),mul_add,mul_comm _ 4] at hx
      rw [bankExtra,if_pos h₆,fork_check (by omega) (by omega)]
      exact (pow_dvd_pow _ (by omega)).trans hx
    have hreg : regular (moved a b R) (p+1) :=
      ⟨by omega,by simpa using hp.low,hV,hp.high,by simpa using hb⟩
    have hbound : boundPoint (Q*R) R U a b u :=
      along_sharp (hs h₁) ⟨h₂,by rw [show u-w=p+1 by omega];exact hreg⟩
    have hx := pow_dvd_pow_of_dvd (floor_disc (e:=e) hp.low hV) (bankB d)
    rw [←pow_mul,mul_comm _ (bankB d),fork_ceil (by omega) (by omega) h₄,mul_add,mul_one] at hx
    rw [if_pos hbound]
    apply dvd_trans _ hx
    apply pow_dvd_pow
    unfold bankExtra
    split <;> omega
  simp only [add_zero]
  have hx := pow_dvd_pow_of_dvd (floor_disc (e:=e) hp.low
    (show vertical_order (moved a b R) 0 from fun i hi => by omega)) (bankB d)
  rw [←pow_mul,mul_comm _ (bankB d)] at hx
  exact (pow_dvd_pow _ (Nat.sub_le ..)).trans hx

end
section
variable {K : Type} [Field K] {P R Q A : (Polynomial K)[X]} {e d n w u p t N H x y : ℕ}
    {U F G : (Polynomial K)} {a b : K}
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 22000
theorem bank_order (hd : 6≤d) (hd' : d≤7) (hu : u≤d)
    (hQ : Q.natDegree=1) (hR : R.natDegree=d-3) (ha : A.natDegree≤d)
    (hp : Q.IsPrimitive) (hf : R.IsPrimitive)
    (he : ((d-3:ℕ):K)≠0) (hU : U≠0)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R))) (u-1+2)) :
    («X»-C a)^(bankFee d u-(bankT d*U.rootMultiplicity a+
      (if boundPoint (Q*R) R U a b u then bankM d else 0))) ∣
        (polarDisc (d-3) R)^(bankB d) * (resultant Q A 1 d)^(bankA d) := by
  obtain ⟨w,hw⟩ := sharp_linear (moved_full a b hp) (by rw [moved_natDegree,hQ])
  have hw' := hw.bound
  rw [moved_natDegree,hQ] at hw'
  obtain ⟨p,hp₀,hp'⟩ := pick_exact (moved_full a b hf)
  rw [moved_natDegree,hR] at hp'
  have hv := vertical_contact hc
  rw [map_mul,moved_cast,map_mul] at hB hv
  have ht := exact_le (hw.exactAt.mul hp₀) (ordinary_scalar hU hB)
  have hh (hz : U.rootMultiplicity a=0) (hn : u=w+p+1) :
      vertical_order (moved a b R) (p+1) := by
    refine vertical_sharp hw ?_
    rw [show w+(p+1)=u by omega]
    exact vertical_scalar hU hv hz
  have hx := bank_order_r (s:=true) hd hR he hf hp₀ (fun _=>hw) (fun _=>hh)
  have hg (hz : U.rootMultiplicity a=0) (hn : u=w+p+1) : 1≤p ∧ p+1≤d-3 :=
    fork_active hp₀ (hh hz hn) (by rw [moved_natDegree,hR]) (prim_moved hf a b)
  have hfee := bank_bound hd hd' hu hw' hp' (by omega : u-1≤U.rootMultiplicity a+(w+p)) hg
  have hy : («X»-C a)^(u*w) ∣ resultant Q A 1 d := by
    have hz := moved_resultant (R:=Q) a b ha
    rw [hQ] at hz
    rw [←xd_taylor,←hz]
    simp only [map_mul,show moved a b (C U)*(moved a b Q*moved a b R)=
        moved a b Q*(moved a b (C U)*moved a b R) by ring] at hc
    have hl : (moved a b (C U)*moved a b R).natDegree+2≤d := by
      rw [moved_cast]
      exact (Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans (by rw [moved_natDegree,hR];omega)
    exact linear_result (by rw [moved_natDegree,hQ]) hl hw' hw.low hc
  have h := mul_dvd_mul hx (pow_dvd_pow_of_dvd hy (bankA d))
  rw [←pow_mul,mul_comm (u*w),←pow_add] at h
  exact (pow_dvd_pow _ (by omega)).trans h

variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}

theorem bank_linear_total (hd : 6≤d) (hd' : d≤7)
    (hQ : Q.natDegree=1) (hR : R.natDegree=d-3) (ha : A.natDegree≤d)
    (hp : Q.IsPrimitive) (hf : R.IsPrimitive)
    (he : ((d-3:ℕ):K)≠0) (hU : U≠0)
    (hw : weighted Q N (1*N+x)) (hw' : weighted R N ((d-3)*N+y))
    (hH : d*N≤H) (hA : weighted A N H)
    (hrel : IsRelPrime Q A) (hdisc : polarDisc (d-3) R≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤d)
    (hc : gates I site value μ A (C U*(Q*R))) :
    let J := I.filter fun i => boundPoint (Q*R) R U (site i) (value i) (μ i)
    (∑i∈I,bankFee d (μ i)) ≤ bankB d*((d-4)*((d-3)*N+2*y))+bankA d*(H+d*x)+
      bankT d*(∑i∈I,U.rootMultiplicity (site i))+bankM d*J.card := by
  have hr := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<Q.natDegree) ha hrel
  rw [hQ] at hr
  let s (i : ι) := bankT d*U.rootMultiplicity (site i)
  let t (i : ι) := if boundPoint (Q*R) R U (site i) (value i) (μ i) then bankM d else 0
  let f (i : ι) := bankFee d (μ i) - (s i+t i)
  have hh : (∑i∈I,f i) ≤ ((polarDisc (d-3) R)^(bankB d) * (resultant Q A 1 d)^(bankA d)).natDegree :=
    charge_length (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hr)) hi (fun i h =>
      bank_order hd hd' (hμ i h) hQ hR ha hp hf he hU (hc i h).2.1 (hc i h).2.2)
  rw [natDegree_mul (pow_ne_zero _ hdisc) (pow_ne_zero _ hr),natDegree_pow,natDegree_pow] at hh
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hH
  rw [hz] at hA
  have h₅ := degree_resultant hw hA
  rw [one_mul,←hz] at h₅
  have h₆ : (polarDisc (d-3) R).natDegree ≤ (d-4)*((d-3)*N+2*y) := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d-3≠0)
    rw [hr] at hw'
    rw [hr,show d-4=r by omega]
    exact polarDisc_height (e:=r) hw'
  have hs : ∑ i∈I,s i = bankT d*(∑ i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum]
  have ht : ∑ i∈I,t i = bankM d*(I.filter fun i => boundPoint (Q*R) R U (site i) (value i) (μ i)).card := by
    unfold t
    rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]
  dsimp only
  rw [← hs,← ht]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right
    (hh.trans (Nat.add_le_add (Nat.mul_le_mul_left _ h₆) (Nat.mul_le_mul_left _ h₅))) _) _)
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold f;omega

end
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 25000
section
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] {L Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q e l j u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}

def railA (e l:ℕ) (s:Bool) :=
  if e=4 then (if l=0 then 1 else if s then 3 else 1)
    else (if l=0 then 3 else if s then 2 else 1)
def railB (e l:ℕ) (s:Bool) :=
  if e=4 then (if l=0 then 0 else if s then 2 else 1)
    else (if l=0 then 0 else if s then 1 else 1)
def railC (e l:ℕ) (s:Bool) :=
  if e=4 then (if l=0 then 2 else if s then 8 else 3)
    else (if l=0 then 8 else if s then 7 else 4)
def railT (e l:ℕ) (s:Bool) :=
  if e=4 then (if l=0 then 2 else if s then 8 else 3)
    else (if l=0 then 8 else if s then 7 else 4)
def railCap (e l:ℕ) (s:Bool) :=
  if e=4 then (if l=0 then 6 else if s then 26 else 9)
    else (if l=0 then 24 else if s then 22 else 12)
def railMax (e l:ℕ) (s:Bool) :=
  if e=4 then (if l=0 then 20 else if s then 64 else 22)
    else (if l=0 then 92 else if s then 61 else 33)
def railFee (e l u:ℕ) (s:Bool) :=
  (if e=4 then (if l=0 then [0,0,2,5,9,14,20] else if s then [0,0,6,15,29,44,64] else [0,0,2,5,10,15,22])
    else (if l=0 then [0,0,6,17,29,47,68,92] else if s then [0,0,4,9,18,31,44,61] else [0,0,2,5,10,17,24,33])).getD u 0
def railSide (u w j:ℕ) (s:Bool) := (if s then u else w)*j
def railV (u t:ℕ) := if t=0 then u else 0

private theorem rail_table (s b:Bool) :
    ∀ e:Fin 6, 4≤e.val → ∀ l:Fin 2, (s=true → l.val=1) →
    ∀ u:Fin 8,u.val≤e.val+2 → ∀w:Fin 6,w.val≤e.val → ∀j:Fin 2, j.val≤l.val →
    (b=true → u.val≤w.val+1) →
    (b=true → u.val=w.val+1 → 1≤w.val ∧ w.val+1≤e.val) →
    let t := if b then 0 else max 1 (u.val-1-w.val)
    railFee e l u s ≤ railA e l s*floorDisc e w (railV u t) +
      railB e l s*railSide u w j s + railC e l s*surf 6 (u.val-(w.val+j.val)) +
      railT e l s*t := by
  cases s <;> cases b <;>decide +kernel

theorem rail_bound (hlo:4≤e) (hhi:e≤5) (hl:l≤1) (hs:s=true → l=1)
    (hu:u≤e+2) (hw:w≤e) (hj:j≤l) (ht:u-1≤t+w)
    (hv:t=0 → u=w+1 → 1≤w ∧ w+1≤e) :
    railFee e l u s ≤ railA e l s*floorDisc e w (railV u t)+
      railB e l s*railSide u w j s+railC e l s*surf 6 (u-(w+j))+railT e l s*t := by
  have h (b:Bool) := rail_table s b ⟨e,by omega⟩ hlo ⟨l,by omega⟩ hs
    ⟨u,by omega⟩ hu ⟨w,by omega⟩ hw ⟨j,by omega⟩ hj
  dsimp only at h
  by_cases hz:t=0
  · rw [hz]
    exact h true (fun _=>by omega) (fun _=>hv hz)
  have h₁ := h false (by simp) (by simp)
  simp only [railV,Bool.false_eq_true,if_false,show max 1 (u-1-w)≠0 by omega,hz] at h₁ ⊢
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end
section
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] {L Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q e l j u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}


def railTest (e l:ℕ) (s:Bool) (Q:(Polynomial K)[X]) (Z₀ V:(Polynomial K)) :=
  (polarDisc e Q)^(railA e l s)*Z₀^(railB e l s)*V^(railC e l s)

def railFirst (e l:ℕ) (s:Bool) (Q L A:(Polynomial K)[X]) :=
  if s then resultant L A 1 (e+2) else resultant L Q l e

theorem rail_first (hs:s=true → l=1 ∧ L∣Q) (hQ:Q.natDegree=e) (hl:L.natDegree=l)
    (hw:ExactAt (moved a b Q) w) (hj:ExactAt (moved a b L) j) (hjl:j≤l)
    (ha:A.natDegree≤e+2)
    (hc:0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*Q)) (u-1+2)) :
    («X»-C a)^railSide u w j s ∣ railFirst e l s Q L A := by
  rw [←xd_taylor]
  unfold railFirst railSide
  cases s
  · have ht:=moved_resultant (R:=L) a b hQ.le
    rw [hl] at ht
    simp only [Bool.false_eq_true,if_false]
    rw [←ht,mul_comm w j]
    exact order_resultant hjl hj.low hw.low
  obtain ⟨rfl,R,rfl⟩:=hs rfl
  have ht:=moved_resultant (R:=L) a b ha
  rw [hl] at ht
  simp only [if_true]
  rw [←ht]
  have hn : L≠0 := ne_zero_of_natDegree_gt (by omega : 0<L.natDegree)
  have hn' : R≠0 := by
    rintro rfl
    have := hw.high
    simp only [mul_zero,map_zero] at this
    exact this (fun i=>by simp)
  rw [natDegree_mul hn hn',hl] at hQ
  simp only [map_mul,show moved a b (C U)*(moved a b L*moved a b R)=
    moved a b L*(moved a b (C U)*moved a b R) by ring] at hc
  have h : (moved a b (C U)*moved a b R).natDegree+2≤e+2 := by
    rw [moved_cast]
    exact (Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans (by rw [moved_natDegree];omega)
  exact linear_result (by rw [moved_natDegree,hl]) h hjl hj.low hc

theorem rail_point (hlo:4≤e) (hhi:e≤5) (hll:l≤1)
    (hs:s=true → l=1 ∧ L∣Q) (hu:u≤e+2)
    (hQ:Q.natDegree=e) (hL:L.natDegree=l) (ha:A.natDegree≤e+2)
    (hE:E.natDegree=1) (hD:D.natDegree≤1)
    (hq:Q.IsPrimitive) (hl:L.IsPrimitive)
    (he:(e:K)≠0) (hU:U≠0)
    (hV:resultant E D 1 1=G*V) (hg:G.eval a≠0)
    (hB:Koala29.Contact.Syl.ordinary (moved a b (C U*Q)) (u-1))
    (hc:0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*Q)) (u-1+2))
    (hₑ:Koala29.Contact.Syl.ordinary (moved a b (Q*L*E)) u) (hₓ:Koala29.Contact.Syl.ordinary (moved a b (Q*L*D)) u) :
    («X»-C a)^(railFee e l u s-railT e l s*U.rootMultiplicity a) ∣
      railTest e l s Q (railFirst e l s Q L A) V := by
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hq)
  obtain ⟨j,hj,hj'⟩ := pick_exact (moved_full a b hl)
  rw [moved_natDegree,hQ] at hw'
  rw [moved_natDegree,hL] at hj'
  have hv := vertical_contact hc
  rw [map_mul,moved_cast] at hB hv
  have ht := exact_le hw (ordinary_scalar hU hB)
  have hh (hz : U.rootMultiplicity a=0) : vertical_order (moved a b Q) u :=
    vertical_scalar hU hv hz
  have hfee := rail_bound hlo hhi hll (fun h=>(hs h).1) hu hw' hj' (by omega:u-1≤U.rootMultiplicity a+w) (by
    intro hz h
    have hm:=hh hz
    rw [h] at hm
    have hk := fork_active (d:=e+3) hw hm (by rw [moved_natDegree,hQ];omega) (prim_moved hq a b)
    omega)
  have h₁ : («X»-C a)^(floorDisc e w (railV u (U.rootMultiplicity a))) ∣ polarDisc e Q := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega:e≠0)
    rw [←xd_taylor,←polarDisc_moved a b (e:=m) hQ he]
    apply floor_disc hw.low
    unfold railV
    split
    · exact hh (by assumption)
    intro i hi;omega
  have h₂ := rail_first hs hQ hL hw hj hj' ha hc
  have h₃ : («X»-C a)^surf 6 (u-(w+j)) ∣ V := by
    simp only [map_mul] at hₑ hₓ
    have hx := surf_result (q:=6) (by rw [moved_natDegree,hE])
      (exact_cut (hw.mul hj) hₑ) (exact_cut (hw.mul hj) hₓ)
    have h₀:=moved_resultant (R:=E) a b hD
    rw [hE] at h₀
    change «X»^surf 6 (u-(w+j)) ∣ resultant (moved a b E) (moved a b D) 1 1 at hx
    rw [h₀,hV,taylor_mul] at hx
    rw [←xd_taylor]
    apply prime_X.pow_dvd_of_dvd_mul_left _ _ hx
    rw [X_dvd_iff,taylor_coeff_zero]
    exact hg
  have h₄ := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₁ (railA e l s))
    (pow_dvd_pow_of_dvd h₂ (railB e l s))) (pow_dvd_pow_of_dvd h₃ (railC e l s))
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,mul_comm (surf ..),
    mul_comm (railSide ..),mul_comm (floorDisc e ..)] at h₄
  apply dvd_trans _ h₄
  apply pow_dvd_pow
  omega

end
section
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] {L Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q e l j u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}


def railEdge (e l N x y z:ℕ) (s:Bool) :=
  if s then (e+2)*N+z+(e+2)*y else l*(e*N+x)+e*y

def railHeight (e l N x y z v:ℕ) (s:Bool) :=
  railA e l s*((e-1)*(e*N+2*x))+railB e l s*railEdge e l N x y z s+railC e l s*v

theorem rail_edge {z:ℕ} (hs:s=true → l=1 ∧ L∣Q)
    (hw:weighted Q N (e*N+x)) (hw':weighted L N (l*N+y)) (ha:weighted A N ((e+2)*N+z)) :
    (railFirst e l s Q L A).natDegree≤railEdge e l N x y z s := by
  cases s
  · exact degree_resultant hw' hw
  obtain ⟨rfl,_⟩:=hs rfl
  simpa [railFirst,railEdge] using degree_resultant hw' ha

theorem rail_total {z:ℕ} (hlo:4≤e) (hhi:e≤5) (hll:l≤1) (hs:s=true → l=1 ∧ L∣Q)
    (hQ:Q.natDegree=e) (hL:L.natDegree=l) (ha:A.natDegree≤e+2)
    (hE:E.natDegree=1) (hD:D.natDegree≤1)
    (hq:Q.IsPrimitive) (hl:L.IsPrimitive)
    (he:(e:K)≠0) (hU:U≠0)
    (hw:weighted Q N (e*N+x)) (hw':weighted L N (l*N+y)) (hz:weighted A N ((e+2)*N+z))
    (hV:resultant E D 1 1=G*V) (hv:V≠0)
    (hdisc:polarDisc e Q≠0) (hd':railFirst e l s Q L A≠0)
    (hi:Set.InjOn site ↑I) (hμ:∀i∈I,μ i≤e+2) (hg:∀i∈I,G.eval (site i)≠0)
    (hc:gates I site value μ A (C U*Q))
    (hm:∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*L*E)) (μ i))
    (hd:∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*L*D)) (μ i)) :
    (∑i∈I,railFee e l (μ i) s) ≤ railHeight e l N x y z V.natDegree s+
      railT e l s*(∑i∈I,U.rootMultiplicity (site i)) := by
  have hn : railTest e l s Q (railFirst e l s Q L A) V≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hd')) (pow_ne_zero _ hv)
  let g (i:ι):=railT e l s*U.rootMultiplicity (site i)
  let f (i:ι):=railFee e l (μ i) s-g i
  have hh : (∑i∈I,f i) ≤ (railTest e l s Q (railFirst e l s Q L A) V).natDegree :=
    charge_length hn hi (fun i h =>
      rail_point hlo hhi hll hs (hμ i h) hQ hL ha hE hD hq hl he hU hV (hg i h)
        (hc i h).2.1 (hc i h).2.2 (hm i h) (hd i h))
  rw [railTest,natDegree_mul (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hd'))
    (pow_ne_zero _ hv),natDegree_mul (pow_ne_zero _ hdisc) (pow_ne_zero _ hd'),
    natDegree_pow,natDegree_pow,natDegree_pow] at hh
  have h₆ : (polarDisc e Q).natDegree≤(e-1)*(e*N+2*x) := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega:e≠0)
    exact polarDisc_height (e:=r) hw
  have h₇ := rail_edge hs hw hw' hz
  have htot : (∑i∈I,f i) ≤ railHeight e l N x y z V.natDegree s :=
    hh.trans (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ h₆) (Nat.mul_le_mul_left _ h₇)) (le_refl _))
  have hsum : ∑ i∈I,g i = railT e l s*(∑i∈I,U.rootMultiplicity (site i)) := by rw [mul_sum]
  rw [← hsum]
  refine le_trans ?_ (Nat.add_le_add_right htot _)
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold f;omega
end
section
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] {L Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q e l j u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}


def railBill (e l:ℕ) (s:Bool) (I:Finset ι) (μ:ι→ℕ) (H N:ℕ) :=
  (∑i∈I,railFee e l (μ i) s)+railCap e l s*((e+2)*N) ≤
    railMax e l s*N+railCap e l s*H

private theorem rail_ledger {a f c z r:ℕ} (hlo:4≤e) (hhi:e≤5) (hl:l≤1)
    (hs:s=true → l=1)
    (h:x+f+c≤z+N) (hv:x+y+l*N≤N+z+c) (hp:r≤f)
    (hr:c+v ≤ N+2*(N+z+c-(x+y+l*N)))
    (ht:a≤railHeight e l N x y z v s+railT e l s*r) :
    a+railCap e l s*((e+2)*N)≤railMax e l s*N+railCap e l s*((e+2)*N+z) := by
  interval_cases e <;> interval_cases l <;>cases s <;> norm_num at hs <;>
    norm_num [railHeight,railEdge,railA,railB,railC,railT,railCap,railMax] at hv hr ht ⊢ <;>omega

theorem rail_budget (hlo:4≤e) (hhi:e≤5) (hll:l≤1)
    (hs:s=true → l=1 ∧ L∣Q)
    (hQ:Q.natDegree=e) (hL:L.natDegree=l) (ha:A.natDegree≤e+2)
    (hE:E.natDegree=1) (hD:D.natDegree≤1)
    (hq:Q.IsPrimitive) (hl:L.IsPrimitive)
    (he:(e:K)≠0) (hU:F*G≠0)
    (hB:weighted (C (F*G)*Q) N (H-N)) (hH:(e+2)*N≤H) (hA:weighted A N H)
    (hw:weighted (Q*L*E) N (H+G.natDegree)) (hw':weighted (Q*L*D) N (H+G.natDegree))
    (hne:resultant E D 1 1≠0) (hdiv:G∣resultant E D 1 1)
    (hdisc:polarDisc e Q≠0) (hd':railFirst e l s Q L A≠0)
    (hi:Set.InjOn site ↑I) (hμ:∀i∈I,μ i≤e+2) (hg:∀i∈I,G.eval (site i)≠0)
    (hc:gates I site value μ A (C (F*G)*Q))
    (hm:∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*L*E)) (μ i))
    (hd:∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*L*D)) (μ i))
    (hS:∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree) :
    railBill e l s I μ H N := by
  have hq₀:=hq.ne_zero
  have hl₀:=hl.ne_zero
  have he₀:E≠0 := ne_zero_of_natDegree_gt (by omega:0<E.natDegree)
  have hd₀:D≠0 := by rintro rfl;simp [resultant_zero_right] at hne
  obtain ⟨V,hV⟩:=hdiv
  rw [hV] at hne
  have h₁:=crest_weighted_iff.mpr hB
  have h₂:=crest_weighted_iff.mpr hw
  have h₃:=crest_weighted_iff.mpr hw'
  rw [crest_mul (C_ne_zero.mpr hU) hq₀] at h₁
  rw [crest_mul (mul_ne_zero hq₀ hl₀) he₀,crest_mul hq₀ hl₀] at h₂
  rw [crest_mul (mul_ne_zero hq₀ hl₀) hd₀,crest_mul hq₀ hl₀] at h₃
  have hc₁:=crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at hc₁
  obtain ⟨x,hx⟩:=Nat.exists_eq_add_of_le (crest_floor (N:=N) hq₀)
  obtain ⟨y,hy⟩:=Nat.exists_eq_add_of_le (crest_floor (N:=N) hl₀)
  obtain ⟨z,hz⟩:=Nat.exists_eq_add_of_le hH
  rw [hQ] at hx
  rw [hL] at hy
  have hz' := hz
  rw [Nat.add_mul] at hz'
  have h₀:=crest_floor (N:=N) he₀
  rw [hE,one_mul] at h₀
  have hwE:weighted E N (1*N+(N+z+G.natDegree-(x+y+l*N))) := crest_weighted_iff.mp (by omega)
  have hwD:weighted D N (1*N+(N+z+G.natDegree-(x+y+l*N))) := crest_weighted_iff.mp (by omega)
  have ht := rail_total hlo hhi hll hs hQ hL ha hE hD hq hl he hU (crest_weighted_iff.mp hx.le)
    (crest_weighted_iff.mp hy.le) (show weighted A N ((e+2)*N+z) by rw [←hz];exact hA)
    hV (right_ne_zero_of_mul hne) hdisc hd' hi hμ hg hc hm hd
  have hh:=degree_resultant hwE hwD
  rw [hV,natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)] at hh
  unfold railBill
  rw [hz]
  exact rail_ledger (z:=z) (c:=G.natDegree) hlo hhi hll (fun h=>(hs h).1)
    (by omega) (by omega) hS (by omega) ht

end
end
end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens
set_option backward.isDefEq.respectTransparency true
open Finset Tensor
variable {κ : Type} {I : Finset κ} {μ : κ → ℕ} {H q e l : ℕ} {s:Bool}
set_option maxHeartbeats 2300000
set_option maxRecDepth 25000
private theorem rail_item400 (u:ℕ) (hu:u≤6) :
    fee 6 641 188 12026 354 u ≤ 20634006719633+1366182539366*railFee 4 0 u false := by
  interval_cases u <;> decide +kernel

private theorem rail_price400 (hw:Window I μ (fun _ => 354) H 6 641 188 12026 (354*178305))
    (hi:I.card≤262144) (hl:6*132162≤H) (hm:∀i∈I,μ i≤6)
    (hb:railBill 4 0 false I μ H 132162) : False := by
  change H*12208058150512+512267638558929504720+12855687846592738140 ≤ 525735029702455086654+
    ∑i∈I,fee 6 641 188 12026 354 (μ i) at hw
  have hh := Finset.sum_le_sum (s:=I) fun i h=>rail_item400 (μ i) (hm i h)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh
  change (∑i∈I,railFee 4 0 (μ i) false)+6*(6*132162) ≤ 20*132162+6*H at hb
  omega

private theorem rail_item410 (u:ℕ) (hu:u≤6) :
    fee 6 641 188 12026 354 u ≤ 19413798686577+1356450905612*railFee 4 1 u false := by
  interval_cases u <;> decide +kernel

private theorem rail_price410 (hw:Window I μ (fun _ => 354) H 6 641 188 12026 (354*178305))
    (hi:I.card≤262144) (hl:6*132162≤H) (hm:∀i∈I,μ i≤6)
    (hb:railBill 4 1 false I μ H 132162) : False := by
  change H*12208058150512+512267638558929504720+12855687846592738140 ≤ 525735029702455086654+
    ∑i∈I,fee 6 641 188 12026 354 (μ i) at hw
  have hh := Finset.sum_le_sum (s:=I) fun i h=>rail_item410 (μ i) (hm i h)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh
  change (∑i∈I,railFee 4 1 (μ i) false)+9*(6*132162) ≤ 22*132162+9*H at hb
  omega

private theorem rail_item411 (u:ℕ) (hu:u≤6) :
    fee 6 641 188 12026 354 u ≤ 19544753073386+461548155191*railFee 4 1 u true := by
  interval_cases u <;> decide +kernel

private theorem rail_price411 (hw:Window I μ (fun _ => 354) H 6 641 188 12026 (354*178305))
    (hi:I.card≤262144) (hl:6*132162≤H) (hm:∀i∈I,μ i≤6)
    (hb:railBill 4 1 true I μ H 132162) : False := by
  change H*12208058150512+512267638558929504720+12855687846592738140 ≤ 525735029702455086654+
    ∑i∈I,fee 6 641 188 12026 354 (μ i) at hw
  have hh := Finset.sum_le_sum (s:=I) fun i h=>rail_item411 (μ i) (hm i h)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh
  change (∑i∈I,railFee 4 1 (μ i) true)+26*(6*132162) ≤ 64*132162+26*H at hb
  omega

theorem rail_price4 (hl₀:l≤1) (hs:s=true → l=1)
    (hw:Window I μ (fun _ => 354) H 6 641 188 12026 (354*178305))
    (hi:I.card≤262144) (hl:6*132162≤H) (hm:∀i∈I,μ i≤6)
    (hb:railBill 4 l s I μ H 132162) : False := by
  interval_cases l <;>cases s
  · exact rail_price400 hw hi hl hm hb
  · exact (by have:=hs rfl;omega)
  · exact rail_price410 hw hi hl hm hb
  exact rail_price411 hw hi hl hm hb

private theorem rail_item500 (u:ℕ) (hu:u≤7) :
    fee 7 660 272 10139 297 u ≤ 15926909734182+220755830774*railFee 5 0 u false := by
  interval_cases u <;> decide +kernel

private theorem rail_price500 (hw:Window I μ (fun _ => 297) H 7 660 272 10139 (297*178305))
    (hi:I.card≤262144) (hl:7*132162≤H) (hm:∀i∈I,μ i≤7)
    (hb:railBill 5 0 false I μ H 132162) : False := by
  change H*10709222064496+462112495418305994928+11116169539390095840 ≤ 476221172999323752000+
    ∑i∈I,fee 7 660 272 10139 297 (μ i) at hw
  have hh := Finset.sum_le_sum (s:=I) fun i h=>rail_item500 (μ i) (hm i h)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh
  change (∑i∈I,railFee 5 0 (μ i) false)+24*(7*132162) ≤ 92*132162+24*H at hb
  omega

private theorem rail_item510 (u:ℕ) (hu:u≤7) :
    fee 7 660 272 10139 297 u ≤ 16652250321006+567657850562*railFee 5 1 u false := by
  interval_cases u <;> decide +kernel

private theorem rail_price510 (hw:Window I μ (fun _ => 297) H 7 660 272 10139 (297*178305))
    (hi:I.card≤262144) (hl:7*132162≤H) (hm:∀i∈I,μ i≤7)
    (hb:railBill 5 1 false I μ H 132162) : False := by
  change H*10709222064496+462112495418305994928+11116169539390095840 ≤ 476221172999323752000+
    ∑i∈I,fee 7 660 272 10139 297 (μ i) at hw
  have hh := Finset.sum_le_sum (s:=I) fun i h=>rail_item510 (μ i) (hm i h)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh
  change (∑i∈I,railFee 5 1 (μ i) false)+12*(7*132162) ≤ 33*132162+12*H at hb
  omega

private theorem rail_item511 (u:ℕ) (hu:u≤7) :
    fee 7 660 272 10139 297 u ≤ 17209773999717+296537683129*railFee 5 1 u true := by
  interval_cases u <;> decide +kernel

private theorem rail_price511 (hw:Window I μ (fun _ => 297) H 7 660 272 10139 (297*178305))
    (hi:I.card≤262144) (hl:7*132162≤H) (hm:∀i∈I,μ i≤7)
    (hb:railBill 5 1 true I μ H 132162) : False := by
  change H*10709222064496+462112495418305994928+11116169539390095840 ≤ 476221172999323752000+
    ∑i∈I,fee 7 660 272 10139 297 (μ i) at hw
  have hh := Finset.sum_le_sum (s:=I) fun i h=>rail_item511 (μ i) (hm i h)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh
  change (∑i∈I,railFee 5 1 (μ i) true)+22*(7*132162) ≤ 61*132162+22*H at hb
  omega

theorem rail_price5 (hl₀:l≤1) (hs:s=true → l=1)
    (hw:Window I μ (fun _ => 297) H 7 660 272 10139 (297*178305))
    (hi:I.card≤262144) (hl:7*132162≤H) (hm:∀i∈I,μ i≤7)
    (hb:railBill 5 l s I μ H 132162) : False := by
  interval_cases l <;>cases s
  · exact rail_price500 hw hi hl hm hb
  · exact (by have:=hs rfl;omega)
  · exact rail_price510 hw hi hl hm hb
  exact rail_price511 hw hi hl hm hb

end Aster71.Plane.Cramer.Lens
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
section
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {k : Type} [Field k] {P₀ : k[X][X]} {d l q e r c N : ℕ} {L Q R : (Frozen k)[X][X]}
    {U G : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
variable {E D : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
open QuadTaylor.Singular.Fine.Arrow.Origin
set_option maxHeartbeats 2800000
set_option maxRecDepth 25000
theorem rail_side {K : Type} [Field K] {Q R A : (Polynomial K)[X]} (hp:Q.natDegree=e)
    (hl:R.natDegree=l) (hll:l≤1) (hf:R.IsPrimitive) (ha:A.natDegree≤e+2)
    (hr:IsRelPrime Q A) :
    ∃s:Bool,(s=true → l=1 ∧ R∣Q) ∧ railFirst e l s Q R A≠0 := by
  by_cases h:IsRelPrime R Q
  · refine ⟨false,by simp,?_⟩
    have hh := Koala29.Contact.resultant_ne_of_relPrime hf.ne_zero h hp.le
    rw [hl] at hh
    exact hh
  have h1:l=1 := by
    by_contra! ht
    have hi : IsUnit R := by
      have hz : R.natDegree=0 := by omega
      have hx := eq_C_of_natDegree_eq_zero hz
      rw [hx]
      apply isUnit_C.mpr
      exact hf _ (by rw [←hx])
    exact h (fun _ he _=>isUnit_of_dvd_unit he hi)
  rw [h1] at hl
  have hd : R∣Q := by
    by_contra hn
    exact h ((line_prim_irred hl hf).isRelPrime_iff_not_dvd.mpr hn)
  have hh := Koala29.Contact.resultant_ne_of_relPrime hf.ne_zero (hr.of_dvd_left hd) ha
  rw [hl] at hh
  exact ⟨true,fun _=>⟨h1,hd⟩,hh⟩

theorem rail_main [Infinite k] [CharP k 2130706433] (N:ℕ)
    (hlo:4≤e) (hhi:e≤5)
    (hp : (fixedPlane k P₀).natDegree=e)
    (hr:R.natDegree=l) (hll:l≤1) (hfr:R.IsPrimitive)
    (ha : (polar k A).natDegree≤e+2) (hB : polar k B=C U*fixedPlane k P₀)
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hprim : IsRelPrime (polar k A) (polar k B))
    (hU : U≠0) (hH : (e+2)*N≤ altitude N (law A B))
    (hw : weighted (polar k B) N (altitude N (law A B)-N))
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤e+2)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE : swing σ U (polar k A)=fixedPlane k P₀*R*E)
    (hD : swing τ U (polar k A)=fixedPlane k P₀*R*D)
    (he:E.natDegree=1) (hd:D.natDegree≤1) (hne : resultant E D 1 1≠0)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    ∃s:Bool,(s=true → l=1) ∧ railBill e l s I μ (altitude N (law A B)) N := by
  have hq' : IsRelPrime (fixedPlane k P₀) (polar k A) :=
    by
      have hdv:fixedPlane k P₀ ∣ polar k B := by rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
      intro t ht hx
      exact hprim hx (dvd_trans ht hdv)
  obtain ⟨s,hs,hs'⟩:=rail_side hp hr hll hfr ha hq'
  have he₅ : (e:Frozen k)≠0 := small_degree (by omega) (by omega)
  obtain ⟨hf,hdr,_⟩ := simple_axis (by omega) hp he₅ hk
  have hfq:=hf.mul hfr
  have hqd : (fixedPlane k P₀*R).natDegree=e+l := by
    rw [natDegree_mul hf.ne_zero hfr.ne_zero,hp,hr]
  have ha': (polar k A).natDegree≤7 := by omega
  obtain ⟨F,G,rfl,hg⟩ := extract_constants U hU
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i h => center_contact_pow (ht i h)
  rw [hB] at hc hw
  have hu := scalar_places hU hi (fun i _ => hg _)
  rw [←natDegree_map (Aster71.Plane.Cramer.incl k) (p:=F)] at hu
  obtain ⟨L,hL,rfl⟩ := tile_trim hσ hfq hU hE
  obtain ⟨M,hM,rfl⟩ := tile_trim hτ hfq hU hD
  rw [resultant_C_mul_left,resultant_C_mul_right] at hne
  rw [natDegree_C_mul (left_ne_zero_of_mul hU)] at he hd
  obtain ⟨hl,hW,hM₁⟩ := surf_normal N hσ ha' hqd hB hL hfq.ne_zero ht
  obtain ⟨hm,hZ,hM₂⟩ := surf_normal N hτ ha' hqd hB hM hfq.ne_zero ht
  have hv : Flux.Wedge (fixedPlane k P₀*R*L) (fixedPlane k P₀*R*M) G := by
    intro i j
    rw [←hL,←hM,swing,swing]
    simp only [coeff_sub,coeff_C_mul]
    set «Y»:=(polar k A).map (mapRingHom σ)
    set «Z»:=(polar k A).map (mapRingHom τ)
    refine ⟨G*tilePair «Y» «Z» i j-(G.map σ)*tilePair (polar k A) «Z» i j-
      (G.map τ)*tilePair «Y» (polar k A) i j,?_⟩
    unfold tilePair
    ring


  have hg' := (hv.strip hfq (right_ne_zero_of_mul hU)).result he.le
  rw [pow_one] at hg'
  exact ⟨s,fun h=>(hs h).1,rail_budget hlo hhi hll hs hp hr ha he hd hf hfr he₅ hU hw hH
    (numerator_weight A B N) hW hZ (right_ne_zero_of_mul (right_ne_zero_of_mul hne)) hg'
    hdr hs' hi' hμ (fun i _=>hg _) hc hM₁ hM₂ hu⟩

end
section
set_option synthInstance.maxSize 4096
open Polynomial Finset Koala29.Contact.Syl
variable {d u w p t : ℕ} {s : Bool}
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000
def weirA (d : ℕ) := if d=6 then 5 else 11
def weirB (d : ℕ) := if d=6 then 0 else 2
def weirC (_d : ℕ) := 2
def weirT (d : ℕ) := if d=6 then 11 else 27
def weirM (d : ℕ) := if d=6 then 3 else 7

def weirFee (d u : ℕ) :=
  if d=6 then [0,0,2,7,17,27,37].getD u 0
  else [0,0,2,12,25,47,69,91].getD u 0

def weirExtra (d p : ℕ) :=
  if 2≤p ∧ p+2≤d-4 then min (4*weirB d) (weirB d+weirM d) else weirB d+weirM d

def weirR (d u w p t : ℕ) (s : Bool) :=
  weirB d*(floorDisc (d-4) p 0) +
    (if s=true ∧ t=0 ∧ u=w+p+1 then weirExtra d p else 0)

private theorem weir_table (s b : Bool) :
    ∀d : Fin 8, 6≤d.val → ∀u : Fin 9, u.val≤d.val →
    ∀w : Fin 3, ∀p : Fin 5, p.val≤d.val-4 →
    (s=false → w.val=1) →
    (b=true → u.val≤w.val+p.val+1) →
    (s=true → b=true → u.val=w.val+p.val+1 → 1≤p.val ∧ p.val+1≤d.val-4) →
    let t := if b then 0 else max 1 (u.val-1-w.val-p.val)
    weirFee d u ≤ weirA d * forkQ w s + weirR d u w p t s +
      weirC d * (p.val*(u.val-w.val)) + weirT d*t := by
  cases s <;> cases b <;> decide +kernel

theorem weir_bound (hd : 6≤d) (hd' : d≤7) (hu : u≤d)
    (hw : w≤2) (hp : p≤d-4) (hs : s=false → w=1)
    (ht : u-1≤t+(w+p))
    (hv : s=true → t=0 → u=w+p+1 → 1≤p ∧ p+1≤d-4) :
    weirFee d u ≤ weirA d * forkQ w s + weirR d u w p t s +
      weirC d * (p*(u-w)) + weirT d*t := by
  have h (b : Bool) := weir_table s b ⟨d,by omega⟩ hd ⟨u,by omega⟩ hu ⟨w,by omega⟩ ⟨p,by omega⟩ hp hs
  dsimp only at h
  by_cases hz : t=0
  · rw [hz]
    exact h true (fun _ => by omega) (fun a _ => hv a hz)
  have h₁ := h false (by simp) (by simp)
  simp only [weirR,Bool.false_eq_true,if_false,show max 1 (u-1-w-p)≠0 by omega,hz,
    false_and,and_false] at h₁ ⊢
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end
section
open Polynomial Finset Koala29.Contact.Syl
section
variable {K : Type} [Field K] {P R Q A : (Polynomial K)[X]} {e d n w u p t N H x y m : ℕ}
    {U F G : (Polynomial K)} {a b : K} {s : Bool}
open scoped Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 22000
theorem weir_active (hp : ExactAt R p) (hv : vertical_order R (p+1))
    (hr : R.natDegree≤d-4) (hf : ¬ C «X» ∣ R) :
    1≤p ∧ p+1≤d-4 := by
  refine ⟨?_,vertical_cap hr hf hv⟩
  by_contra! h
  apply hp.high
  intro j
  by_cases hj : j=0
  · rw [hj,show p+1-0=1 by omega,pow_one]
    exact hv 0 (by omega)
  simp [show p+1-j=0 by omega]

theorem weir_heavy (hp : ExactAt R p) (hb : heavy R p)
    (hr : R.natDegree≤d-4) (hf : ¬ C «X» ∣ R) :
    2≤p ∧ p+2≤d-4 := by
  refine ⟨?_,vertical_cap hr hf hb.2.1⟩
  by_contra! hm
  apply hp.high
  intro i
  by_cases hi : i=0
  · have he := hb.2.2
    rw [show p-1=0 by omega] at he
    rw [hi]
    exact dvd_trans (pow_dvd_pow _ (by omega)) he
  by_cases hi' : i<p+1
  · rw [show p+1-i=1 by omega,pow_one]
    exact hb.2.1 i (by omega)
  rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
  exact one_dvd _

theorem weir_order_r (hd : 6≤d) (hr : R.natDegree=d-4)
    (he : ((d-4:ℕ):K)≠0) (hf : R.IsPrimitive)
    (hp : ExactAt (moved a b R) p)
    (hs : s=true → Sharp (moved a b Q) w)
    (hv : s=true → U.rootMultiplicity a=0 → u=w+p+1 →
      vertical_order (moved a b R) (p+1)) :
    («X»-C a)^(weirR d u w p (U.rootMultiplicity a) s -
      (if boundPoint (Q*R) R U a b u then weirM d else 0)) ∣
      (polarDisc (d-4) R)^(weirB d) := by
  have hr' : (moved a b R).natDegree≤d-4 := by rw [moved_natDegree,hr]
  have hf' := prim_moved hf a b
  have hh : (moved a b R).natDegree=d-4 := by rw [moved_natDegree,hr]
  obtain ⟨e,h₀⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d-4≠0)
  rw [Nat.succ_eq_add_one] at h₀
  rw [h₀] at he hr
  rw [←xd_taylor,taylor_pow,weirR,h₀,←polarDisc_moved a b hr he]
  split
  · rename_i hj
    obtain ⟨h₁,h₂,h₃⟩ := hj
    have hV := hv h₁ h₂ h₃
    obtain ⟨h₄,h₅⟩ := weir_active hp hV hr' hf'
    by_cases hb : heavy (moved a b R) p
    · have h₆ := weir_heavy hp hb hr' hf'
      have hx := pow_dvd_pow_of_dvd (polarDisc_heavy h₆.1 (by omega : p<e) hb) (weirB d)
      rw [←pow_mul,mul_comm _ (weirB d),mul_add,mul_comm _ 4] at hx
      rw [weirExtra,if_pos h₆,fork_check (by omega) (by omega)]
      exact (pow_dvd_pow _ (by omega)).trans hx
    have hreg : regular (moved a b R) (p+1) :=
      ⟨by omega,by simpa using hp.low,hV,hp.high,by simpa using hb⟩
    have hbound : boundPoint (Q*R) R U a b u :=
      along_sharp (hs h₁) ⟨h₂,by rw [show u-w=p+1 by omega];exact hreg⟩
    have hx := pow_dvd_pow_of_dvd (floor_disc (e:=e) hp.low hV) (weirB d)
    rw [←pow_mul,mul_comm _ (weirB d),fork_ceil (by omega) (by omega) h₄,mul_add,mul_one] at hx
    rw [if_pos hbound]
    apply dvd_trans _ hx
    apply pow_dvd_pow
    unfold weirExtra
    split <;> omega
  simp only [add_zero]
  have hx := pow_dvd_pow_of_dvd (floor_disc (e:=e) hp.low
    (show vertical_order (moved a b R) 0 from fun i hi => by omega)) (weirB d)
  rw [←pow_mul,mul_comm _ (weirB d)] at hx
  exact (pow_dvd_pow _ (Nat.sub_le ..)).trans hx

end
section
variable {K : Type} [Field K] {E R Q A : (Polynomial K)[X]} {e d n w u p t N H x y m : ℕ}
    {U F G : (Polynomial K)} {a b : K} {s : Bool}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
def weirTest (d : ℕ) (Q R E : (Polynomial K)[X]) :=
  (polarDisc 2 Q)^(weirA d)*(polarDisc (d-4) R)^(weirB d)*
    (resultant R E (d-4) (d-2))^(weirC d)

theorem weir_order (hd : 6≤d) (hd' : d≤7) (hu : u≤d)
    (hQ : Q.natDegree=2) (hR : R.natDegree=d-4) (hE : E.natDegree≤d-2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((d-4:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : U≠0)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hv : vertical_order (moved a b (C U*(Q*R))) u)
    (hD : Koala29.Contact.Syl.ordinary (moved a b (Q*E)) u) :
    («X»-C a)^(weirFee d u-(weirT d*U.rootMultiplicity a+
      (if boundPoint (Q*R) R U a b u then weirM d else 0))) ∣ weirTest d Q R E := by
  obtain ⟨w,s,hw,hw',hs,hs',h₁⟩ := fork_order_q hQ he' hq a b
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hr)
  rw [moved_natDegree,hR] at hp'
  rw [map_mul,moved_cast,map_mul] at hB hv
  have ht := exact_le (hw'.mul hp) (ordinary_scalar hU hB)
  have hh (h : s=true) (hz : U.rootMultiplicity a=0) (hn : u=w+p+1) :
      vertical_order (moved a b R) (p+1) := by
    refine vertical_sharp (hs' h) ?_
    rw [show w+(p+1)=u by omega]
    exact vertical_scalar hU hv hz
  have h₂ := weir_order_r hd hR he hr hp hs' hh
  have h₃ : («X»-C a)^(p*(u-w)) ∣ resultant R E (d-4) (d-2) := by
    have hx := moved_resultant (R:=R) a b hE
    rw [hR] at hx
    rw [←xd_taylor,←hx]
    rw [map_mul] at hD
    exact order_resultant hp' hp.low (exact_cut hw' hD)
  have hg (h : s=true) (hz : U.rootMultiplicity a=0) (hn : u=w+p+1) :
      1≤p ∧ p+1≤d-4 :=
    weir_active hp (hh h hz hn) (by rw [moved_natDegree,hR]) (prim_moved hr a b)
  have hfee := weir_bound hd hd' hu hw hp' hs (by omega : u-1≤U.rootMultiplicity a+(w+p)) hg
  have h₄ := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₁ (weirA d)) h₂)
    (pow_dvd_pow_of_dvd h₃ (weirC d))
  rw [←pow_mul,←pow_mul,←pow_add,←pow_add,mul_comm (forkQ w s),mul_comm (p*(u-w))] at h₄
  exact (pow_dvd_pow _ (by omega)).trans h₄

end
section
variable {K : Type} [Field K] {E R Q A : (Polynomial K)[X]} {d N H x y z m : ℕ} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def weirHeight (d N x y z : ℕ) :=
  weirA d * (2*N+2*x) + weirB d * ((d-5)*((d-4)*N+2*y)) +
    weirC d * ((d-4)*((d-2)*N+z)+(d-2)*y)

theorem weir_total (hd : 6≤d) (hd' : d≤7)
    (hQ : Q.natDegree=2) (hR : R.natDegree=d-4) (hE : E.natDegree≤d-2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((d-4:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : U≠0)
    (hw : weighted Q N (2*N+x)) (hw' : weighted R N ((d-4)*N+y))
    (hw'' : weighted E N ((d-2)*N+z))
    (hrel : IsRelPrime R E) (hdisc : polarDisc (d-4) R≠0) (hdisc' : polarDisc 2 Q≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤d)
    (hc : gates I site value μ A (C U*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i)) :
    let J := I.filter fun i => boundPoint (Q*R) R U (site i) (value i) (μ i)
    (∑i∈I,weirFee d (μ i)) ≤ weirHeight d N x y z+
      weirT d*(∑i∈I,U.rootMultiplicity (site i))+weirM d*J.card := by
  have hv := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree) hE hrel
  rw [hR] at hv
  have hn : weirTest d Q R E≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hdisc') (pow_ne_zero _ hdisc)) (pow_ne_zero _ hv)
  let s (i : ι) := weirT d*U.rootMultiplicity (site i)
  let t (i : ι) := if boundPoint (Q*R) R U (site i) (value i) (μ i) then weirM d else 0
  let f (i : ι) := weirFee d (μ i) - (s i+t i)
  have hh : (∑i∈I,f i) ≤ (weirTest d Q R E).natDegree :=
    charge_length hn hi (fun i h =>
      weir_order hd hd' (hμ i h) hQ hR hE hq hr he he' hU
        (hc i h).2.1 (vertical_contact (hc i h).2.2) (hm i h))
  rw [weirTest,natDegree_mul (mul_ne_zero (pow_ne_zero _ hdisc') (pow_ne_zero _ hdisc))
    (pow_ne_zero _ hv),natDegree_mul (pow_ne_zero _ hdisc') (pow_ne_zero _ hdisc),
    natDegree_pow,natDegree_pow,natDegree_pow] at hh
  have h₅ := degree_resultant hw' hw''
  have h₆ : (polarDisc (d-4) R).natDegree ≤ (d-5)*((d-4)*N+2*y) := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d-4≠0)
    rw [hr] at hw'
    rw [hr,show d-5=r by omega]
    exact polarDisc_height (e:=r) hw'
  have h₇ : (polarDisc 2 Q).natDegree ≤ 2*N+2*x := by
    simpa only [one_mul] using polarDisc_height (e:=1) hw
  have htot : (∑i∈I,f i) ≤ weirHeight d N x y z :=
    hh.trans (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ h₇) (Nat.mul_le_mul_left _ h₆))
      (Nat.mul_le_mul_left _ h₅))
  have hs : ∑ i∈I,s i = weirT d*(∑ i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum]
  have ht : ∑ i∈I,t i = weirM d*(I.filter fun i =>
      boundPoint (Q*R) R U (site i) (value i) (μ i)).card := by
    unfold t
    rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]
  dsimp only
  rw [← hs,← ht]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right htot _) _)
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold f;omega

end
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 26000
def weirCost (d : ℕ) := weirT d+(d-4)*weirC d

def weirBill (I : Finset ι) (μ : ι→ℕ) (d H N m : ℕ) :=
  (∑i∈I,weirFee d (μ i))+weirCost d*(d*N) ≤
    weirHeight d N 0 0 0+weirT d*N+weirCost d*H+weirM d*m

theorem weir_ledger (hd : 6≤d) (hd' : d≤7)
    (hQ : Q.natDegree=2) (hR : R.natDegree=d-4)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((d-4:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : F*G≠0)
    (hB : weighted (C (F*G)*(Q*R)) N (H-N)) (hH : d*N≤H)
    (hD : weighted (Q*E) N (H+G.natDegree))
    (hn : Q*E≠0) (hl : (Q*E).natDegree≤d)
    (hrel : IsRelPrime R E) (hdisc : polarDisc (d-4) R≠0) (hdisc' : polarDisc 2 Q≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤d)
    (hc : gates I site value μ A (C (F*G)*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree)
    (hJ : (I.filter fun i =>
      boundPoint (Q*R) R (F*G) (site i) (value i) (μ i)).card ≤ m+(d-4)*G.natDegree) :
    weirBill I μ d H N m := by
  have hq₀ := left_ne_zero_of_mul hn
  have he₀ := right_ne_zero_of_mul hn
  have hr₀ := ne_zero_of_natDegree_gt (by omega : 0<R.natDegree)
  rw [natDegree_mul hq₀ he₀,hQ] at hl
  have h₁ := crest_weighted_iff.mpr hB
  have h₂ := crest_weighted_iff.mpr hD
  rw [crest_mul (C_ne_zero.mpr hU) (mul_ne_zero hq₀ hr₀),crest_mul hq₀ hr₀] at h₁
  rw [crest_mul hq₀ he₀] at h₂
  have h₃ := crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq₀)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr₀)
  rw [hQ] at hx
  rw [hR] at hy
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hH
  have hw : weighted E N ((d-2)*N+(z+G.natDegree-x)) := by
    apply crest_weighted_iff.mp
    interval_cases d <;> omega
  have ht := weir_total hd hd' hQ hR (by omega : E.natDegree≤d-2)
    hq hr he he' hU (crest_weighted_iff.mp hx.le) (crest_weighted_iff.mp hy.le)
    hw hrel hdisc hdisc' hi hμ hc hm
  dsimp only at ht
  unfold weirBill
  interval_cases d <;> norm_num [weirHeight,weirA,weirB,weirCost,weirC,weirT,weirM] at ht ⊢ <;> omega

end
end
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e r c N : ℕ} {Q R : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem protected_weir [Infinite k] [CharP k 2130706433] (N : ℕ)
    (hd : 6≤d) (hd' : d≤7) (he : e+2=d)
    (hp : (fixedPlane k P₀).natDegree=e)
    (hsplit : fixedPlane k P₀=Q*R) (hqd : Q.natDegree=2)
    (hQ : Q∣angular k A B e) (ha : (polar k A).natDegree≤d)
    (h : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : IsRelPrime R (angular k A B e))
    (hr : IsRelPrime (polar k A) (polar k B))
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hx : X₀≠0) (hU : U≠0)
    (hH : d*N≤ altitude N (law A B)) (hw : weighted (polar k B) N (altitude N (law A B)-N))
    (hi : Set.InjOn site ↑I) (hs : I.card≤2*N)
    (hμ : ∀i∈I,μ i≤d)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := fixedPlane k P₀
    ∃ q : (Frozen k)[X], q≠0 ∧ q∣resultant P (polar k A) e d ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative e (e-1)) q ∧
      IsCoprime U q ∧ IsCoprime (X₀.map (Aster71.Plane.Cramer.incl k)) q ∧
      weirBill I μ d (altitude N (law A B)) N (min q.natDegree (2*N)) := by
  have hpn := ne_zero_of_natDegree_gt (by omega : 0<(fixedPlane k P₀).natDegree)
  have hp' := hpn
  rw [hsplit] at hp'
  have hrd : R.natDegree=d-4 := by
    have h₀ := hp
    rw [hsplit,natDegree_mul (left_ne_zero_of_mul hp') (right_ne_zero_of_mul hp'),hqd] at h₀
    omega
  obtain ⟨hf,_,hk'⟩ := simple_axis (by omega) hp (small_degree (by omega) (by omega)) hk
  have he' : ((d-4:ℕ):Frozen k)≠0 := small_degree (by omega) (by omega)
  have hks : IsRelPrime R R.derivative := by rw [hsplit] at hk;exact relay_simple hk
  obtain ⟨hfr,hdr,_⟩ := simple_axis (by omega) hrd he' hks
  have h₀ : Q∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_right Q R
  have h₁ : R∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_left R Q
  have h₂ : fixedPlane k P₀∣polar k B := by rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hks' : IsRelPrime Q Q.derivative := by
    rw [hsplit,mul_comm Q R] at hk
    exact relay_simple hk
  have he₂ : ((2:ℕ):Frozen k)≠0 := small_degree Dp Dp
  obtain ⟨hfq,hdq,_⟩ := simple_axis (by decide : 2≤2) hqd he₂ hks'
  have hr' : IsRelPrime R (polar k A) := fun _ h h' => hr h' (h.trans (h₁.trans h₂))
  have hr'' := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree) ha hr'
  rw [hrd] at hr''
  obtain ⟨F,G,rfl,hg⟩ := extract_constants U hU
  obtain ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,h₇⟩ := protected_part N (by omega) hp hpn hf hsplit
    hrd (by omega) hQ ha h hb hB hn hr'' hk' hx hU hi hs ht
  refine ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,?_⟩
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i h => center_contact_pow (ht i h)
  rw [hB,hsplit] at hc hw
  rw [hsplit] at h₇
  have hu := scalar_places hU hi (fun i _ => hg _)
  rw [←natDegree_map (Aster71.Plane.Cramer.incl k) (p:=F)] at hu
  obtain ⟨«Z»,V,hz,hZ,hW,hM⟩ := angle_normal ha hB e N ht
  obtain ⟨E,rfl,hE,hrel⟩ := extract_angle hfq (by omega : 0<R.natDegree) hz hQ hn
  exact weir_ledger hd hd' hqd hrd hfq hfr he' he₂ hU hw hH hW hE hZ hrel hdr hdq
    hi' hμ hc hM hu h₇

end
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 25000
section
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] {L Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q e l j u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}


def thirdFee (u:ℕ) := [0,0,3,9,19,39,59,80].getD u 0
def thirdCost (w p u:ℕ) (s t:Bool) :=
  5*floorDisc 3 w (cordV s w)+3*floorDisc 2 p (cordV t p)+3*(p*(u-w))

theorem third_table (s t b:Bool) : ∀u:Fin 8,∀w:Fin 4,∀p:Fin 3,
    cordV s w≤3 → cordV t p≤2 → (s=false → 1≤w.val) → (t=false → 1≤p.val) →
    (b=true → u.val≤w.val+p.val+1) → (s=true → t=true → b=true → u.val≤w.val+p.val) →
    thirdFee u ≤ thirdCost w p u s t+20*(if b then 0 else max 1 (u.val-1-w.val-p.val)) := by
  cases s <;> cases t <;> cases b <;> decide +kernel

theorem third_bound {v:Bool} (hd:u≤7)
    (hw:cordV s w≤3) (hp:cordV v p≤2) (hs:s=false→1≤w) (hv:v=false→1≤p)
    (ht:u-1≤t+(w+p)) (hk:s=true→v=true→t=0→u≤w+p) :
    thirdFee u≤thirdCost w p u s v+20*t := by
  have hw' : w≤3:=by unfold cordV at hw;split at hw <;>omega
  have hp' : p≤2:=by unfold cordV at hp;split at hp <;>omega
  have h (b:Bool):=third_table s v b ⟨u,by omega⟩ ⟨w,by omega⟩ ⟨p,by omega⟩ hw hp hs hv
  dsimp only at h
  by_cases hz:t=0
  · rw [hz];exact h true (fun _=>by omega) (fun a b _=>hk a b hz)
  exact (h false (by simp) (by simp)).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left 20 (by simp;omega)) _)

def thirdTest (Q R E:(Polynomial K)[X]) :=
  (polarDisc 3 Q)^5*(polarDisc 2 R)^3*(resultant R E 2 4)^3

theorem third_order (hu:u≤7)
    (hQ:Q.natDegree=3) (hR:R.natDegree=2) (hE:E.natDegree≤4)
    (hq:Q.IsPrimitive) (hr:R.IsPrimitive)
    (he:((2:ℕ):K)≠0) (he':((3:ℕ):K)≠0) (hU:U≠0)
    (hB:Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hv:vertical_order (moved a b (C U*(Q*R))) u)
    (hD:Koala29.Contact.Syl.ordinary (moved a b (Q*E)) u) :
    («X»-C a)^(thirdFee u-20*U.rootMultiplicity a)∣thirdTest Q R E := by
  obtain ⟨w,hw,hw'⟩:=pick_exact (moved_full a b hq)
  obtain ⟨p,hp,hp'⟩:=pick_exact (moved_full a b hr)
  obtain ⟨s,hk,hs,hsh,hv₁⟩:=cord_exact (e:=3) hw (prim_moved hq a b) (by rw [moved_natDegree,hQ])
  obtain ⟨l,hj,hl,hlh,hv₂⟩:=cord_exact (e:=2) hp (prim_moved hr a b) (by rw [moved_natDegree,hR])
  rw [map_mul,moved_cast,map_mul] at hB hv
  have ht:=exact_le (hw.mul hp) (ordinary_scalar hU hB)
  have hm (a':s=true) (b':l=true) (c:U.rootMultiplicity a=0) : u≤w+p:=by
    by_contra! hh
    exact ((hsh a').mul (hlh b')).top (X_dvd_iff.mp (vertical_scalar hU hv c (w+p) hh))
  have h₁ : («X»-C a)^(floorDisc 3 w (cordV s w))∣polarDisc 3 Q := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=2) hQ he']
    exact floor_disc hw.low hv₁
  have h₂ : («X»-C a)^(floorDisc 2 p (cordV l p))∣polarDisc 2 R := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=1) hR he]
    exact floor_disc hp.low hv₂
  have h₃ : («X»-C a)^(p*(u-w))∣resultant R E 2 4 := by
    have hx:=moved_resultant (R:=R) a b hE
    rw [hR] at hx
    rw [←xd_taylor,←hx]
    rw [map_mul] at hD
    rw [moved_natDegree,hR] at hp'
    exact order_resultant hp' hp.low (exact_cut hw hD)
  have hh:=third_bound hu hk hj hs hl (by omega:u-1≤U.rootMultiplicity a+(w+p)) hm
  unfold thirdCost at hh
  have hh':=mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₁ 5) (pow_dvd_pow_of_dvd h₂ 3))
    (pow_dvd_pow_of_dvd h₃ 3)
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,mul_comm (p*(u-w))] at hh'
  exact (pow_dvd_pow _ (by omega)).trans hh'

end
section
set_option synthInstance.maxSize 4096
variable {K : Type} [Field K] {L Q R A E D : (Polynomial K)[X]} {F G U V : (Polynomial K)}
    {q e l j u w p t v N H x y : ℕ} {s : Bool} {a b:K}
    {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}


def thirdBill (I:Finset ι) (μ:ι→ℕ) (H N:ℕ) :=
  (∑i∈I,thirdFee (μ i))+26*(7*N)≤80*N+26*H

theorem third_budget (hQ:Q.natDegree=3) (hR:R.natDegree=2)
    (hq:Q.IsPrimitive) (hr:R.IsPrimitive)
    (he:((2:ℕ):K)≠0) (he':((3:ℕ):K)≠0) (hU:F*G≠0)
    (hB:weighted (C (F*G)*(Q*R)) N (H-N)) (hH:7*N≤H)
    (hD:weighted (Q*E) N (H+G.natDegree))
    (hn:Q*E≠0) (hl:(Q*E).natDegree≤7)
    (hrel:IsRelPrime R E) (hdisc:polarDisc 2 R≠0) (hdisc':polarDisc 3 Q≠0)
    (hi:Set.InjOn site ↑I) (hμ:∀i∈I,μ i≤7)
    (hc:gates I site value μ A (C (F*G)*(Q*R)))
    (hm:∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i))
    (hS:∑i∈I,(F*G).rootMultiplicity (site i)≤F.natDegree) :
    thirdBill I μ H N := by
  have hq₀:=hq.ne_zero
  have hr₀:=hr.ne_zero
  have he₀:=right_ne_zero_of_mul hn
  rw [natDegree_mul hq₀ he₀,hQ] at hl
  have h₁:=crest_weighted_iff.mpr hB
  have h₂:=crest_weighted_iff.mpr hD
  rw [crest_mul (C_ne_zero.mpr hU) (mul_ne_zero hq₀ hr₀),crest_mul hq₀ hr₀] at h₁
  rw [crest_mul hq₀ he₀] at h₂
  have h₃:=crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃
  obtain ⟨x,hx⟩:=Nat.exists_eq_add_of_le (crest_floor (N:=N) hq₀)
  obtain ⟨y,hy⟩:=Nat.exists_eq_add_of_le (crest_floor (N:=N) hr₀)
  rw [hQ] at hx
  rw [hR] at hy
  obtain ⟨z,hz⟩:=Nat.exists_eq_add_of_le hH
  have hw:weighted E N (4*N+(z+G.natDegree)):=crest_weighted_iff.mp (by omega)
  have hwq:=crest_weighted_iff.mp hx.le
  have hwr:=crest_weighted_iff.mp hy.le
  have hE:E.natDegree≤4:=by omega
  have hv:=Koala29.Contact.resultant_ne_of_isRelPrime (by omega:0<R.natDegree) hE hrel
  rw [hR] at hv
  have h₀:thirdTest Q R E≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hdisc') (pow_ne_zero _ hdisc)) (pow_ne_zero _ hv)
  let f:=fun i=>thirdFee (μ i)-20*(F*G).rootMultiplicity (site i)
  have hh:(∑i∈I,f i)≤(thirdTest Q R E).natDegree:=charge_length h₀ hi
    (fun i h=>third_order (hμ i h) hQ hR hE hq hr he he' hU
      (hc i h).2.1 (vertical_contact (hc i h).2.2) (hm i h))
  rw [thirdTest,natDegree_mul (mul_ne_zero (pow_ne_zero _ hdisc') (pow_ne_zero _ hdisc))
    (pow_ne_zero _ hv),natDegree_mul (pow_ne_zero _ hdisc') (pow_ne_zero _ hdisc),
    natDegree_pow,natDegree_pow,natDegree_pow] at hh
  have h₅:=degree_resultant hwr hw
  have h₆:=polarDisc_height (e:=1) hwr
  have h₇:=polarDisc_height (e:=2) hwq
  have h₈:(∑i∈I,thirdFee (μ i))≤(∑i∈I,f i)+20*(∑i∈I,(F*G).rootMultiplicity (site i)):=by
    rw [mul_sum,←sum_add_distrib]
    exact sum_le_sum fun i _=>by unfold f;omega
  norm_num at h₆ h₇
  unfold thirdBill
  omega

end
end
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e r c N : ℕ} {Q R : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem third_main [Infinite k] [CharP k 2130706433] (N : ℕ)
    (hd : 7≤d) (hd' : d≤7) (he : e+2=d)
    (hp : (fixedPlane k P₀).natDegree=e)
    (hsplit : fixedPlane k P₀=Q*R) (hqd : Q.natDegree=3)
    (hQ : Q∣angular k A B e) (ha : (polar k A).natDegree≤d)
    (h : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : IsRelPrime R (angular k A B e))
    (hr : IsRelPrime (polar k A) (polar k B))
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hU : U≠0)
    (hH : d*N≤ altitude N (law A B)) (hw : weighted (polar k B) N (altitude N (law A B)-N))
    (hi : Set.InjOn site ↑I)
    (hμ : ∀i∈I,μ i≤d)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    thirdBill I μ (altitude N (law A B)) N := by
  have hd7:d=7:=by omega
  have hpn := ne_zero_of_natDegree_gt (by omega : 0<(fixedPlane k P₀).natDegree)
  have hp' := hpn
  rw [hsplit] at hp'
  have hrd : R.natDegree=2 := by
    have h₀ := hp
    rw [hsplit,natDegree_mul (left_ne_zero_of_mul hp') (right_ne_zero_of_mul hp'),hqd] at h₀
    omega
  obtain ⟨hf,_,hk'⟩ := simple_axis (by omega) hp (small_degree (by omega) (by omega)) hk
  have he' : ((2:ℕ):Frozen k)≠0 := small_degree (by omega) (by omega)
  have hks : IsRelPrime R R.derivative := by rw [hsplit] at hk;exact relay_simple hk
  obtain ⟨hfr,hdr,_⟩ := simple_axis (by omega) hrd he' hks
  have h₀ : Q∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_right Q R
  have h₁ : R∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_left R Q
  have h₂ : fixedPlane k P₀∣polar k B := by rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hks' : IsRelPrime Q Q.derivative := by
    rw [hsplit,mul_comm Q R] at hk
    exact relay_simple hk
  have he₂ : ((3:ℕ):Frozen k)≠0 := small_degree Dp Dp
  obtain ⟨hfq,hdq,_⟩ := simple_axis (by decide : 2≤3) hqd he₂ hks'
  obtain ⟨F,G,rfl,hg⟩ := extract_constants U hU
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i h => center_contact_pow (ht i h)
  rw [hB,hsplit] at hc hw
  have hu := scalar_places hU hi (fun i _ => hg _)
  rw [←natDegree_map (Aster71.Plane.Cramer.incl k) (p:=F)] at hu
  obtain ⟨«Z»,V,hz,hZ,hW,hM⟩ := angle_normal ha hB e N ht
  obtain ⟨E,rfl,hE,hrel⟩ := extract_angle hfq (by omega : 0<R.natDegree) hz hQ hn
  rw [hd7] at hH hZ hμ
  exact third_budget hqd hrd hfq hfr he' he₂ hU hw hH hW hE hZ hrel hdr hdq
    hi' hμ hc hM hu

end
end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens
set_option backward.isDefEq.respectTransparency true
open Finset Tensor
variable {κ : Type} {I : Finset κ} {μ : κ → ℕ} {H q : ℕ}
set_option maxHeartbeats 2300000
set_option maxRecDepth 25000
private theorem third_item (u:ℕ) (hu:u≤7) :
    fee 7 520 255 20814 192 u≤40553527733087+240741796597*thirdFee u := by
  interval_cases u <;> decide +kernel

theorem third_price (hw:Window I μ (fun _=>192) H 7 520 255 20814 (192*178305))
    (hi:I.card≤262144) (hl:7*132162≤H) (hm:∀i∈I,μ i≤7) (hb:thirdBill I μ H 132162) : False := by
  change H*28722658114800+973685271063542684400+26733855229515648000≤1013804892018627072000+
    ∑i∈I,fee 7 520 255 20814 192 (μ i) at hw
  have hh:=sum_le_sum (s:=I) fun i h=>third_item (μ i) (hm i h)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hh
  unfold thirdBill at hb
  omega

end Aster71.Plane.Cramer.Lens
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
set_option backward.isDefEq.respectTransparency true
section
open Polynomial Finset
open QuadTaylor.Singular.Fine.Arrow QuadTaylor.Singular.Fine.Arrow.Origin
open scoped Classical
variable {k:Type} [Field k] {P₀:k[X][X]} {U:(Frozen k)[X]}
    {A B:MvPolynomial (Fin 4) k} {Q R E D:(Frozen k)[X][X]} {σ:Frozen k→+*Frozen k}
set_option maxHeartbeats 1900000
set_option maxRecDepth 23000
structure Fork (P₀:k[X][X]) (A B:MvPolynomial (Fin 4) k) (U:(Frozen k)[X])
    (Q R L V W:(Frozen k)[X][X]) (σ τ:Frozen k→+*Frozen k) : Prop where
  split : fixedPlane k P₀=Q*R
  cubic : Q.natDegree=3
  quad : R.natDegree=2
  irr : Irreducible Q
  share : Q∣angular k A B 5
  free : IsRelPrime R (angular k A B 5)
  turn : Q∣angularT k A B 5
  left : ∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x
  right : ∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x
  front : swing σ U (polar k A)=Q*(L*V)
  back : swing τ U (polar k A)=Q*(L*W)
  prim : L.IsPrimitive
  linear : L.natDegree=1
  coprime : IsRelPrime (fixedPlane k P₀) (L*V)
  low : V.natDegree≤2
  high : W.natDegree≤2
  cross : (V.natDegree=2 ∧ resultant V W 2 2≠0) ∨ (W.natDegree=2 ∧ resultant W V 2 2≠0)
  meet : tile R (L*V) (L*W)=0

theorem branch_degrees (ha:(polar k A).natDegree≤6)
    (hq:Q.natDegree=3) (hE:swing σ U (polar k A)=Q*E) : E.natDegree≤3 := by
  by_cases hz:E=0
  · simp [hz]
  have h : (swing σ U (polar k A)).natDegree≤6 := (natDegree_sub_le ..).trans (max_le
      ((natDegree_C_mul_le ..).trans (natDegree_map_le.trans ha))
      ((natDegree_C_mul_le ..).trans ha))
  have hn := ne_zero_of_natDegree_gt (show 0<Q.natDegree by omega)
  rw [hE,natDegree_mul hn hz,hq] at h
  omega

theorem branch_lead (hp:(fixedPlane k P₀).natDegree=5) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀)
    (hn:angular k A B 5≠0) (hs:fixedPlane k P₀=Q*R)
    (h₀:Q∣angular k A B 5) (h₁:IsRelPrime R (angular k A B 5)) :
    ∃ (σ: Frozen k→+*Frozen k) (E:(Frozen k)[X][X]),
      (∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) ∧ swing σ U (polar k A)=Q*E ∧
        E≠0 ∧ IsRelPrime R E := by
  obtain ⟨σ,hσ,hm⟩ := nudge_lift k
  have hp₀ : (fixedPlane k P₀).coeff 5≠0 := by
    rw [←hp,←leadingCoeff];exact leadingCoeff_ne_zero.mpr hf.ne_zero
  have hq : Q.IsPrimitive := fun g hg=>hf _ (hg.trans (by rw [hs];exact dvd_mul_right ..))
  have h₂ : angular k A B 5=C ((fixedPlane k P₀).coeff 5)*swing σ U (polar k A) :=
    panel_map hσ hB (hm A) (hm B) 5
  rw [h₂] at h₀ hn h₁
  obtain ⟨E,hE⟩ := (prim_relConst hq hp₀).dvd_of_dvd_mul_left h₀
  rw [hE] at hn h₁
  exact ⟨σ,E,hσ,hE,right_ne_zero_of_mul (right_ne_zero_of_mul hn),
    h₁.of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left E Q) _)⟩


end
section
open Polynomial Finset Koala29.Contact.Syl
section
variable {K : Type} [Field K] {E D : (Polynomial K)[X]} {u w p t v : ℕ} {s : Bool}
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
def spokeRate (v : ℕ) := (v-2)*2+min v 2*v

theorem spoke_result (he:E.natDegree≤2) (hm:Koala29.Contact.Syl.ordinary E v) (hd:Koala29.Contact.Syl.ordinary D v) :
    «X»^(spokeRate v)∣resultant E D 2 2 := by
  have h : C («X»^(v-2))∣E := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    by_cases hi : i≤2
    · exact (pow_dvd_pow _ (by omega : v-2≤v-i)).trans (hm i)
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact dvd_zero _
  obtain ⟨V,hV⟩ := h
  have ho : Koala29.Contact.Syl.ordinary V (min v 2) := by
    intro i
    by_cases hi:i< min v 2
    · have hh:=hm i
      rw [hV,coeff_C_mul,show v-i=(v-2)+(min v 2-i) by omega,pow_add] at hh
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp hh
    rw [show min v 2-i=0 by omega,pow_zero]
    exact one_dvd _
  rw [spokeRate,hV,pow_add,resultant_C_mul_left,pow_mul]
  exact mul_dvd_mul_left _ (order_resultant (Nat.min_le_right _ _) ho hd)

def spokeFee (u:ℕ) := [0,0,3,11,24,40,58,74].getD u 0

def spokeV (s:Bool) (u w p t:ℕ) := if cordLive s u w p t then p+1 else p

private theorem spoke_table (s b : Bool) :
    ∀u : Fin 8, ∀w : Fin 4, ∀p : Fin 3,
    cordV s w≤3 → (s=false → 1≤w.val) →
    (b=true → u.val≤w.val+p.val+1) →
    (s=true → b=true → u.val=w.val+p.val+1 → 1≤p.val ∧ p.val+1≤2) →
    let t := if b then 0 else max 1 (u.val-1-w.val-p.val)
    spokeFee u ≤ 4*floorDisc 3 w (cordV s w)+2*floorDisc 2 p (spokeV s u w p t)+
      3*spokeRate (u.val-w.val)+(10*t+(if cordLive s u w p t then 2 else 0)) := by
  cases s <;> cases b <;> decide +kernel

theorem spoke_bound (hu : u≤7) (hw : w≤3)
    (hp : p≤2) (hk : cordV s w≤3) (hs : s=false → 1≤w) (ht : u-1≤t+(w+p))
    (hv : cordLive s u w p t → 1≤p ∧ p+1≤2) :
    spokeFee u ≤ 4*floorDisc 3 w (cordV s w)+2*floorDisc 2 p (spokeV s u w p t)+
      3*spokeRate (u-w)+(10*t+(if cordLive s u w p t then 2 else 0)) := by
  have h (b : Bool) := spoke_table s b ⟨u,by omega⟩ ⟨w,by omega⟩ ⟨p,by omega⟩ hk hs
  dsimp only at h
  by_cases hz : t=0
  · subst t
    exact h true (fun _ => by omega) (fun a _ he => hv ⟨a,rfl,he⟩)
  have h₁ := h false (by simp) (by simp)
  simp only [spokeV,cordLive,Bool.false_eq_true,if_false,show max 1 (u-1-w-p)≠0 by omega,hz,
    false_and,and_false,Nat.add_zero] at h₁ ⊢
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end
section
variable {K : Type} [Field K] {D Q E R A : (Polynomial K)[X]} {a b : K} {U G V : (Polynomial K)}
  {u:ℕ}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000
def spokeTest (Q R : (Polynomial K)[X]) (V:(Polynomial K)) :=
  (polarDisc 3 Q)^4*(polarDisc 2 R)^2*V^3

theorem spoke_point (hu : u≤7)
    (hQ : Q.natDegree=3) (hR : R.natDegree=2)
    (hE : E.natDegree=2) (hD : D.natDegree≤2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : U≠0)
    (hV : resultant E D 2 2=G^2*V) (hg : G.eval a≠0)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R))) (u-1+2))
    (hₑ : Koala29.Contact.Syl.ordinary (moved a b (Q*E)) u) (hₓ : Koala29.Contact.Syl.ordinary (moved a b (Q*D)) u) :
    («X»-C a)^(spokeFee u-(10*U.rootMultiplicity a+
      (if boundPoint (Q*R) R U a b u then 2 else 0))) ∣ spokeTest Q R V := by
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hq)
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hr)
  rw [moved_natDegree,hQ] at hw'
  rw [moved_natDegree,hR] at hp'
  obtain ⟨s,hk,hk',hs,hk₁⟩ := cord_exact (e:=3) hw (prim_moved hq a b) (by rw [moved_natDegree,hQ])
  have hv := cord_live (by omega : R.natDegree≤3) hr hp hU hs (vertical_contact hc)
  have hfee' := vertical_contact hc
  rw [map_mul,moved_cast,map_mul] at hB hfee'
  have ht := exact_le (hw.mul hp) (ordinary_scalar hU hB)
  have h₁ : («X»-C a)^(floorDisc 3 w (cordV s w)) ∣ polarDisc 3 Q := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=2) hQ he]
    exact floor_disc hw.low hk₁
  have h₂ : («X»-C a)^(floorDisc 2 p (spokeV s u w p (U.rootMultiplicity a))) ∣ polarDisc 2 R := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=1) hR he']
    apply floor_disc hp.low
    unfold spokeV
    split
    · next h =>
        apply vertical_sharp (hs h.1)
        rw [show w+(p+1)=u by rw [h.2.2];omega]
        exact vertical_scalar hU hfee' h.2.1
    exact flat.mpr (ordinary_fiber hp.low)
  have h₃ : («X»-C a)^spokeRate (u-w) ∣ V := by
    rw [map_mul] at hₑ hₓ
    have hx := spoke_result (by rw [moved_natDegree,hE]) (exact_cut hw hₑ) (exact_cut hw hₓ)
    have h₀:=moved_resultant (R:=E) a b hD
    rw [hE] at h₀
    rw [h₀,hV,taylor_mul] at hx
    rw [←xd_taylor]
    apply prime_X.pow_dvd_of_dvd_mul_left _ _ hx
    rw [X_dvd_iff,taylor_coeff_zero,eval_pow]
    exact pow_ne_zero _ hg
  have hfee := spoke_bound hu hw' hp' hk hk' (by omega : u-1≤U.rootMultiplicity a+(w+p))
    (fun h => ⟨(hv h).1,by rw [←hR];exact (hv h).2.1⟩)
  have h₄ := mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd h₁ 4)
    (pow_dvd_pow_of_dvd h₂ 2)) (pow_dvd_pow_of_dvd h₃ 3)
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,mul_comm (spokeRate ..),
    mul_comm (floorDisc 2 ..),mul_comm (floorDisc 3 ..)] at h₄
  apply dvd_trans _ h₄
  apply pow_dvd_pow
  by_cases h : cordLive s u w p (U.rootMultiplicity a)
  · rw [if_pos h] at hfee
    rw [if_pos (hv h).2.2]
    omega
  rw [if_neg h] at hfee
  omega

end
section
variable {K : Type} [Field K] {L E R Q A : (Polynomial K)[X]} {d N H x y z m : ℕ} {j : Bool} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def spokeHeight (N x y v : ℕ) := 4 * (2*(3*N+2*x)) + 2*(1*(2*N+2*y)) + 3*v

theorem spoke_total {D:(Polynomial K)[X]} {V:(Polynomial K)}
    (hQ : Q.natDegree=3) (hR : R.natDegree=2)
    (hE : E.natDegree=2) (hD : D.natDegree≤2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : U≠0)
    (hw : weighted Q N (3*N+x)) (hw' : weighted R N (2*N+y))
    (hV : resultant E D 2 2=G^2*V) (hv : V≠0)
    (hdisc : polarDisc 3 Q≠0) (hd' : polarDisc 2 R≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤7) (hg:∀i∈I,G.eval (site i)≠0)
    (hc : gates I site value μ A (C U*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i))
    (hd : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*D)) (μ i)) :
    let J := I.filter fun i => boundPoint (Q*R) R U (site i) (value i) (μ i)
    (∑i∈I,spokeFee (μ i)) ≤ spokeHeight N x y V.natDegree+
      10*(∑i∈I,U.rootMultiplicity (site i))+2*J.card := by
  have hn : spokeTest Q R V≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hd')) (pow_ne_zero _ hv)
  let s (i : ι) := 10*U.rootMultiplicity (site i)
  let t (i : ι) := if boundPoint (Q*R) R U (site i) (value i) (μ i) then 2 else 0
  let f (i : ι) := spokeFee (μ i) - (s i+t i)
  have hh : (∑i∈I,f i) ≤ (spokeTest Q R V).natDegree :=
    charge_length hn hi (fun i h =>
      spoke_point (hμ i h) hQ hR hE hD hq hr he he' hU hV (hg i h)
        (hc i h).2.1 (hc i h).2.2 (hm i h) (hd i h))
  rw [spokeTest,natDegree_mul (mul_ne_zero (pow_ne_zero _ hdisc) (pow_ne_zero _ hd'))
    (pow_ne_zero _ hv),natDegree_mul (pow_ne_zero _ hdisc) (pow_ne_zero _ hd'),
    natDegree_pow,natDegree_pow,natDegree_pow] at hh
  have h₆ : (polarDisc 3 Q).natDegree≤2*(3*N+2*x) := polarDisc_height (e:=2) hw
  have h₇ : (polarDisc 2 R).natDegree≤1*(2*N+2*y) := polarDisc_height (e:=1) hw'
  have htot : (∑i∈I,f i) ≤ spokeHeight N x y V.natDegree :=
    hh.trans (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ h₆) (Nat.mul_le_mul_left _ h₇))
      (le_refl _))
  have hs : ∑ i∈I,s i = 10*(∑ i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum]
  have ht : ∑ i∈I,t i = 2*(I.filter fun i =>
      boundPoint (Q*R) R U (site i) (value i) (μ i)).card := by
    unfold t
    rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]
  dsimp only
  rw [← hs,← ht]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right htot _) _)
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold f;omega

end
section
variable {K : Type} [Field K] {E D R Q A : (Polynomial K)[X]} {d N H x y z m : ℕ} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
def spokeBill (I : Finset ι) (μ : ι→ℕ) (H N m : ℕ) :=
  (∑i∈I,spokeFee (μ i))+22*(6*N) ≤ 52*N+22*H+2*m

theorem spoke_budget
    (hQ : Q.natDegree=3) (hR : R.natDegree=2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : F*G≠0)
    (hB : weighted (C (F*G)*(Q*R)) N (H-N)) (hH : 6*N≤H)
    (hE : weighted (Q*E) N (H+G.natDegree)) (hD : weighted (Q*D) N (H+G.natDegree))
    (hl : E.natDegree=2) (hd : D.natDegree≤2)
    (hne : resultant E D 2 2≠0) (hdiv : G^2∣resultant E D 2 2) (hdisc : polarDisc 3 Q≠0) (hdR : polarDisc 2 R≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤7) (hg : ∀i∈I,G.eval (site i)≠0)
    (hc : gates I site value μ A (C (F*G)*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*E)) (μ i))
    (hn : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*D)) (μ i))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree)
    (hJ : (I.filter fun i =>
      boundPoint (Q*R) R (F*G) (site i) (value i) (μ i)).card ≤ m+2*G.natDegree) :
    spokeBill I μ H N m := by
  have hq₀ := hq.ne_zero
  have he₀ : E≠0 := by exact ne_zero_of_natDegree_gt (by omega : 0<E.natDegree)
  have hd₀ : D≠0 := by rintro rfl;simp [resultant_zero_right] at hne
  have hr₀ := hr.ne_zero
  obtain ⟨V,hV⟩ := hdiv
  rw [hV] at hne
  have h₄' := crest_weighted_iff.mpr hD
  rw [crest_mul hq₀ hd₀] at h₄'
  have h₁ := crest_weighted_iff.mpr hB
  have h₂ := crest_weighted_iff.mpr hE
  rw [crest_mul (C_ne_zero.mpr hU) (mul_ne_zero hq₀ hr₀),crest_mul hq₀ hr₀] at h₁
  rw [crest_mul hq₀ he₀] at h₂
  have h₃ := crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq₀)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr₀)
  rw [hQ] at hx
  rw [hR] at hy
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hH
  have hw : weighted E N (2*N+(N+(z+G.natDegree-x))) := crest_weighted_iff.mp (by omega)
  have hw' : weighted D N (2*N+(N+(z+G.natDegree-x))) := crest_weighted_iff.mp (by omega)
  have ht := spoke_total hQ hR hl hd hq hr he he' hU (crest_weighted_iff.mp hx.le)
    (crest_weighted_iff.mp hy.le) hV (right_ne_zero_of_mul hne) hdisc hdR hi hμ hg hc hm hn
  have hh := degree_resultant hw hw'
  rw [hV,natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),natDegree_pow] at hh
  dsimp only [spokeHeight] at ht
  unfold spokeBill
  omega

end
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e r c N : ℕ} {Q R : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
variable {E D : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
theorem protected_spoke [Infinite k] [CharP k 2130706433] (N : ℕ)
    (hp : (fixedPlane k P₀).natDegree=5)
    (hsplit : fixedPlane k P₀=Q*R) (hqd : Q.natDegree=3)
    (hQ : Q∣angular k A B 5) (ha : (polar k A).natDegree≤6)
    (h : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : IsRelPrime R (angular k A B 5))
    (hr : IsRelPrime (polar k A) (polar k B))
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hx : X₀≠0) (hU : U≠0)
    (hH : 6*N≤ altitude N (law A B))
    (hwA : weighted (polar k A) N (altitude N (law A B))) (hw : weighted (polar k B) N (altitude N (law A B)-N))
    (hi : Set.InjOn site ↑I) (hs : I.card≤2*N)
    (hμ : ∀i∈I,μ i≤7)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE : swing σ U (polar k A)=Q*E) (hD : swing τ U (polar k A)=Q*D)
    (he:E.natDegree=2) (hd:D.natDegree≤2) (hne : resultant E D 2 2≠0)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := fixedPlane k P₀
    ∃ q : (Frozen k)[X], q≠0 ∧ q∣resultant P (polar k A) 5 6 ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative 5 4) q ∧
      IsCoprime U q ∧ IsCoprime (X₀.map (Aster71.Plane.Cramer.incl k)) q ∧
      spokeBill I μ (altitude N (law A B)) N (min q.natDegree (2*N)) := by
  have hpn := ne_zero_of_natDegree_gt (by omega : 0<(fixedPlane k P₀).natDegree)
  have hp' := hpn
  rw [hsplit] at hp'
  have hrd : R.natDegree=2 := by
    have h₀ := hp
    rw [hsplit,natDegree_mul (left_ne_zero_of_mul hp') (right_ne_zero_of_mul hp'),hqd] at h₀
    omega
  obtain ⟨hf,_,hk'⟩ := simple_axis (by omega) hp (small_degree (by omega) (by omega)) hk
  have he' : ((2:ℕ):Frozen k)≠0 := small_degree (by omega) (by omega)
  have hks : IsRelPrime R R.derivative := by rw [hsplit] at hk;exact relay_simple hk
  obtain ⟨hfr,hdr,_⟩ := simple_axis (by omega) hrd he' hks
  have h₀ : Q∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_right Q R
  have h₁ : R∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_left R Q
  have h₂ : fixedPlane k P₀∣polar k B := by rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hks' : IsRelPrime Q Q.derivative := by
    rw [hsplit,mul_comm Q R] at hk
    exact relay_simple hk
  have he₂ : ((2:ℕ):Frozen k)≠0 := small_degree Dp Dp
  have he₃ : ((3:ℕ):Frozen k)≠0 := small_degree Dp Dp
  obtain ⟨hfq,hdq,_⟩ := simple_axis (by decide : 2≤3) hqd he₃ hks'
  have hQA : IsRelPrime Q (polar k A) := fun _ h h' => hr h' (h.trans (h₀.trans h₂))
  have he₂' : (2:Frozen k)≠0 := by simpa using he₂
  have hr' : IsRelPrime R (polar k A) := fun _ h h' => hr h' (h.trans (h₁.trans h₂))
  have hr'' := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree) ha hr'
  rw [hrd] at hr''
  obtain ⟨F,G,rfl,hg⟩ := extract_constants U hU
  obtain ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,h₇⟩ := protected_part N (by omega) hp hpn hf hsplit
    hrd (by omega) hQ ha h hb hB hn hr'' hk' hx hU hi hs ht
  refine ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,?_⟩
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i h => center_contact_pow (ht i h)
  rw [hB,hsplit] at hc hw
  rw [hsplit] at h₇
  have hu := scalar_places hU hi (fun i _ => hg _)
  rw [←natDegree_map (Aster71.Plane.Cramer.incl k) (p:=F)] at hu
  obtain ⟨L,hL,rfl⟩ := tile_trim hσ hfq hU hE
  obtain ⟨M,hM,rfl⟩ := tile_trim hτ hfq hU hD
  rw [resultant_C_mul_left,resultant_C_mul_right] at hne
  rw [natDegree_C_mul (left_ne_zero_of_mul hU)] at he hd
  obtain ⟨hl,hW,hM₁⟩ := tile_normal N hσ ha hqd hB hL hfq.ne_zero ht
  obtain ⟨hm,hZ,hM₂⟩ := tile_normal N hτ ha hqd hB hM hfq.ne_zero ht
  have hv : Flux.Wedge (Q*L) (Q*M) G := by
    intro i j
    rw [←hL,←hM,swing,swing]
    simp only [coeff_sub,coeff_C_mul]
    set «Y»:=(polar k A).map (mapRingHom σ)
    set «Z»:=(polar k A).map (mapRingHom τ)
    refine ⟨G*tilePair «Y» «Z» i j-(G.map σ)*tilePair (polar k A) «Z» i j-
      (G.map τ)*tilePair «Y» (polar k A) i j,?_⟩
    unfold tilePair
    ring
  exact spoke_budget hqd hrd hfq hfr he₃ he₂ hU hw hH hW hZ he hd
    (right_ne_zero_of_mul (right_ne_zero_of_mul hne))
    ((hv.strip hfq (right_ne_zero_of_mul hU)).result he.le) hdq hdr hi' hμ
    (fun i _=>hg _) hc hM₁ hM₂ hu h₇

end
section
open scoped Classical
variable {K:Type} [Field K] {R L E D:(Polynomial K)[X]} {G V:(Polynomial K)} {a b:K} {s v N z t:ℕ}
set_option maxHeartbeats 2200000
section
set_option maxRecDepth 22000
def pivotMark (L E D:(Polynomial K)[X]) :=
  L.coeff 1*tilePair E D 2 0 - L.coeff 0*tilePair E D 2 1

def pivotFee (s v:ℕ) := min ((s-1)+(v-2)+v) (s+(v-2)+(v-1))

theorem pivot_strip (h:Flux.Wedge E D G) : G∣pivotMark L E D :=
  dvd_sub (dvd_mul_of_dvd_right (h 2 0) _) (dvd_mul_of_dvd_right (h 2 1) _)

theorem pivot_swap (L E D:(Polynomial K)[X]) : pivotMark L D E= -pivotMark L E D := by
  unfold pivotMark tilePair
  ring

theorem pivot_scale (L E D:(Polynomial K)[X]) (a:(Polynomial K)) :
    pivotMark L (C a*E) (C a*D)=a^2*pivotMark L E D := by
  simp only [pivotMark,tilePair,coeff_C_mul]
  ring

private theorem pivot_coeff {P:(Polynomial K)[X]} (h:P.natDegree≤2) (a b:K) :
    (moved a b P).coeff 0=taylor a (P.coeff 0)+taylor a (P.coeff 1)*C b+taylor a (P.coeff 2)*C b^2 ∧
    (moved a b P).coeff 1=taylor a (P.coeff 1)+2*taylor a (P.coeff 2)*C b ∧
    (moved a b P).coeff 2=taylor a (P.coeff 2) := by
  have hx : P=∑ j∈range 3,monomial j (P.coeff j) := by
    simpa only [C_mul_X_pow_eq_monomial] using
      as_sum_range_C_mul_X_pow' P (show P.natDegree<3 by omega)
  have h₁ := congrArg (moved a b) hx
  rw [h₁]
  simp only [moved_def,taylor_coeff,Polynomial.map_sum,map_monomial,
    map_sum,hasseDeriv_monomial,eval_finsetSum,eval_monomial,sum_range_succ]
  norm_num [Nat.choose]
  repeat' apply And.intro
  all_goals first | ring1 | left; ring1 | rw [hasseDeriv_C _ _ Dp,eval_zero]

theorem pivot_move (hL:L.natDegree=1) (hE:E.natDegree≤2) (hD:D.natDegree≤2) (a b:K) :
    pivotMark (moved a b L) (moved a b E) (moved a b D)=taylor a (pivotMark L E D) := by
  obtain ⟨r₀,r₁,r₂⟩ := pivot_coeff (show L.natDegree≤2 by omega) a b
  obtain ⟨e₀,e₁,e₂⟩ := pivot_coeff hE a b
  obtain ⟨d₀,d₁,d₂⟩ := pivot_coeff hD a b
  simp only [pivotMark,tilePair,r₀,r₁,r₂,e₀,e₁,e₂,d₀,d₁,d₂,
    coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree<2),map_zero,mul_zero,zero_mul,
    add_zero,taylor_mul,map_add,map_sub]
  ring

theorem pivot_order (hl:Koala29.Contact.Syl.ordinary L s) (he:Koala29.Contact.Syl.ordinary E v) (hd:Koala29.Contact.Syl.ordinary D v) :
    «X»^(pivotFee s v)∣pivotMark L E D := by
  have h (i:ℕ) : «X»^((v-2)+(v-i))∣tilePair E D 2 i := by
    rw [pow_add]
    exact dvd_sub (mul_dvd_mul (he 2) (hd i)) (mul_dvd_mul (hd 2) (he i))
  refine dvd_sub ?_ ?_
  · have hh:=mul_dvd_mul (hl 1) (h 0)
    rw [←pow_add] at hh
    exact (pow_dvd_pow _ (by unfold pivotFee;omega)).trans hh
  have hh:=mul_dvd_mul (hl 0) (h 1)
  rw [←pow_add] at hh
  exact (pow_dvd_pow _ (by unfold pivotFee;omega)).trans hh

theorem pivot_height (hL:weighted L N (1*N+t)) (hE:weighted E N (2*N+z))
    (hD:weighted D N (2*N+z)) : (pivotMark L E D).natDegree≤2*N+2*z+t := by
  have hh {F : (Polynomial K)[X]} {i d x:ℕ} (hf:weighted F N (d*N+x)) (hi:i≤d) :
      (F.coeff i).natDegree+i*N ≤ d*N+x := by
    by_cases hx:F.coeff i=0
    · rw [hx,natDegree_zero,zero_add]
      exact (Nat.mul_le_mul_right N hi).trans (Nat.le_add_right ..)
    have := hf i hx
    omega
  have h (i j:ℕ) (hi:i≤1) (hj:j≤1) (hs:i+j=1) :
      (L.coeff i*tilePair E D 2 j).natDegree ≤ 2*N+2*z+t := by
    have h₁:=hh hL hi
    have h₂:=hh hE (i:=2) le_rfl
    have h₃:=hh hD (i:=2) le_rfl
    have h₄:=hh hE (i:=j) (by omega)
    have h₅:=hh hD (i:=j) (by omega)
    have h₇ := congrArg (fun n:ℕ=>n*N) hs
    simp only [add_mul,one_mul] at h₇
    have hj₁ := natDegree_mul_le (p:=E.coeff 2) (q:=D.coeff j)
    have hj₂ := natDegree_mul_le (p:=D.coeff 2) (q:=E.coeff j)
    have hj₃ := natDegree_sub_le (E.coeff 2*D.coeff j) (D.coeff 2*E.coeff j)
    unfold tilePair
    exact natDegree_mul_le.trans (by omega)
  exact (natDegree_sub_le ..).trans (max_le (h 1 0 Dp Dp Dp)
    (h 0 1 Dp Dp Dp))

end
section
set_option maxRecDepth 23000
def wovenSlope (E D:(Polynomial K)[X]) := C (E.coeff 2)*D-C (D.coeff 2)*E

theorem woven_coeff (E D:(Polynomial K)[X]) (j:ℕ) :
    (wovenSlope E D).coeff j=tilePair E D 2 j := by
  rw [wovenSlope,coeff_sub,coeff_C_mul,coeff_C_mul,tilePair]

theorem woven_top (he:E.natDegree≤2) (hd:D.natDegree≤2) :
    (wovenSlope E D).natDegree≤1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [woven_coeff,tilePair]
  by_cases hh:j=2
  · rw [hh,mul_comm,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree<j),
    coeff_eq_zero_of_natDegree_lt (by omega : E.natDegree<j),mul_zero,mul_zero,sub_self]

theorem woven_mark (he:E.natDegree=2) (hd:D.natDegree≤2) (hn:resultant E D 2 2≠0)
    (hl:L.natDegree=1) (hp:L.IsPrimitive) (hg:G≠0) (hw:Flux.Wedge E D G)
    (hm:pivotMark L E D=0) :
    ∃ «Z»:(Polynomial K), «Z»≠0 ∧ wovenSlope E D=L*C (G*«Z») := by
  have he₀: E.coeff 2≠0 := by
    rw [←he,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0<E.natDegree))
  have hs : wovenSlope E D≠0 := by
    intro h
    have h₀:=congrArg (fun P => resultant E P 2 2) (sub_eq_zero.mp h)
    rw [resultant_C_mul_right,resultant_C_mul_right] at h₀
    have h₁:resultant E E 2 2=0 := by
      rw [←he,resultant_self,zero_pow (by omega : E.natDegree≠0)]
    rw [h₁,mul_zero] at h₀
    exact mul_ne_zero (pow_ne_zero _ he₀) hn h₀
  have hc : fanCross L (wovenSlope E D)=0 := by
    rw [fanCross,woven_coeff,woven_coeff]
    exact hm
  have hh:=fan_pencil hl.le (woven_top he.le hd) hp.ne_zero hc 1
  rw [one_mul,one_mul] at hh
  obtain ⟨q,hq,r,h⟩:=hh
  obtain ⟨T,hT⟩:L∣wovenSlope E D := (prim_relConst hp hq).dvd_of_dvd_mul_left
    (by rw [h];exact dvd_mul_left ..)
  have ht : T≠0 := by rw [hT] at hs;exact right_ne_zero_of_mul hs
  have hT₀ : T.natDegree=0 := by
    have hb:=woven_top he.le hd
    rw [hT,natDegree_mul hp.ne_zero ht,hl] at hb
    omega
  have h₁ : C G ∣ wovenSlope E D := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [woven_coeff]
    exact hw 2 i
  rw [hT] at h₁
  have hj: C G∣T := (prim_relConst hp hg).symm.dvd_of_dvd_mul_left h₁
  obtain ⟨«Z»,hZ⟩ := (C_dvd_iff_dvd_coeff ..).mp hj 0
  rw [eq_C_of_natDegree_eq_zero hT₀,hZ] at hT
  exact ⟨«Z»,fun h=>hs (by rw [hT,h,mul_zero,map_zero,mul_zero]),hT⟩

theorem woven_order (he:E.natDegree≤2) (hd:D.natDegree≤2)
    (hₑ:Koala29.Contact.Syl.ordinary (moved a b E) v) (hₓ:Koala29.Contact.Syl.ordinary (moved a b D) v) :
    Koala29.Contact.Syl.ordinary (moved a b (wovenSlope E D)) ((v-2)+v) := by
  have hh {P:(Polynomial K)[X]} (h:P.natDegree≤2) (ho:Koala29.Contact.Syl.ordinary (moved a b P) v) :
      «X»^(v-2)∣taylor a (P.coeff 2) := by
    have hx:=ho 2
    rw [moved_def,taylor_coeff,hasseDeriv_map] at hx
    have ht: (hasseDeriv 2 P).natDegree=0:=by
      have := natDegree_hasseDeriv_le P 2
      omega
    rwa [eq_C_of_natDegree_eq_zero ht,hasseDeriv_coeff,zero_add,Nat.choose_self,
      Nat.cast_one,one_mul,map_C,eval_C] at hx
  intro j
  rw [wovenSlope,map_sub,map_mul,map_mul,moved_cast,moved_cast,coeff_sub,coeff_C_mul,coeff_C_mul]
  refine dvd_sub ?_ ?_
  · have hx := mul_dvd_mul (hh he hₑ) (hₓ j)
    rw [←pow_add] at hx
    exact (pow_dvd_pow _ (by omega)).trans hx
  have hx := mul_dvd_mul (hh hd hₓ) (hₑ j)
  rw [←pow_add] at hx
  exact (pow_dvd_pow _ (by omega)).trans hx

theorem woven_weight (hE:weighted E N (2*N+z)) (hD:weighted D N (2*N+z)) :
    weighted (wovenSlope E D) N (2*N+2*z) := by
  have h₀ {P:(Polynomial K)[X]} (h:weighted P N (2*N+z)) : (P.coeff 2).natDegree≤z := by
    by_cases hn:P.coeff 2=0
    · simp [hn]
    have := h 2 hn
    omega
  intro j hj
  rw [woven_coeff,tilePair] at hj ⊢
  have h₁ : j*N≤2*N+z := by
    by_cases hn : E.coeff j=0
    · have h : D.coeff j≠0 := by intro hh; simp [hn,hh] at hj
      have := hD _ h
      omega
    have := hE _ hn
    omega
  have hh {P:(Polynomial K)[X]} (h:weighted P N (2*N+z)) : (P.coeff j).natDegree+j*N≤2*N+z := by
    by_cases hn : P.coeff j=0
    · simp only [hn,natDegree_zero,zero_add];exact h₁
    have :=h j hn
    omega
  have hm := natDegree_mul_le (p:=E.coeff 2) (q:=D.coeff j)
  have hn := natDegree_mul_le (p:=D.coeff 2) (q:=E.coeff j)
  have hx := natDegree_sub_le (E.coeff 2*D.coeff j) (D.coeff 2*E.coeff j)
  have h₂:=h₀ hE
  have h₃:=h₀ hD
  have h₄:=hh hE
  have h₅:=hh hD
  omega

end
end
section
variable {K : Type} [Field K] {E D : (Polynomial K)[X]} {u w p t v r : ℕ} {s : Bool}
open scoped Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
def wovenFee (s v:ℕ) := ((v-2)+v)-s
def wovenHead (s:Bool) (w:ℕ):= if cordV s w=3 then w else 0

def wovenCost (u:ℕ) := [0,0,32,64,152,240,366,492].getD u 0

private theorem woven_table (s b : Bool) :
    ∀u : Fin 8, ∀w : Fin 4, ∀p : Fin 3, ∀r : Fin 2,
    cordV s w≤3 → (s=false → 1≤w.val) →
    (b=true → u.val≤w.val+p.val+1) →
    (s=true → b=true → u.val=w.val+p.val+1 → 1≤p.val ∧ p.val+1≤2) →
    let t := if b then 0 else max 1 (u.val-1-w.val-p.val)
    wovenCost u ≤ 16*floorDisc 3 w (cordV s w)+21*floorDisc 2 p (spokeV s u w p t)+
      4*spokeRate (u.val-w.val-r.val)+6*wovenHead s w+44*(w.val*r.val)+
      34*wovenFee r (u.val-w.val-r.val)+14*(u.val-w.val-r.val-p.val)+(56*t+(if cordLive s u w p t then 7 else 0)) := by
  cases s <;> cases b <;> decide +kernel

theorem woven_bound (hu : u≤7) (hw : w≤3)
    (hp : p≤2) (hr:r≤1) (hk : cordV s w≤3) (hs : s=false → 1≤w) (ht : u-1≤t+(w+p))
    (hv : cordLive s u w p t → 1≤p ∧ p+1≤2) :
    wovenCost u ≤ 16*floorDisc 3 w (cordV s w)+21*floorDisc 2 p (spokeV s u w p t)+
      4*spokeRate (u-w-r)+6*wovenHead s w+44*(w*r)+
      34*wovenFee r (u-w-r)+14*(u-w-r-p)+(56*t+(if cordLive s u w p t then 7 else 0)) := by
  have h (b : Bool) := woven_table s b ⟨u,by omega⟩ ⟨w,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩ hk hs
  dsimp only at h
  by_cases hz : t=0
  · subst t
    exact h true (fun _ => by omega) (fun a _ he => hv ⟨a,rfl,he⟩)
  have h₁ := h false (by simp) (by simp)
  simp only [spokeV,cordLive,Bool.false_eq_true,if_false,show max 1 (u-1-w-p)≠0 by omega,hz,
    false_and,and_false,Nat.add_zero] at h₁ ⊢
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end
section
variable {K : Type} [Field K] {D Q E R A L : (Polynomial K)[X]} {a b : K} {U G V «Z» T : (Polynomial K)}
  {u:ℕ}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000
def wovenTest (Q R L : (Polynomial K)[X]) (V «Z» T:(Polynomial K)) :=
  (polarDisc 3 Q)^16*(polarDisc 2 R)^21*V^4*(resultant Q (hasseDeriv 2 Q) 3 1)^6*
    (resultant Q L 3 1)^44*«Z»^34*T^14

theorem woven_point (hu : u≤7)
    (hQ : Q.natDegree=3) (hR : R.natDegree=2)
    (hL : L.natDegree=1) (hlp : L.IsPrimitive) (hE : E.natDegree=2) (hD : D.natDegree≤2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : U≠0)
    (hV : resultant E D 2 2=G^2*V) (hZ : wovenSlope E D=L*C (G*«Z»)) (hg : G.eval a≠0)
    (hT : Koala29.Contact.Syl.ordinary (moved a b (Q*(L*(R*C T)))) u)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R))) (u-1+2))
    (hₑ : Koala29.Contact.Syl.ordinary (moved a b (Q*(L*E))) u) (hₓ : Koala29.Contact.Syl.ordinary (moved a b (Q*(L*D))) u) :
    («X»-C a)^(wovenCost u-(56*U.rootMultiplicity a+
      (if boundPoint (Q*R) R U a b u then 7 else 0))) ∣ wovenTest Q R L V «Z» T := by
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hq)
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hr)
  rw [moved_natDegree,hQ] at hw'
  rw [moved_natDegree,hR] at hp'
  obtain ⟨r,hl,hl'⟩ := pick_exact (moved_full a b hlp)
  rw [moved_natDegree,hL] at hl'
  obtain ⟨s,hk,hk',hs,hk₁⟩ := cord_exact (e:=3) hw (prim_moved hq a b) (by rw [moved_natDegree,hQ])
  have hv := cord_live (by omega : R.natDegree≤3) hr hp hU hs (vertical_contact hc)
  have hfee' := vertical_contact hc
  rw [map_mul,moved_cast,map_mul] at hB hfee'
  have ht := exact_le (hw.mul hp) (ordinary_scalar hU hB)
  have h₁ : («X»-C a)^(floorDisc 3 w (cordV s w)) ∣ polarDisc 3 Q := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=2) hQ he]
    exact floor_disc hw.low hk₁
  have h₂ : («X»-C a)^(floorDisc 2 p (spokeV s u w p (U.rootMultiplicity a))) ∣ polarDisc 2 R := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=1) hR he']
    apply floor_disc hp.low
    unfold spokeV
    split
    · next h =>
        apply vertical_sharp (hs h.1)
        rw [show w+(p+1)=u by rw [h.2.2];omega]
        exact vertical_scalar hU hfee' h.2.1
    exact flat.mpr (ordinary_fiber hp.low)
  rw [map_mul,map_mul] at hₑ hₓ
  have hₑ' := exact_cut hl (exact_cut hw hₑ)
  have hₓ' := exact_cut hl (exact_cut hw hₓ)
  have h₃ : («X»-C a)^spokeRate (u-w-r) ∣ V := by
    have hx := spoke_result (by rw [moved_natDegree,hE]) hₑ' hₓ'
    have h₀:=moved_resultant (R:=E) a b hD
    rw [hE] at h₀
    rw [h₀,hV,taylor_mul] at hx
    rw [←xd_taylor]
    apply prime_X.pow_dvd_of_dvd_mul_left _ _ hx
    rw [X_dvd_iff,taylor_coeff_zero,eval_pow]
    exact pow_ne_zero _ hg
  have h₄ : («X»-C a)^wovenHead s w ∣ resultant Q (hasseDeriv 2 Q) 3 1 := by
    unfold wovenHead
    split
    · next hk₂ =>
        rw [hk₂] at hk₁
        have hx:=order_resultant (q:=1) hw' hw.low (center_pass (e:=2) hk₁)
        have h₀ := moved_resultant (R:=Q) a b (center_line (e:=2) hQ he).le
        rw [hQ] at h₀
        rw [mul_one,h₀] at hx
        rw [←xd_taylor]
        exact hx
    rw [pow_zero]
    exact one_dvd _
  have h₅ : («X»-C a)^(w*r) ∣ resultant Q L 3 1 := by
    have hx := order_resultant (q:=1) hw' hw.low hl.low
    have h₀ := moved_resultant (R:=Q) a b hL.le
    rw [hQ] at h₀
    rw [←xd_taylor,←h₀]
    exact hx
  have h₆ : («X»-C a)^wovenFee r (u-w-r) ∣ «Z» := by
    have hx := woven_order hE.le hD hₑ' hₓ'
    rw [hZ,map_mul,moved_cast] at hx
    have h₀ := exact_cut hl hx 0
    rw [Nat.sub_zero,coeff_C_zero,taylor_mul] at h₀
    rw [←xd_taylor]
    apply prime_X.pow_dvd_of_dvd_mul_left _ _ h₀
    rw [X_dvd_iff,taylor_coeff_zero]
    exact hg
  have h₇ : («X»-C a)^(u-w-r-p) ∣ T := by
    rw [map_mul,map_mul,map_mul,moved_cast] at hT
    have hx := exact_cut hp (exact_cut hl (exact_cut hw hT)) 0
    rw [Nat.sub_zero,coeff_C_zero] at hx
    rw [←xd_taylor]
    exact hx
  have hfee := woven_bound hu hw' hp' hl' hk hk' (by omega : u-1≤U.rootMultiplicity a+(w+p))
    (fun h => ⟨(hv h).1,by rw [←hR];exact (hv h).2.1⟩)
  have h₈ := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
    (pow_dvd_pow_of_dvd h₁ 16) (pow_dvd_pow_of_dvd h₂ 21)) (pow_dvd_pow_of_dvd h₃ 4))
    (pow_dvd_pow_of_dvd h₄ 6)) (pow_dvd_pow_of_dvd h₅ 44)) (pow_dvd_pow_of_dvd h₆ 34))
    (pow_dvd_pow_of_dvd h₇ 14)
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_mul,
    ←pow_add,←pow_add,←pow_add,←pow_add,←pow_add,←pow_add] at h₈
  apply dvd_trans _ h₈
  apply pow_dvd_pow
  by_cases h : cordLive s u w p (U.rootMultiplicity a)
  · rw [if_pos h] at hfee
    rw [if_pos (hv h).2.2]
    omega
  rw [if_neg h] at hfee
  omega

end
section
variable {K : Type} [Field K] {L E R Q A : (Polynomial K)[X]} {d N H x y z m : ℕ} {j : Bool} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def wovenHeight (N x y v j l z t : ℕ) := 16 * (2*(3*N+2*x)) + 21*(1*(2*N+2*y)) + 4*v + 6*j+44*l+34*z+14*t

theorem woven_total {D:(Polynomial K)[X]} {V «Z» T:(Polynomial K)}
    (hQ : Q.natDegree=3) (hR : R.natDegree=2)
    (hL : L.natDegree=1) (hlp : L.IsPrimitive) (hE : E.natDegree=2) (hD : D.natDegree≤2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : U≠0)
    (hw : weighted Q N (3*N+x)) (hw' : weighted R N (2*N+y))
    (hV : resultant E D 2 2=G^2*V) (hv : V≠0) (hZ : wovenSlope E D=L*C (G*«Z»)) (hz : «Z»≠0) (hRL : resultant Q L 3 1≠0)
    (hRC : resultant Q (hasseDeriv 2 Q) 3 1≠0) (ht : T≠0)
    (hT : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(L*(R*C T)))) (μ i))
    (hdisc : polarDisc 3 Q≠0) (hd' : polarDisc 2 R≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤7) (hg:∀i∈I,G.eval (site i)≠0)
    (hc : gates I site value μ A (C U*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(L*E))) (μ i))
    (hd : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(L*D))) (μ i)) :
    let J := I.filter fun i => boundPoint (Q*R) R U (site i) (value i) (μ i)
    (∑i∈I,wovenCost (μ i)) ≤ wovenHeight N x y V.natDegree (resultant Q (hasseDeriv 2 Q) 3 1).natDegree
      (resultant Q L 3 1).natDegree «Z».natDegree T.natDegree+
      56*(∑i∈I,U.rootMultiplicity (site i))+7*J.card := by
  have hn₁ := mul_ne_zero (pow_ne_zero 16 hdisc) (pow_ne_zero 21 hd')
  have hn₂ := mul_ne_zero hn₁ (pow_ne_zero 4 hv)
  have hn₃ := mul_ne_zero hn₂ (pow_ne_zero 6 hRC)
  have hn₄ := mul_ne_zero hn₃ (pow_ne_zero 44 hRL)
  have hn₅ := mul_ne_zero hn₄ (pow_ne_zero 34 hz)
  have hn : wovenTest Q R L V «Z» T≠0 := mul_ne_zero hn₅ (pow_ne_zero _ ht)
  let s (i : ι) := 56*U.rootMultiplicity (site i)
  let t (i : ι) := if boundPoint (Q*R) R U (site i) (value i) (μ i) then 7 else 0
  let f (i : ι) := wovenCost (μ i) - (s i+t i)
  have hh : (∑i∈I,f i) ≤ (wovenTest Q R L V «Z» T).natDegree :=
    charge_length hn hi (fun i h =>
      woven_point (hμ i h) hQ hR hL hlp hE hD hq hr he he' hU hV hZ (hg i h) (hT i h)
        (hc i h).2.1 (hc i h).2.2 (hm i h) (hd i h))
  rw [wovenTest,natDegree_mul hn₅ (pow_ne_zero _ ht),natDegree_mul hn₄ (pow_ne_zero _ hz),
    natDegree_mul hn₃ (pow_ne_zero _ hRL),natDegree_mul hn₂ (pow_ne_zero _ hRC),
    natDegree_mul hn₁ (pow_ne_zero _ hv),natDegree_mul (pow_ne_zero _ hdisc) (pow_ne_zero _ hd'),
    natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow] at hh
  have h₆ : (polarDisc 3 Q).natDegree≤2*(3*N+2*x) := polarDisc_height (e:=2) hw
  have h₇ : (polarDisc 2 R).natDegree≤1*(2*N+2*y) := polarDisc_height (e:=1) hw'
  have htot : (∑i∈I,f i) ≤ wovenHeight N x y V.natDegree (resultant Q (hasseDeriv 2 Q) 3 1).natDegree
      (resultant Q L 3 1).natDegree «Z».natDegree T.natDegree :=
    hh.trans (by unfold wovenHeight;omega)
  have hs : ∑ i∈I,s i = 56*(∑ i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum]
  have ht : ∑ i∈I,t i = 7*(I.filter fun i =>
      boundPoint (Q*R) R U (site i) (value i) (μ i)).card := by
    unfold t
    rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]
  dsimp only
  rw [← hs,← ht]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right htot _) _)
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold f;omega

end
section
variable {K : Type} [Field K] {E D L R Q A : (Polynomial K)[X]} {d N H x y z m : ℕ} {U F G T : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
def wovenBill (I : Finset ι) (μ : ι→ℕ) (H N m : ℕ) :=
  (∑i∈I,wovenCost (μ i))+154*(6*N) ≤ 338*N+154*H+7*m

theorem woven_budget
    (hQ : Q.natDegree=3) (hR : R.natDegree=2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : F*G≠0)
    (hB : weighted (C (F*G)*(Q*R)) N (H-N)) (hH : 6*N≤H)
    (hE : weighted (Q*(L*E)) N (H+G.natDegree)) (hD : weighted (Q*(L*D)) N (H+G.natDegree))
    (hL : L.natDegree=1) (hlp : L.IsPrimitive) (hiQ:Irreducible Q)
    (hmk : pivotMark L E D=0) (hmv : Flux.Wedge E D G)
    (hl : E.natDegree=2) (hd : D.natDegree≤2)
    (hne : resultant E D 2 2≠0) (hdisc : polarDisc 3 Q≠0) (hdR : polarDisc 2 R≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤7) (hg : ∀i∈I,G.eval (site i)≠0)
    (hc : gates I site value μ A (C (F*G)*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(L*E))) (μ i))
    (hn : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(L*D))) (μ i))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree)
    (ht:T≠0) (hT:∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(L*(R*C T)))) (μ i))
    (hJ : (I.filter fun i =>
      boundPoint (Q*R) R (F*G) (site i) (value i) (μ i)).card + 2*(T.natDegree+Aster71.Plane.Cramer.crest N Q+Aster71.Plane.Cramer.crest N R+Aster71.Plane.Cramer.crest N L) ≤
        m+2*(H+G.natDegree)) :
    wovenBill I μ H N m := by
  have hq₀ := hq.ne_zero
  have he₀ : E≠0 := by exact ne_zero_of_natDegree_gt (by omega : 0<E.natDegree)
  have hd₀ : D≠0 := by rintro rfl;simp [resultant_zero_right] at hne
  have hr₀ := hr.ne_zero
  have hl₀:=hlp.ne_zero
  have h₀ : ∀ W:(Polynomial K)[X], W.natDegree=1 → resultant Q W 3 1≠0 := by
    intro W hW
    have hw : ¬ Q∣W := by
      intro h
      have := natDegree_le_of_dvd h (ne_zero_of_natDegree_gt (by omega : 0<W.natDegree))
      omega
    have h₁ := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<Q.natDegree)
      hW.le (hiQ.isRelPrime_iff_not_dvd.mpr hw)
    rwa [hQ] at h₁
  have hRL := h₀ L hL
  have hRC := h₀ _ (center_line (e:=2) hQ he)
  obtain ⟨«Z»,hz₀,hZ⟩:=woven_mark hl hd hne hL hlp (right_ne_zero_of_mul hU) hmv hmk
  obtain ⟨V,hV⟩ := hmv.result hl.le
  rw [hV] at hne
  have h₄' := crest_weighted_iff.mpr hD
  rw [crest_mul hq₀ (mul_ne_zero hl₀ hd₀),crest_mul hl₀ hd₀] at h₄'
  have h₁ := crest_weighted_iff.mpr hB
  have h₂ := crest_weighted_iff.mpr hE
  rw [crest_mul (C_ne_zero.mpr hU) (mul_ne_zero hq₀ hr₀),crest_mul hq₀ hr₀] at h₁
  rw [crest_mul hq₀ (mul_ne_zero hl₀ he₀),crest_mul hl₀ he₀] at h₂
  have h₃ := crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq₀)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr₀)
  rw [hQ] at hx
  rw [hR] at hy
  obtain ⟨t,ht₀⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hl₀)
  rw [hL] at ht₀
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hH
  have he₁ := crest_floor (N:=N) he₀
  rw [hl] at he₁
  have hw : weighted E N (2*N+(z+G.natDegree-x-t)) := crest_weighted_iff.mp (by omega)
  have hw' : weighted D N (2*N+(z+G.natDegree-x-t)) := crest_weighted_iff.mp (by omega)
  have ht := woven_total hQ hR hL hlp hl hd hq hr he he' hU (crest_weighted_iff.mp hx.le)
    (crest_weighted_iff.mp hy.le) hV (right_ne_zero_of_mul hne) hZ hz₀ hRL hRC ht hT hdisc hdR hi hμ hg hc hm hn
  have hh := degree_resultant hw hw'
  rw [hV,natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),natDegree_pow] at hh
  have hwL : weighted L N (1*N+t) := crest_weighted_iff.mp ht₀.le
  have hwQ : weighted Q N (3*N+x) := crest_weighted_iff.mp hx.le
  have hh₂ := degree_resultant hwQ hwL
  have hh₄ := degree_resultant hwQ (center_weight (e:=2) hwQ)
  have hh₃ := crest_weighted_iff.mpr (woven_weight hw hw')
  have hnG := mul_ne_zero (right_ne_zero_of_mul hU) hz₀
  have hh₅ := crest_scalar N hnG
  rw [natDegree_mul (right_ne_zero_of_mul hU) hz₀] at hh₅
  rw [hZ,crest_mul hl₀ (C_ne_zero.mpr hnG)] at hh₃
  dsimp only [wovenHeight] at ht
  unfold wovenBill
  omega

end
section
variable {K : Type} [Field K] {E D : (Polynomial K)[X]} {u w p t v r : ℕ} {s : Bool}
open scoped Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
def wideCost (u:ℕ) := [0,0,47,126,287,463,715,973].getD u 0

private theorem wide_table (s b : Bool) :
    ∀u : Fin 8, ∀w : Fin 4, ∀p : Fin 3, ∀r : Fin 2,
    cordV s w≤3 → (s=false → 1≤w.val) →
    (b=true → u.val≤w.val+p.val+1) →
    (s=true → b=true → u.val=w.val+p.val+1 → 1≤p.val ∧ p.val+1≤2) →
    let t := if b then 0 else max 1 (u.val-1-w.val-p.val)
    wideCost u ≤ 41*floorDisc 3 w (cordV s w)+41*floorDisc 2 p (spokeV s u w p t)+
      6*spokeRate (u.val-w.val-r.val)+0*wovenHead s w+79*(w.val*r.val)+
      76*wovenFee r (u.val-w.val-r.val)+0*(u.val-w.val-r.val-p.val)+(132*t+(if cordLive s u w p t then 0 else 0)) := by
  cases s <;> cases b <;> decide +kernel

theorem wide_bound (hu : u≤7) (hw : w≤3)
    (hp : p≤2) (hr:r≤1) (hk : cordV s w≤3) (hs : s=false → 1≤w) (ht : u-1≤t+(w+p))
    (hv : cordLive s u w p t → 1≤p ∧ p+1≤2) :
    wideCost u ≤ 41*floorDisc 3 w (cordV s w)+41*floorDisc 2 p (spokeV s u w p t)+
      6*spokeRate (u-w-r)+0*wovenHead s w+79*(w*r)+
      76*wovenFee r (u-w-r)+0*(u-w-r-p)+(132*t+(if cordLive s u w p t then 0 else 0)) := by
  have h (b : Bool) := wide_table s b ⟨u,by omega⟩ ⟨w,by omega⟩ ⟨p,by omega⟩ ⟨r,by omega⟩ hk hs
  dsimp only at h
  by_cases hz : t=0
  · subst t
    exact h true (fun _ => by omega) (fun a _ he => hv ⟨a,rfl,he⟩)
  have h₁ := h false (by simp) (by simp)
  simp only [spokeV,cordLive,Bool.false_eq_true,if_false,show max 1 (u-1-w-p)≠0 by omega,hz,
    false_and,and_false,Nat.add_zero] at h₁ ⊢
  exact h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

theorem wide_rel (u:ℕ) (hu:u≤7) : 2*wovenCost u ≤ wideCost u+17 := by
  interval_cases u <;> decide +kernel

end
section
variable {K : Type} [Field K] {D Q E R A L : (Polynomial K)[X]} {a b : K} {U G V «Z» : (Polynomial K)}
  {u:ℕ}
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000
def wideTest (Q R L : (Polynomial K)[X]) (V «Z»:(Polynomial K)) :=
  (polarDisc 3 Q)^41*(polarDisc 2 R)^41*V^6*
    (resultant Q L 3 1)^79*«Z»^76

theorem wide_point (hu : u≤7)
    (hQ : Q.natDegree=3) (hR : R.natDegree=2)
    (hL : L.natDegree=1) (hlp : L.IsPrimitive) (hE : E.natDegree=2) (hD : D.natDegree≤2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : U≠0)
    (hV : resultant E D 2 2=G^2*V) (hZ : wovenSlope E D=L*C (G*«Z»)) (hg : G.eval a≠0)
    (hB : Koala29.Contact.Syl.ordinary (moved a b (C U*(Q*R))) (u-1))
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*(Q*R))) (u-1+2))
    (hₑ : Koala29.Contact.Syl.ordinary (moved a b (Q*(L*E))) u) (hₓ : Koala29.Contact.Syl.ordinary (moved a b (Q*(L*D))) u) :
    («X»-C a)^(wideCost u-(132*U.rootMultiplicity a+
      (if boundPoint (Q*R) R U a b u then 0 else 0))) ∣ wideTest Q R L V «Z» := by
  obtain ⟨w,hw,hw'⟩ := pick_exact (moved_full a b hq)
  obtain ⟨p,hp,hp'⟩ := pick_exact (moved_full a b hr)
  rw [moved_natDegree,hQ] at hw'
  rw [moved_natDegree,hR] at hp'
  obtain ⟨r,hl,hl'⟩ := pick_exact (moved_full a b hlp)
  rw [moved_natDegree,hL] at hl'
  obtain ⟨s,hk,hk',hs,hk₁⟩ := cord_exact (e:=3) hw (prim_moved hq a b) (by rw [moved_natDegree,hQ])
  have hv := cord_live (by omega : R.natDegree≤3) hr hp hU hs (vertical_contact hc)
  have hfee' := vertical_contact hc
  rw [map_mul,moved_cast,map_mul] at hB hfee'
  have ht := exact_le (hw.mul hp) (ordinary_scalar hU hB)
  have h₁ : («X»-C a)^(floorDisc 3 w (cordV s w)) ∣ polarDisc 3 Q := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=2) hQ he]
    exact floor_disc hw.low hk₁
  have h₂ : («X»-C a)^(floorDisc 2 p (spokeV s u w p (U.rootMultiplicity a))) ∣ polarDisc 2 R := by
    rw [←xd_taylor,←polarDisc_moved a b (e:=1) hR he']
    apply floor_disc hp.low
    unfold spokeV
    split
    · next h =>
        apply vertical_sharp (hs h.1)
        rw [show w+(p+1)=u by rw [h.2.2];omega]
        exact vertical_scalar hU hfee' h.2.1
    exact flat.mpr (ordinary_fiber hp.low)
  rw [map_mul,map_mul] at hₑ hₓ
  have hₑ' := exact_cut hl (exact_cut hw hₑ)
  have hₓ' := exact_cut hl (exact_cut hw hₓ)
  have h₃ : («X»-C a)^spokeRate (u-w-r) ∣ V := by
    have hx := spoke_result (by rw [moved_natDegree,hE]) hₑ' hₓ'
    have h₀:=moved_resultant (R:=E) a b hD
    rw [hE] at h₀
    rw [h₀,hV,taylor_mul] at hx
    rw [←xd_taylor]
    apply prime_X.pow_dvd_of_dvd_mul_left _ _ hx
    rw [X_dvd_iff,taylor_coeff_zero,eval_pow]
    exact pow_ne_zero _ hg
  have h₅ : («X»-C a)^(w*r) ∣ resultant Q L 3 1 := by
    have hx := order_resultant (q:=1) hw' hw.low hl.low
    have h₀ := moved_resultant (R:=Q) a b hL.le
    rw [hQ] at h₀
    rw [←xd_taylor,←h₀]
    exact hx
  have h₆ : («X»-C a)^wovenFee r (u-w-r) ∣ «Z» := by
    have hx := woven_order hE.le hD hₑ' hₓ'
    rw [hZ,map_mul,moved_cast] at hx
    have h₀ := exact_cut hl hx 0
    rw [Nat.sub_zero,coeff_C_zero,taylor_mul] at h₀
    rw [←xd_taylor]
    apply prime_X.pow_dvd_of_dvd_mul_left _ _ h₀
    rw [X_dvd_iff,taylor_coeff_zero]
    exact hg
  have hfee := wide_bound hu hw' hp' hl' hk hk' (by omega : u-1≤U.rootMultiplicity a+(w+p))
    (fun h => ⟨(hv h).1,by rw [←hR];exact (hv h).2.1⟩)
  have h₈ := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
    (pow_dvd_pow_of_dvd h₁ 41) (pow_dvd_pow_of_dvd h₂ 41)) (pow_dvd_pow_of_dvd h₃ 6))
    (pow_dvd_pow_of_dvd h₅ 79)) (pow_dvd_pow_of_dvd h₆ 76)
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add,←pow_add] at h₈
  apply dvd_trans _ h₈
  apply pow_dvd_pow
  by_cases h : cordLive s u w p (U.rootMultiplicity a)
  · rw [if_pos h] at hfee
    rw [if_pos (hv h).2.2]
    omega
  rw [if_neg h] at hfee
  omega

end
section
variable {K : Type} [Field K] {L E R Q A : (Polynomial K)[X]} {d N H x y z m : ℕ} {j : Bool} {U F G : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def wideHeight (N x y v l z : ℕ) := 41 * (2*(3*N+2*x)) + 41*(1*(2*N+2*y)) + 6*v+79*l+76*z

theorem wide_total {D:(Polynomial K)[X]} {V «Z»:(Polynomial K)}
    (hQ : Q.natDegree=3) (hR : R.natDegree=2)
    (hL : L.natDegree=1) (hlp : L.IsPrimitive) (hE : E.natDegree=2) (hD : D.natDegree≤2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : U≠0)
    (hw : weighted Q N (3*N+x)) (hw' : weighted R N (2*N+y))
    (hV : resultant E D 2 2=G^2*V) (hv : V≠0) (hZ : wovenSlope E D=L*C (G*«Z»)) (hz : «Z»≠0) (hRL : resultant Q L 3 1≠0)
    (hdisc : polarDisc 3 Q≠0) (hd' : polarDisc 2 R≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤7) (hg:∀i∈I,G.eval (site i)≠0)
    (hc : gates I site value μ A (C U*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(L*E))) (μ i))
    (hd : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(L*D))) (μ i)) :
    let J := I.filter fun i => boundPoint (Q*R) R U (site i) (value i) (μ i)
    (∑i∈I,wideCost (μ i)) ≤ wideHeight N x y V.natDegree (resultant Q L 3 1).natDegree «Z».natDegree+
      132*(∑i∈I,U.rootMultiplicity (site i))+0*J.card := by
  have hn₁ := mul_ne_zero (pow_ne_zero 41 hdisc) (pow_ne_zero 41 hd')
  have hn₂ := mul_ne_zero hn₁ (pow_ne_zero 6 hv)
  have hn₃ := mul_ne_zero hn₂ (pow_ne_zero 79 hRL)
  have hn : wideTest Q R L V «Z»≠0 := mul_ne_zero hn₃ (pow_ne_zero _ hz)
  let s (i : ι) := 132*U.rootMultiplicity (site i)
  let t (i : ι) := if boundPoint (Q*R) R U (site i) (value i) (μ i) then 0 else 0
  let f (i : ι) := wideCost (μ i) - (s i+t i)
  have hh : (∑i∈I,f i) ≤ (wideTest Q R L V «Z»).natDegree :=
    charge_length hn hi (fun i h =>
      wide_point (hμ i h) hQ hR hL hlp hE hD hq hr he he' hU hV hZ (hg i h)
        (hc i h).2.1 (hc i h).2.2 (hm i h) (hd i h))
  rw [wideTest,natDegree_mul hn₃ (pow_ne_zero _ hz),natDegree_mul hn₂ (pow_ne_zero _ hRL),
    natDegree_mul hn₁ (pow_ne_zero _ hv),natDegree_mul (pow_ne_zero _ hdisc) (pow_ne_zero _ hd'),
    natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow,natDegree_pow] at hh
  have h₆ : (polarDisc 3 Q).natDegree≤2*(3*N+2*x) := polarDisc_height (e:=2) hw
  have h₇ : (polarDisc 2 R).natDegree≤1*(2*N+2*y) := polarDisc_height (e:=1) hw'
  have htot : (∑i∈I,f i) ≤ wideHeight N x y V.natDegree (resultant Q L 3 1).natDegree «Z».natDegree :=
    hh.trans (by unfold wideHeight;omega)
  have hs : ∑ i∈I,s i = 132*(∑ i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum]
  have ht : ∑ i∈I,t i = 0*(I.filter fun i =>
      boundPoint (Q*R) R U (site i) (value i) (μ i)).card := by
    unfold t
    rw [←sum_filter,sum_const,smul_eq_mul,mul_comm]
  dsimp only
  rw [← hs,← ht]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right htot _) _)
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold f;omega

end
section
variable {K : Type} [Field K] {E D L R Q A : (Polynomial K)[X]} {d N H x y z m : ℕ} {U F G T : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
theorem wide_budget
    (hQ : Q.natDegree=3) (hR : R.natDegree=2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : F*G≠0)
    (hB : weighted (C (F*G)*(Q*R)) N (H-N)) (hH : 6*N≤H)
    (hE : weighted (Q*(L*E)) N (H+G.natDegree)) (hD : weighted (Q*(L*D)) N (H+G.natDegree))
    (hL : L.natDegree=1) (hlp : L.IsPrimitive) (hiQ:Irreducible Q)
    (hmk : pivotMark L E D=0) (hmv : Flux.Wedge E D G)
    (hl : E.natDegree=2) (hd : D.natDegree≤2)
    (hne : resultant E D 2 2≠0) (hdisc : polarDisc 3 Q≠0) (hdR : polarDisc 2 R≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤7) (hg : ∀i∈I,G.eval (site i)≠0)
    (hc : gates I site value μ A (C (F*G)*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(L*E))) (μ i))
    (hn : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(L*D))) (μ i))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree)
    (hs:I.card≤2*N) : wovenBill I μ H N (2*N) := by
  have hq₀ := hq.ne_zero
  have he₀ : E≠0 := by exact ne_zero_of_natDegree_gt (by omega : 0<E.natDegree)
  have hd₀ : D≠0 := by rintro rfl;simp [resultant_zero_right] at hne
  have hr₀ := hr.ne_zero
  have hl₀:=hlp.ne_zero
  have h₀ : ∀ W:(Polynomial K)[X], W.natDegree=1 → resultant Q W 3 1≠0 := by
    intro W hW
    have hw : ¬ Q∣W := by
      intro h
      have := natDegree_le_of_dvd h (ne_zero_of_natDegree_gt (by omega : 0<W.natDegree))
      omega
    have h₁ := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<Q.natDegree)
      hW.le (hiQ.isRelPrime_iff_not_dvd.mpr hw)
    rwa [hQ] at h₁
  have hRL := h₀ L hL
  obtain ⟨«Z»,hz₀,hZ⟩:=woven_mark hl hd hne hL hlp (right_ne_zero_of_mul hU) hmv hmk
  obtain ⟨V,hV⟩ := hmv.result hl.le
  rw [hV] at hne
  have h₄' := crest_weighted_iff.mpr hD
  rw [crest_mul hq₀ (mul_ne_zero hl₀ hd₀),crest_mul hl₀ hd₀] at h₄'
  have h₁ := crest_weighted_iff.mpr hB
  have h₂ := crest_weighted_iff.mpr hE
  rw [crest_mul (C_ne_zero.mpr hU) (mul_ne_zero hq₀ hr₀),crest_mul hq₀ hr₀] at h₁
  rw [crest_mul hq₀ (mul_ne_zero hl₀ he₀),crest_mul hl₀ he₀] at h₂
  have h₃ := crest_scalar N hU
  rw [natDegree_mul (left_ne_zero_of_mul hU) (right_ne_zero_of_mul hU)] at h₃
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hq₀)
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hr₀)
  rw [hQ] at hx
  rw [hR] at hy
  obtain ⟨t,ht₀⟩ := Nat.exists_eq_add_of_le (crest_floor (N:=N) hl₀)
  rw [hL] at ht₀
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hH
  have he₁ := crest_floor (N:=N) he₀
  rw [hl] at he₁
  have hw : weighted E N (2*N+(z+G.natDegree-x-t)) := crest_weighted_iff.mp (by omega)
  have hw' : weighted D N (2*N+(z+G.natDegree-x-t)) := crest_weighted_iff.mp (by omega)
  have ht := wide_total hQ hR hL hlp hl hd hq hr he he' hU (crest_weighted_iff.mp hx.le)
    (crest_weighted_iff.mp hy.le) hV (right_ne_zero_of_mul hne) hZ hz₀ hRL hdisc hdR hi hμ hg hc hm hn
  have hh := degree_resultant hw hw'
  rw [hV,natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),natDegree_pow] at hh
  have hwL : weighted L N (1*N+t) := crest_weighted_iff.mp ht₀.le
  have hwQ : weighted Q N (3*N+x) := crest_weighted_iff.mp hx.le
  have hh₂ := degree_resultant hwQ hwL
  have hh₃ := crest_weighted_iff.mpr (woven_weight hw hw')
  have hnG := mul_ne_zero (right_ne_zero_of_mul hU) hz₀
  have hh₅ := crest_scalar N hnG
  rw [natDegree_mul (right_ne_zero_of_mul hU) hz₀] at hh₅
  rw [hZ,crest_mul hl₀ (C_ne_zero.mpr hnG)] at hh₃
  dsimp only [wideHeight] at ht
  have hj := Finset.sum_le_sum (s:=I) (fun i h => wide_rel (μ i) (hμ i h))
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at hj
  unfold wovenBill
  omega

end
section
open scoped Classical
section
variable {k K:Type} [Field k] [Field K] {ι:k→+*K} {R A D:(Polynomial K)[X]} {G H W J:(Polynomial K)} {n m:ℕ}
set_option maxHeartbeats 360000
set_option maxRecDepth 23000
def canal (G H:(Polynomial K)) (A D:(Polynomial K)[X]) := C G*D-C H*A

def CanalRay (ι:k→+*K) (R A D:(Polynomial K)[X]) (G H:(Polynomial K)) :=
  ∀x:k, ∃ (ρ:K→+*K) (f:(Polynomial K)), (∀y,ρ (ι y)=ι y) ∧ IsUnit f ∧ R.map (mapRingHom ρ)=C f*R ∧
    A.map (mapRingHom ρ)=A-C (C (ι x))*D ∧ D.map (mapRingHom ρ)=D ∧
    G.map ρ=G-C (ι x)*H ∧ H.map ρ=H

theorem canal_red (R A D:(Polynomial K)[X]) (G H:(Polynomial K)) :
    G∣resultant R (canal G H A D) 2 6-(-H)^2*resultant R A 2 6 := by
  let φ := Ideal.Quotient.mk (Ideal.span ({G} : Set (Polynomial K)))
  have h (R : (Polynomial K)) : G∣R ↔ φ R=0 := by
    rw [show φ = Ideal.Quotient.mk (Ideal.span ({G} : Set (Polynomial K))) by rfl,
      Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  rw [h,_root_.map_sub,←resultant_map_map,canal,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_mul,map_C,map_C,(h _).mp (dvd_refl G),map_zero,zero_mul,zero_sub,
    ← neg_mul,← map_neg,resultant_C_mul_right,resultant_map_map,_root_.map_mul,
    map_pow,map_neg,sub_self]

theorem canal_powers (h₀:J∣(G*W)^n) (h₁:J∣(resultant R A 2 6)^m) (D:(Polynomial K)[X]) (H:(Polynomial K)) :
    J∣(resultant R (canal G H A D) 2 6*W)^(n+m) := by
  obtain ⟨V,hV⟩ := canal_red R A D G H
  rw [sub_eq_iff_eq_add.mp hV,add_mul,mul_right_comm G,add_pow]
  apply Finset.dvd_sum
  intro i hi
  by_cases h : n ≤ i
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (h₀.trans (pow_dvd_pow _ h)) (V^i) |>.trans (by simp only [mul_pow,dvd_refl])) _) _
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_right
  rw [mul_pow,mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h₁.trans (pow_dvd_pow _ (by omega))) _) _

theorem canal_at (R A D:(Polynomial K)[X]) (x:K) :
    (pencil R A D 2 6).eval (C x)=resultant R (A-C (C x)*D) 2 6 := by
  rw [pencil_at,show C (C x)*D-A=C (-1)*(A-C (C x)*D) by rw [map_neg,map_one];ring,
    resultant_C_mul_right]
  simp

theorem canal_free (B : (Polynomial K)) (f:(Polynomial K)) (hf:IsUnit f) : (f*B).natDegree=B.natDegree := by
  by_cases hb:B=0
  · rw [hb,mul_zero]
  rw [natDegree_mul hf.ne_zero hb,natDegree_eq_zero_of_isUnit hf,zero_add]

theorem canal_sweep [Infinite k] (h:CanalRay ι R A D G H)
    (hW:W≠0) (h₀:J∣(G*W)^n) (h₁:J∣(resultant R A 2 6)^m)
    (h₂:resultant R (canal G H A D) 2 6≠0)
    (h₃:∀ρ:K→+*K,(∀x,ρ (ι x)=ι x) → W.map ρ=W) :
    ∃ V:(Polynomial K), V.natDegree=J.natDegree ∧
      (∀ j,((C G-«X»*C H)^n).coeff j*W^n ∈ cover V ((G*W)^n).natDegree) ∧
      (∀ j,((pencil R A D 2 6)^m).coeff j ∈ cover V ((resultant R A 2 6)^m).natDegree) := by
  choose ρ f hρ hf hr ha hd hg hh using h
  let «Z»:=resultant R (canal G H A D) 2 6*W
  have hZ:«Z»≠0:=mul_ne_zero h₂ hW
  have hv (x:k) : J.map (ρ x)∣«Z»^(n+m) := by
    have hc : (canal G H A D).map (mapRingHom (ρ x))=canal G H A D := by
      rw [canal,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,map_C,map_C,
        ha,hd,show mapRingHom (ρ x) G=G-C (ι x)*H from hg x,
        show mapRingHom (ρ x) H=H from hh x,map_sub,map_mul]
      ring
    have ht := map_dvd (mapRingHom (ρ x)) (canal_powers h₀ h₁ D H)
    rw [map_pow, _root_.map_mul,←resultant_map_map,hc,hr,resultant_C_mul_left,
      show (mapRingHom (ρ x)) W=W from h₃ _ (hρ x),mul_assoc,mul_pow] at ht
    exact (((hf x).pow 6).pow (n+m)).isRelPrime_right.dvd_of_dvd_mul_left ht
  obtain ⟨V,M,hM,hm⟩ := repeated_dvd (pow_ne_zero _ hZ) _ hv
  obtain ⟨x,hx⟩:=hM.nonempty
  refine ⟨V,(hm x hx).2.trans (natDegree_map _),?_,?_⟩
  · intro j
    rw [←coeff_mul_C]
    refine coeff_space _ (hM.image ι.injective.injOn) ?_ j
    rintro _ ⟨a,ha',rfl⟩
    have hp : ((G*W)^n).map (ρ a)=(G.map (ρ a)*W)^n := by
      rw [Polynomial.map_pow,Polynomial.map_mul,h₃ _ (hρ a)]
    rw [eval_mul,eval_C,eval_pow,eval_sub,eval_C,eval_mul,eval_X,eval_C,←hg,←mul_pow,←hp]
    have he := Polynomial.map_dvd (ρ a) h₀
    exact cover_iff.mpr ⟨(hm a ha').1.trans he,natDegree_map_le⟩
  · refine coeff_space _ (hM.image ι.injective.injOn) ?_
    rintro _ ⟨a,ha',rfl⟩
    rw [eval_pow,canal_at,←ha]
    have ht := map_dvd (mapRingHom (ρ a)) h₁
    have hu := natDegree_map_le (f:=ρ a) (p:=(resultant R A 2 6)^m)
    change ((mapRingHom (ρ a)) _).natDegree ≤ _ at hu
    rw [map_pow,←resultant_map_map,hr,resultant_C_mul_left,mul_pow] at ht hu
    rw [canal_free _ _ (((hf a).pow 6).pow m)] at hu
    exact cover_iff.mpr ⟨(((hf a).pow 6).pow m).isRelPrime_right.dvd_of_dvd_mul_left
      ((hm a ha').1.trans ht),hu⟩

end
section
variable {k K:Type} [Field k] [Field K] {ι:k→+*K} {R A D:(Polynomial K)[X]} {G H W J g q V:(Polynomial K)} {n m:ℕ}
set_option maxHeartbeats 280000
set_option maxRecDepth 23000
theorem canal_zero (R A D:(Polynomial K)[X]) : (pencil R A D 2 6).eval 0=resultant R A 2 6 := by
  have ht := canal_at R A D (0:K)
  rw [_root_.map_zero,_root_.map_zero,zero_mul,sub_zero] at ht
  exact ht

theorem canal_intercept (G H:(Polynomial K)) (n:ℕ) : ((C G-«X»*C H)^n).coeff 0=G^n := by
  rw [coeff_zero_eq_eval_zero,eval_pow,eval_sub,eval_C,eval_mul,eval_X,zero_mul,sub_zero]

theorem CanalRay.share [Infinite k] (h:CanalRay ι R A D G H)
    (hW:W≠0) (h₀:J∣(G*W)^n) (h₁:resultant R A 2 6=J*q) (hq:IsRelPrime q (G*W))
    (hr:resultant R A 2 6≠0)
    (h₂:resultant R (canal G H A D) 2 6≠0)
    (h₃:∀ρ:K→+*K,(∀x,ρ (ι x)=ι x) → W.map ρ=W) :
    ∀j,(pencil R A D 2 6).coeff j ∈ cover J (resultant R A 2 6).natDegree := by
  obtain ⟨V,hv,hv₀,hv₁⟩ := canal_sweep h hW h₀
    (show J∣(resultant R A 2 6)^1 by rw [pow_one,h₁];exact dvd_mul_right ..) h₂ h₃
  simp only [pow_one] at hv₁
  have hw := (cover_iff.mp (hv₀ 0)).1
  rw [canal_intercept,←mul_pow] at hw
  have hz := (cover_iff.mp (hv₁ 0)).1
  rw [coeff_zero_eq_eval_zero,canal_zero,h₁] at hz
  have hV := (hq.pow_right.of_dvd_right hw).symm.dvd_of_dvd_mul_right hz
  rw [h₁] at hr
  have hj := (associated_of_dvd_of_natDegree_le hV (left_ne_zero_of_mul hr) hv.ge).dvd_dvd.2
  intro j
  exact cover_iff.mpr ⟨hj.trans (cover_iff.mp (hv₁ j)).1,(cover_iff.mp (hv₁ j)).2⟩

theorem CanalRay.strip [Infinite k] (h:CanalRay ι R A D G H)
    (hg:G=g*V) (h₁:g∣(resultant R A 2 6)^m) (hv:IsRelPrime V (resultant R A 2 6))
    (hG:G≠0) (h₂:resultant R (canal G H A D) 2 6≠0) : g∣H := by
  obtain ⟨L,hL,h₀,h₃⟩ := canal_sweep h one_ne_zero
    (show g∣(G*1)^1 by rw [pow_one,mul_one,hg];exact dvd_mul_right ..)
    h₁ h₂ (fun _ _=>Polynomial.map_one ..)
  simp only [pow_one,mul_one] at h₀
  have hw := (cover_iff.mp (h₀ 0)).1
  rw [coeff_zero_eq_eval_zero,eval_sub,eval_C,eval_mul,eval_X,zero_mul,sub_zero,hg] at hw
  have hz := (cover_iff.mp (h₃ 0)).1
  rw [coeff_zero_eq_eval_zero,eval_pow,canal_zero] at hz
  have hV := (hv.pow_right.of_dvd_right hz).symm.dvd_of_dvd_mul_right hw
  rw [hg] at hG
  have hj := (associated_of_dvd_of_natDegree_le hV (left_ne_zero_of_mul hG) hL.ge).dvd_dvd.2
  have ht := (cover_iff.mp (h₀ 1)).1
  rw [coeff_sub,coeff_C,if_neg Dp,coeff_X_mul,coeff_C_zero,zero_sub,dvd_neg] at ht
  exact hj.trans ht

end
end
section
open QuadTaylor.Singular.Fine.Arrow QuadTaylor.Singular.Fine.Arrow.Origin
open scoped Classical
variable {k:Type} [Field k] {σ τ:Frozen k→+*Frozen k} {A B:MvPolynomial (Fin 4) k}
    {P₀:k[X][X]} {Q R:(Frozen k)[X][X]} {F:k[X]} {G:(Frozen k)[X]}
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
def PlaneMoves (σ:Frozen k→+*Frozen k) : Prop :=
  ∀ x:k, ∃ ρ:Frozen k→+*Frozen k, (∀y,ρ (Aster71.Plane.Cramer.incl k y)=Aster71.Plane.Cramer.incl k y) ∧
    ∀A:MvPolynomial (Fin 4) k, MvPolynomial.degreeOf 2 A≤1 ∧ MvPolynomial.degreeOf 3 A≤1 →
    let P:=polar k A
    let D:=P.map (mapRingHom σ)-P
    P.map (mapRingHom ρ)=P-C (C (Aster71.Plane.Cramer.incl k x))*D ∧ D.map (mapRingHom ρ)=D

theorem left_moves (hσ:∀A:MvPolynomial (Fin 4) k,
    (polar k A).map (mapRingHom σ)=polar k (nudge k A)) : PlaneMoves σ := by
  intro x
  obtain ⟨ρ,hρ⟩ := slide_lift x
  refine ⟨ρ,hρ.1,fun A hA=>?_⟩
  dsimp only
  rw [hσ]
  exact ⟨(hρ.2 A).trans (slide_affine x A hA.1),drift_invariant hρ hA.1⟩

theorem right_moves (hσ:∀A:MvPolynomial (Fin 4) k,
    (polar k A).map (mapRingHom σ)=polar k (nudgeT k A)) : PlaneMoves σ := by
  intro x
  obtain ⟨ρ,hρ⟩ := slide_lift x
  obtain ⟨φ,hφ⟩ := flip23_lift k
  refine ⟨φ.comp (ρ.comp φ),fun y=>by simp only [RingHom.comp_apply,hφ.1,hρ.1],fun A hA=>?_⟩
  have hd : MvPolynomial.degreeOf 2 (flip23 A)≤1 := (flip_degree A 3).le.trans hA.2
  have ht : (polar k A).map (mapRingHom σ)-polar k A=(drift k (flip23 A)).map (mapRingHom φ) := by
    rw [hσ,drift,Polynomial.map_sub,hφ.2.2,hφ.2.2,twice_flip]
    rfl
  dsimp only
  rw [ht,←mapRingHom_comp,←mapRingHom_comp,←Polynomial.map_map,←Polynomial.map_map,
    ←Polynomial.map_map,←Polynomial.map_map,hφ.involutive,drift_invariant hρ hd]
  rw [hφ.2.2,hρ.2,slide_affine x _ hd,Polynomial.map_sub,Polynomial.map_mul,map_C,
    hφ.2.2,twice_flip,show mapRingHom φ (C (Aster71.Plane.Cramer.incl k x))=C (Aster71.Plane.Cramer.incl k x) by
      change (C (Aster71.Plane.Cramer.incl k x)).map φ=_
      rw [map_C,hφ.1]]
  exact ⟨rfl,rfl⟩

theorem canal_static (hρ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hf:(fixedPlane k P₀).IsPrimitive) (hp:(fixedPlane k P₀).natDegree=5)
    (h:fixedPlane k P₀=Q*R) (hi:Irreducible Q) (hq:Q.natDegree=3) :
    ∃ f:(Frozen k)[X], IsUnit f ∧ R.map (mapRingHom σ)=C f*R := by
  have ht : Q∣fixedPlane k P₀ := by rw [h];exact dvd_mul_right ..
  obtain ⟨M,hM⟩:=branch_grab hf hi ht ht (by omega) hρ
  have h₀ := congrArg (fun P:(Frozen k)[X][X] => P.map (mapRingHom σ)) h
  rw [fixed_plane_map hρ,Polynomial.map_mul,hM,mul_assoc] at h₀
  have hn:=hf.ne_zero
  rw [h₀] at hn
  have hm:=left_ne_zero_of_mul (right_ne_zero_of_mul hn)
  have hl : M.natDegree=0 := by
    have hh := natDegree_mul hi.ne_zero hm
    rw [←hM,natDegree_map_eq_of_injective
      (show Function.Injective (mapRingHom σ) from Polynomial.map_injective _ σ.injective)] at hh
    omega
  rw [eq_C_of_natDegree_eq_zero hl] at h₀
  have hU:IsUnit (M.coeff 0):= hf _ (by rw [h₀];exact dvd_mul_of_dvd_right (dvd_mul_right ..) _)
  obtain ⟨f,hf'⟩:=isUnit_iff_exists_inv'.mp hU
  refine ⟨f,IsUnit.of_mul_eq_one _ hf',?_⟩
  have h₁:=mul_left_cancel₀ hi.ne_zero (h.symm.trans h₀)
  nth_rw 2 [h₁]
  rw [←mul_assoc,←map_mul,hf',map_one,one_mul]

theorem plane_canal (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hmove:PlaneMoves σ)
    (hA:MvPolynomial.degreeOf 2 A≤1 ∧ MvPolynomial.degreeOf 3 A≤1)
    (hb:MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (hf:(fixedPlane k P₀).IsPrimitive) (hp:(fixedPlane k P₀).natDegree=5)
    (h:fixedPlane k P₀=Q*R) (hi:Irreducible Q) (hq:Q.natDegree=3)
    (hB:polar k B=C (F.map (Aster71.Plane.Cramer.incl k)*G)*fixedPlane k P₀) (hU:F.map (Aster71.Plane.Cramer.incl k)*G≠0) :
    CanalRay (Aster71.Plane.Cramer.incl k) R (polar k A) ((polar k A).map (mapRingHom σ)-polar k A)
      G (G.map σ-G) := by
  intro x
  obtain ⟨ρ,hρ,h₀⟩:=hmove x
  obtain ⟨f,hf',h₁⟩:=canal_static hρ hf hp h hi hq
  obtain ⟨h₂,h₃⟩:=h₀ A hA
  refine ⟨ρ,f,hρ,hf',h₁,h₂,h₃,?_⟩
  let T:=C (F.map (Aster71.Plane.Cramer.incl k))*fixedPlane k P₀
  have hT:T≠0:=mul_ne_zero (C_ne_zero.mpr (left_ne_zero_of_mul hU)) hf.ne_zero
  have hT' (u:Frozen k→+*Frozen k) (hu:∀x,u (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) :
      T.map (mapRingHom u)=T := by
    rw [show T=_ from rfl,Polynomial.map_mul,map_C,fixed_plane_map hu]
    exact congrArg (fun v:(Frozen k)[X]=>C v*fixedPlane k P₀) (fixed_map hu F)
  have hB' : polar k B=C G*T := by rw [hB,map_mul];unfold T;ring
  have hD : (polar k B).map (mapRingHom σ)-polar k B=C (G.map σ-G)*T := by
    rw [hB',Polynomial.map_mul,map_C,hT' σ hσ,map_sub]
    rw [_root_.sub_mul (C (G.map σ)) (C G) T]
    rfl
  obtain ⟨hr,hr'⟩:=h₀ B hb
  rw [hD,hB',Polynomial.map_mul,map_C,hT' ρ hρ,←mul_assoc (C (C (Aster71.Plane.Cramer.incl k x))) (C (G.map σ-G)) T,←_root_.sub_mul (C G) _ T,←map_mul,←_root_.map_sub C G (C (Aster71.Plane.Cramer.incl k x)*(G.map σ-G))] at hr
  rw [hD,Polynomial.map_mul,map_C,hT' ρ hρ] at hr'
  exact ⟨C_injective (mul_right_cancel₀ hT hr),C_injective (mul_right_cancel₀ hT hr')⟩

end
section
open scoped Classical
section
variable {k K:Type} [Field k] [Field K] {ι:k→+*K} {R A D E T:(Polynomial K)[X]}
    {G H W J g q V a b «Z»:(Polynomial K)} {n m y:ℕ}
set_option maxHeartbeats 350000
set_option maxRecDepth 23000
structure CanalSide (R A E:(Polynomial K)[X]) (J g:(Polynomial K)) (y:ℕ) : Prop where
  free : resultant R E 2 6≠0
  strip : J*g^2∣resultant R E 2 6
  coeff : ∀j,(pencil R A E 2 6).coeff j∈cover J y

theorem CanalRay.side [Infinite k] (h:CanalRay ι R A D G H)
    (hW:W≠0) (h₀:J∣(G*W)^n) (h₁:resultant R A 2 6=J*q) (hq:IsRelPrime q (G*W))
    (hr:resultant R A 2 6≠0)
    (h₂:resultant R (canal G H A D) 2 6≠0)
    (h₃:∀ρ:K→+*K,(∀x,ρ (ι x)=ι x) → W.map ρ=W)
    (hg:G=g*V) (h₄:g∣(resultant R A 2 6)^m) (hv:IsRelPrime V (resultant R A 2 6))
    (hG:G≠0) (hh:H.natDegree ≤ G.natDegree) :
    CanalSide R A (canal G H A D) J g ((resultant R A 2 6).natDegree+2*G.natDegree) := by
  letI : Infinite K := Infinite.of_injective _ ι.injective
  have he := h.share hW h₀ h₁ hq hr h₂ h₃
  have hside := parcel_pencil he (U:=G) le_rfl hh
  refine ⟨h₂,?_,by unfold canal;exact hside⟩
  obtain ⟨U,hU⟩ := h.strip hg h₄ hv hG h₂
  have hv' : V.natDegree≤G.natDegree := natDegree_le_of_dvd (by rw [hg];exact dvd_mul_left ..) hG
  have hu' : U.natDegree≤G.natDegree := by
    by_cases hz:H=0
    · have hn := left_ne_zero_of_mul (show g*V≠0 by rwa [←hg])
      have hu : U=0 := (mul_eq_zero.mp (hU.symm.trans hz)).resolve_left hn
      simp [hu]
    exact (natDegree_le_of_dvd (by rw [hU];exact dvd_mul_left ..) hz).trans hh
  have hold := (cover_iff.mp (parcel he hv' hu')).1
  have hm : canal G H A D=C g*(C V*D-C U*A) := by
    rw [canal,hg,hU,map_mul,map_mul]
    ring
  rw [hm,resultant_C_mul_right,mul_comm J]
  exact mul_dvd_mul_left _ hold

theorem canal_ratio (hR:R.natDegree=2) (ht:T.natDegree≤4)
    (he:C a*D-C b*E=R*T) :
    a^2*resultant R D 2 6=b^2*resultant R E 2 6 := by
  have h:=resultant_add_mul_right R (C b*E) T 2 6 (by omega) hR.le
  rw [←he,add_sub_cancel,resultant_C_mul_right,resultant_C_mul_right] at h
  exact h

theorem canal_factor (ha:a≠0) (hab:IsRelPrime a b)
    (hr:a^2*resultant R D 2 6=b^2*resultant R E 2 6)
    (hs:CanalSide R A E J g y) (ht:b≠0→CanalSide R A D J g y) :
    ∃ «Z»:(Polynomial K), «Z»≠0 ∧ resultant R E 2 6=J*(g^2*a^2*«Z») ∧
      resultant R D 2 6=J*(g^2*b^2*«Z») := by
  have hp : IsRelPrime (a^2) (b^2):=hab.pow_left.pow_right
  have he:a^2∣resultant R E 2 6 := hp.dvd_of_dvd_mul_left (by rw [←hr];exact dvd_mul_right ..)
  obtain ⟨U,hU⟩:=he
  have hd : resultant R D 2 6=b^2*U := by
    rw [hU,mul_left_comm (b^2)] at hr
    exact mul_left_cancel₀ (pow_ne_zero _ ha) hr
  have hs' := hs.strip
  rw [hU] at hs'
  have ht' : J*g^2 ∣ b^2*U := by
    by_cases hb:b=0
    · simp [hb]
    rw [←hd]
    exact (ht hb).strip
  have h₀ : J*g^2 ∣ U := by
    obtain ⟨p,r,h⟩:=hp.isCoprime
    have h₀:=dvd_add (dvd_mul_of_dvd_right hs' p) (dvd_mul_of_dvd_right ht' r)
    rwa [←mul_assoc,←mul_assoc,←add_mul,h,one_mul] at h₀
  obtain ⟨«Z»,rfl⟩:=h₀
  refine ⟨«Z»,fun h=>hs.free (by rw [hU,h,mul_zero,mul_zero]),?_,?_⟩
  · rw [hU];ring
  rw [hd];ring

theorem CanalSide.degree (h:CanalSide R A E J g y) (ha:a≠0)
    (he:resultant R E 2 6=J*(g^2*a^2*«Z»)) :
    J.natDegree+2*g.natDegree+2*a.natDegree+«Z».natDegree≤y := by
  have hh:=(cover_iff.mp (h.coeff 2)).2
  rw [pencil_coeff,he] at hh
  have hn:=h.free
  rw [he] at hn
  have hx:=right_ne_zero_of_mul hn
  have hf:=left_ne_zero_of_mul hx
  rw [natDegree_mul (left_ne_zero_of_mul hn) hx,natDegree_mul hf (right_ne_zero_of_mul hx),
    natDegree_mul (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf),natDegree_pow,natDegree_pow] at hh
  omega

end
section
variable {K:Type} [Field K] {R A D E P:(Polynomial K)[X]}
    {G J g q a b «Z»:(Polynomial K)} {u y:ℕ} {s t:K}
set_option maxHeartbeats 780000
set_option maxRecDepth 23000
theorem CanalSide.charge (h:CanalSide R A E J g y)
    (hp : R.natDegree=2) (hf : R.IsPrimitive) (hs : R∣P)
    (ha : A.natDegree≤6) (hd : E.natDegree≤6)
    (hU : G≠0) (hr : boundPoint P R G s t u)
    (hx : Koala29.Contact.Syl.ordinary (moved s t A) (u-1))
    (hc : 0<u → Koala29.Contact.Syl.ordinary (C «X»*moved s t A-«X»*moved s t (C G*P)) (u-1+2))
    (hv : Koala29.Contact.Syl.ordinary (moved s t E) u)
    (he:resultant R E 2 6=J*(g^2*a^2*«Z»)) (hg:g.eval s≠0) (hb:a.eval s≠0) :
    «X»-C s∣«Z» := by
  have hj : C J∣pencil R A E 2 6 := (C_dvd_iff_dvd_coeff ..).mpr
    (fun i=>(cover_iff.mp (h.coeff i)).1)
  obtain ⟨f,hf'⟩:=hj
  have hn:=h.free
  rw [he] at hn
  have hN := left_ne_zero_of_mul hn
  have hm:=pencil_coeff R A E 2 6
  rw [hf',coeff_C_mul,he] at hm
  have hE:E≠0:=by
    intro hz
    have :=h.free
    rw [hz,resultant_zero_right,zero_pow (by decide : 2≠0),zero_mul] at this
    contradiction
  have hd' := pencil_dvd (by decide : 2≠0) hp.le ha hd hE
  rw [hf',blend_scalar] at hd'
  have h₀ := (prim_relConst hf hN).dvd_of_dvd_mul_left hd'
  have hu:0<u := lt_of_lt_of_le (by decide : 0<2) hr.1.2.1
  have h₁:=hc hu
  rw [show u-1+2=u+1 by omega] at h₁
  have ht := bound_share h₀ hU hr hs hx h₁ hv
  rw [mul_left_cancel₀ hN hm,dvd_iff_isRoot,IsRoot.def,eval_mul] at ht
  rw [dvd_iff_isRoot,IsRoot.def]
  exact (mul_eq_zero.mp ht).resolve_left (by
    rw [eval_mul,eval_pow,eval_pow]
    exact mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hb))

variable {ι : Type*} {I : Finset ι} {site value:ι→K} {μ:ι→ℕ}

theorem canal_toll (hp:R.natDegree=2) (hf:R.IsPrimitive) (hs:R∣P)
    (ha:A.natDegree≤6) (he:E.natDegree≤6) (hd:D.natDegree≤6)
    (hG:G≠0) (hi:Set.InjOn site ↑I)
    (hA:gates I site value μ A (C G*P))
    (hE:∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) E) (μ i))
    (hD:∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) D) (μ i))
    (hg:∀i∈I,g.eval (site i)≠0)
    (ha':a≠0) (hab:IsRelPrime a b) (hr:a^2*resultant R D 2 6=b^2*resultant R E 2 6)
    (hs₀:CanalSide R A E J g y) (ht₀:b≠0→CanalSide R A D J g y) :
    (I.filter fun i=>boundPoint P R G (site i) (value i) (μ i)).card+
      J.natDegree+2*g.natDegree+2*max a.natDegree b.natDegree≤y := by
  obtain ⟨U,hU,h₁,h₂⟩:=canal_factor ha' hab hr hs₀ ht₀
  have h₃:=hs₀.degree ha' h₁
  have h₄:J.natDegree+2*g.natDegree+2*b.natDegree+U.natDegree≤y:=by
    by_cases hb:b=0
    · rw [hb,natDegree_zero];omega
    exact (ht₀ hb).degree hb h₂
  let T:=I.filter fun i=>boundPoint P R G (site i) (value i) (μ i)
  have hT:Set.InjOn site ↑T := hi.mono (by exact_mod_cast filter_subset _ _)
  have hw:(∑_i∈T,(1:ℕ))≤U.natDegree:=by
    refine charge_length hU hT ?_
    intro i h
    obtain ⟨h₅,h₆⟩:=mem_filter.mp h
    rw [pow_one]
    have h₇:=hA i h₅
    by_cases hx:a.eval (site i)≠0
    · exact hs₀.charge hp hf hs ha he hG h₆ h₇.1 h₇.2.2 (hE i h₅) h₁ (hg i h₅) hx
    have hb:b.eval (site i)≠0:=by
      intro hh
      obtain ⟨x,z,hz⟩:=hab.isCoprime
      have ht:=congrArg (eval (site i)) hz
      rw [eval_add,eval_mul,eval_mul,not_ne_iff.mp hx,hh,mul_zero,mul_zero,add_zero,eval_one] at ht
      exact zero_ne_one ht
    have hb' : b≠0:=by intro hh;exact hb (by rw [hh,eval_zero])
    exact (ht₀ hb').charge hp hf hs ha hd hG h₆ h₇.1 h₇.2.2 (hD i h₅) h₂ (hg i h₅) hb
  rw [sum_const,smul_eq_mul,mul_one] at hw
  unfold T at hw
  omega

end
section
variable {K:Type} [Field K] {R Q L E D A B S T:(Polynomial K)[X]}
    {G H J g q V a b «Z»:(Polynomial K)} {n m y:ℕ}
set_option maxHeartbeats 320000
set_option maxRecDepth 19000
theorem canal_rigid (hv:V≠0) (hh:V^2∣J^2) : V∣J := by
  obtain ⟨U,R,S,hv',hj,hr⟩:=root_gcd hv J
  rw [hv'] at hv
  rw [hv',hj,mul_pow,mul_pow] at hh
  have h₁ := (mul_dvd_mul_iff_left (pow_ne_zero 2 (left_ne_zero_of_mul hv))).mp hh
  have h₂ : R∣S^2 := (dvd_pow_self R (by decide : 2≠0)).trans h₁
  have h₃:=hr.pow_right.isUnit_of_dvd h₂
  rw [hv',hj]
  exact mul_dvd_mul_left _ h₃.dvd

theorem canal_residual (hr:R.natDegree=2) (hp:R.IsPrimitive)
    (he: E.natDegree≤2) (hd:D.natDegree≤2) (hl:L.natDegree=1)
    (hf:IsRelPrime R (L*E)) (ht:tile R (L*E) (L*D)=0)
    (hx:¬ InPencil (L*E) (L*D)) :
    ∃ a b Δ:(Polynomial K), a≠0 ∧ IsRelPrime a b ∧ Δ≠0 ∧ C a*D-C b*E=R*C Δ := by
  have h₀ : (L*E).natDegree≤3 := natDegree_mul_le.trans (by omega)
  have h₁ : (L*D).natDegree≤3 := natDegree_mul_le.trans (by omega)
  obtain ⟨t,r,ht',U,hU⟩:=tip_depend hr hp h₀ h₁ hf ht
  obtain ⟨q,a,b,hq,hr',hab⟩:=root_gcd ht' r
  rw [hq] at ht'
  have h₂ : R∣C a*D-C b*E := by
    have hrL := hf.of_dvd_right (dvd_mul_right L E)
    apply ((prim_relConst hp (left_ne_zero_of_mul ht')).mul_right hrL).dvd_of_dvd_mul_left
    refine ⟨U,?_⟩
    rw [←hU,hq,hr',map_mul,map_mul]
    ring
  obtain ⟨«Z»,hZ⟩:=h₂
  have ha := right_ne_zero_of_mul ht'
  have h₃ : «Z»≠0 := by
    intro hz
    rw [hz,mul_zero] at hZ
    exact hx ⟨a,ha,b,by rw [mul_left_comm,sub_eq_zero.mp hZ,mul_left_comm]⟩
  have h₄:«Z».natDegree=0:=by
    have hh : (C a*D-C b*E).natDegree≤2 := (natDegree_sub_le ..).trans
      (max_le ((natDegree_C_mul_le ..).trans hd) ((natDegree_C_mul_le ..).trans he))
    rw [hZ,natDegree_mul hp.ne_zero h₃,hr] at hh
    omega
  have h₅:=eq_C_of_natDegree_eq_zero h₄
  exact ⟨a,b,«Z».coeff 0,ha,hab,fun h=>h₃ (h₅.trans (by rw [h,map_zero])),hZ.trans
    (congrArg (fun «Y»=>R*«Y») h₅)⟩

theorem canal_force (hr:R.natDegree=2) (hp:R.IsPrimitive)
    (ht:T.natDegree≤4) (hT:T.IsPrimitive)
    (hv:V≠0) (hV:V∣G) (h₀:IsRelPrime V (resultant R A 2 6))
    (h : canal G J A D=R*(T*C «Z»)) :
    V∣«Z» := by
  have hh : C J*A+R*(T*C «Z»)=C G*D := by rw [←h,canal,add_sub_cancel]
  have h₁ := resultant_add_mul_right R (C J*A) (T*C «Z») 2 6
    (by have hh₁ := natDegree_mul_C_le T «Z»;omega) hr.le
  rw [hh,resultant_C_mul_right,resultant_C_mul_right] at h₁
  have h₂ : V^2∣J^2 := h₀.pow_left.dvd_of_dvd_mul_right
    (by rw [←h₁];exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hV 2) _)
  have h₃:=canal_rigid hv h₂
  have h₄ : C V∣R*(T*C «Z») := by
    rw [←h,canal]
    exact dvd_sub (dvd_mul_of_dvd_left (_root_.map_dvd C hV) _)
      (dvd_mul_of_dvd_left (_root_.map_dvd C h₃) _)
  have h₅: C V∣C «Z» := (prim_relConst hT hv).symm.dvd_of_dvd_mul_left
    ((prim_relConst hp hv).symm.dvd_of_dvd_mul_left h₄)
  have h₆:=(C_dvd_iff_dvd_coeff ..).mp h₅ 0
  rwa [coeff_C_zero] at h₆

theorem canal_basic (a b G H J:(Polynomial K)) (A D E:(Polynomial K)[X]) :
    C a*canal G J A D-C b*canal G H A E=canal G (a*J-b*H) A (C a*D-C b*E) := by
  simp only [canal,map_sub,map_mul]
  ring

end
section
variable {K:Type} [Field K] {R Q L E D A B S T:(Polynomial K)[X]} {s t:K}
    {G H J g V a b «Z»:(Polynomial K)} {u N z:ℕ}
set_option maxHeartbeats 550000
set_option maxRecDepth 23000
theorem canal_order (he:Koala29.Contact.Syl.ordinary (moved s t E) u) (hd:Koala29.Contact.Syl.ordinary (moved s t D) u)
    (h:C a*D-C b*E=R*(Q*L*C (V*«Z»))) (hv:V.eval s≠0) :
    Koala29.Contact.Syl.ordinary (moved s t (Q*(L*(R*C «Z»)))) u := by
  have hh:C a*D-C b*E=C V*(Q*(L*(R*C «Z»))) := by
    rw [h,map_mul]
    ring
  intro j
  have hu : «X»^(u-j)∣(moved s t (C a*D-C b*E)).coeff j := by
    rw [map_sub,map_mul,map_mul,coeff_sub,moved_cast,moved_cast,coeff_C_mul,coeff_C_mul]
    exact dvd_sub (dvd_mul_of_dvd_right (hd j) _) (dvd_mul_of_dvd_right (he j) _)
  rw [hh,map_mul,moved_cast,coeff_C_mul] at hu
  apply prime_X.pow_dvd_of_dvd_mul_left _ _ hu
  rw [X_dvd_iff,taylor_coeff_zero]
  exact hv

theorem canal_linear (he:weighted E N z) (hd:weighted D N z) (a b:(Polynomial K)) :
    weighted (C a*D-C b*E) N (z+max a.natDegree b.natDegree) := by
  intro j hj
  rw [coeff_sub,coeff_C_mul,coeff_C_mul] at hj ⊢
  have hn:j*N≤z:=by
    by_cases h:E.coeff j=0
    · have hx:D.coeff j≠0:=by intro hh;simp [h,hh] at hj
      have := hd _ hx;omega
    have := he _ h;omega
  have hh {F:(Polynomial K)[X]} (hf:weighted F N z) : (F.coeff j).natDegree+j*N ≤ z := by
    by_cases h:F.coeff j=0
    · rw [h,natDegree_zero,zero_add];exact hn
    have := hf _ h;omega
  have hx:=hh he
  have hy:=hh hd
  have ha:=natDegree_mul_le (p:=a) (q:=D.coeff j)
  have hb:=natDegree_mul_le (p:=b) (q:=E.coeff j)
  have ht:=natDegree_sub_le (a*D.coeff j) (b*E.coeff j)
  omega

theorem canal_height (he:weighted E N z) (hd:weighted D N z)
    (h:C a*D-C b*E=R*(Q*L*C (V*«Z»)))
    (hr:R≠0) (hq:Q≠0) (hl:L≠0) (hv:V≠0) (hz:«Z»≠0) :
    «Z».natDegree+Aster71.Plane.Cramer.crest N Q+Aster71.Plane.Cramer.crest N R+Aster71.Plane.Cramer.crest N L+V.natDegree ≤ z+max a.natDegree b.natDegree := by
  have hh:=crest_weighted_iff.mpr (canal_linear he hd a b)
  have hn:=mul_ne_zero hv hz
  have hx:=C_ne_zero.mpr hn
  have ht:=mul_ne_zero hq hl
  rw [h,crest_mul hr (mul_ne_zero ht hx),crest_mul ht hx,crest_mul hq hl] at hh
  have h₀ := crest_scalar N hn
  rw [natDegree_mul hv hz] at h₀
  omega

end
section
variable {k K:Type} [Field k] [Field K] {ι:k→+*K} {R Q L E D A S T:(Polynomial K)[X]}
    {G U H J W B q a b Δ:(Polynomial K)} {n N z:ℕ}
variable {α:Type*} {I:Finset α} {site value:α→K} {μ:α→ℕ}
set_option maxHeartbeats 950000
set_option maxRecDepth 23000
def CanalCredit (I:Finset α) (site value:α→K) (μ:α→ℕ) (Q R L:(Polynomial K)[X]) (U:(Polynomial K))
    (N z m:ℕ) :=
  ∃ «Z»:(Polynomial K), «Z»≠0 ∧ (∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(L*(R*C «Z»)))) (μ i)) ∧
    (I.filter fun i=>boundPoint (Q*R) R U (site i) (value i) (μ i)).card+
      2*(«Z».natDegree+Aster71.Plane.Cramer.crest N Q+Aster71.Plane.Cramer.crest N R+Aster71.Plane.Cramer.crest N L) ≤ m+2*z

theorem canal_credit [Infinite k] (h₀:CanalRay ι R A S G H) (h₁:CanalRay ι R A T G J)
    (hH:H.natDegree≤G.natDegree) (hJ:J.natDegree≤G.natDegree)
    (hE:E=canal G H A S) (hD:D=canal G J A T)
    (hw:W≠0) (hb:B∣(G*W)^n) (hz:resultant R A 2 6=B*q) (hq:IsRelPrime q (G*W))
    (hra:resultant R A 2 6≠0) (hre:resultant R E 2 6≠0)
    (hW:∀ρ:K→+*K,(∀x,ρ (ι x)=ι x) → W.map ρ=W)
    (hG:G≠0) (hU:U≠0) (hR:R.natDegree=2) (hQ:Q.natDegree=3) (hL:L.natDegree=1)
    (hr:R.IsPrimitive) (hp:Q.IsPrimitive) (hl:L.IsPrimitive)
    (ha:A.natDegree≤6) (he:E.natDegree≤6) (hd:D.natDegree≤6)
    (hi:Set.InjOn site ↑I) (hg:∀i∈I,G.eval (site i)≠0)
    (hA:gates I site value μ A (C U*(Q*R)))
    (hm:∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) E) (μ i))
    (hn:∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) D) (μ i))
    (hwe:weighted E N z) (hwd:weighted D N z)
    (ha':a≠0) (hab:IsRelPrime a b) (hΔ:Δ≠0) (hx:C a*D-C b*E=R*(Q*L*C Δ)) :
    CanalCredit I site value μ Q R L U N z q.natDegree := by
  obtain ⟨g,V,hv,hv',m,hm'⟩:=peel_fixed (resultant R A 2 6) hG
  have hG':=hG
  rw [hv] at hG'
  have hV:=right_ne_zero_of_mul hG'
  have hg₀:=left_ne_zero_of_mul hG'
  have h₃:(Q*L).natDegree≤4 := natDegree_mul_le.trans (by omega)
  have h₄:(Q*L*C Δ).natDegree≤4 := (natDegree_mul_C_le ..).trans h₃
  have hy:=canal_ratio hR h₄ hx
  have hs:CanalSide R A E B g ((resultant R A 2 6).natDegree+2*G.natDegree) := by
    rw [hE] at hre ⊢
    exact h₀.side hw hb hz hq hra hre hW hv hm' hv' hG hH
  have ht:b≠0→CanalSide R A D B g ((resultant R A 2 6).natDegree+2*G.natDegree) := by
    intro h
    have hrd:resultant R D 2 6≠0:=by
      intro hh
      exact mul_ne_zero (pow_ne_zero 2 h) hre (hy.symm.trans (by rw [hh,mul_zero]))
    rw [hD] at hrd ⊢
    exact h₁.side hw hb hz hq hra hrd hW hv hm' hv' hG hJ
  have hg' (i:α) (h:i∈I):g.eval (site i)≠0 ∧ V.eval (site i)≠0:=by
    have h₀:=hg i h
    rw [hv,eval_mul] at h₀
    exact ⟨left_ne_zero_of_mul h₀,right_ne_zero_of_mul h₀⟩
  have h₅:=canal_toll hR hr (dvd_mul_left R Q) ha he hd hU hi hA hm hn
    (fun i h=>(hg' i h).1) ha' hab hy hs ht
  have hx' :=hx
  rw [hE,hD,canal_basic] at hx'
  obtain ⟨«Z»,hZ⟩:=canal_force hR hr h₃ (hp.mul hl) hV (by rw [hv];exact dvd_mul_left ..) hv' hx'
  rw [hZ] at hΔ hx
  have hZ':=right_ne_zero_of_mul hΔ
  refine ⟨«Z»,hZ',fun i h=>canal_order (hm i h) (hn i h) hx (hg' i h).2,?_⟩
  have h₆:=canal_height hwe hwd hx hr.ne_zero hp.ne_zero hl.ne_zero hV hZ'
  have h₇:=natDegree_mul hg₀ hV
  rw [←hv] at h₇
  rw [hz] at hra
  rw [hz,natDegree_mul (left_ne_zero_of_mul hra) (right_ne_zero_of_mul hra)] at h₅
  omega

end
end
end
end Aster71.Plane.Cramer.Tensor
end
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
section
open Polynomial Finset Koala29.Contact.Syl
section
open scoped Classical
section
variable {k:Type} [Field k] {σ τ:Frozen k→+*Frozen k} {A B:MvPolynomial (Fin 4) k}
    {P₀:k[X][X]} {Q R:(Frozen k)[X][X]} {F X₀:k[X]} {G:(Frozen k)[X]}
set_option maxHeartbeats 650000
set_option maxRecDepth 22000
theorem canal_pass (hp:(fixedPlane k P₀).natDegree=5) (hs:fixedPlane k P₀=Q*R)
    (hq:Q.natDegree=3) (hr:R.natDegree=2)
    (hk:resultant (fixedPlane k P₀) (fixedPlane k P₀).derivative 5 4≠0)
    (ha:(polar k A).natDegree≤6) (hx:X₀≠0) (hu:F.map (Aster71.Plane.Cramer.incl k)*G≠0)
    (hv:resultant R (polar k A) 2 6≠0) :
    let P:=fixedPlane k P₀
    ∃ q:(Frozen k)[X], q≠0 ∧ q∣resultant P (polar k A) 5 6 ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative 5 4) q ∧
      IsCoprime (F.map (Aster71.Plane.Cramer.incl k)*G) q ∧ IsCoprime (X₀.map (Aster71.Plane.Cramer.incl k)) q ∧
      ∃ W J:(Frozen k)[X], W≠0 ∧ (∀ρ:Frozen k→+*Frozen k,(∀x,ρ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) → W.map ρ=W) ∧
        resultant R (polar k A) 2 6=J*q ∧ IsRelPrime q (G*W) ∧ ∃n:ℕ,J∣(G*W)^n := by
  let P:=fixedPlane k P₀
  let W:=F.map (Aster71.Plane.Cramer.incl k)*(P.leadingCoeff * resultant P P.derivative 5 4 * X₀.map (Aster71.Plane.Cramer.incl k))
  have hn : P≠0:=ne_zero_of_natDegree_gt (by omega : 0<(fixedPlane k P₀).natDegree)
  have hW:W≠0:=mul_ne_zero (left_ne_zero_of_mul hu) (mul_ne_zero
    (mul_ne_zero (leadingCoeff_ne_zero.mpr hn) hk) (Polynomial.map_ne_zero hx))
  obtain ⟨J,q,hj,hw,hm⟩:=peel_fixed (G*W) hv
  have hd : q∣resultant R (polar k A) 2 6:=by rw [hj];exact dvd_mul_left ..
  have h₀ : q∣resultant P (polar k A) 5 6:=by
    have he:Q*R≠0:=by rw [←hs];exact hn
    have h₁:=resultant_mul_left Q R (polar k A) 6 ha
    rw [hq,hr] at h₁
    unfold P
    rw [hs,show 5=3+2 by decide,h₁]
    exact dvd_mul_of_dvd_right hd _
  have hc:=hw.symm.isCoprime
  change IsCoprime (G*(F.map (Aster71.Plane.Cramer.incl k)*(P.leadingCoeff * resultant P P.derivative 5 4 *
    X₀.map (Aster71.Plane.Cramer.incl k)))) q at hc
  rw [←mul_assoc,mul_comm G] at hc
  have hh:=hc.of_mul_left_right
  refine ⟨q,ne_zero_of_dvd_ne_zero hv hd,h₀,hh.of_mul_left_left.of_mul_left_left,
    hh.of_mul_left_left.of_mul_left_right,hc.of_mul_left_left,hh.of_mul_left_right,
    W,J,hW,?_,hj,hw,hm⟩
  intro ρ hρ
  have hP : P.map (mapRingHom ρ)=P := fixed_plane_map hρ _
  have hL : P.leadingCoeff.map ρ=P.leadingCoeff := by
    change mapRingHom ρ _=_
    rw [← leadingCoeff_map_of_injective (show Function.Injective (mapRingHom ρ) from
      Polynomial.map_injective _ ρ.injective),hP]
  have h₁ : (resultant P P.derivative 5 4).map ρ=resultant P P.derivative 5 4 := by
    change mapRingHom ρ _=_
    rw [←resultant_map_map,←derivative_map,hP]
  unfold W
  rw [Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,fixed_map hρ,fixed_map hρ,hL,h₁]

end
section
variable {k K:Type} [Field k] [Field K] {ι:k→+*K} {R Q L E D A S T:(Polynomial K)[X]}
    {G U H J W B q a b Δ:(Polynomial K)} {n N z:ℕ}
variable {α:Type*} {I:Finset α} {site value:α→K} {μ:α→ℕ}
set_option maxHeartbeats 850000
set_option maxRecDepth 23000
theorem canal_flow [Infinite k] (h₀:CanalRay ι R A S G H) (h₁:CanalRay ι R A T G J)
    (hH:H.natDegree≤G.natDegree) (hJ:J.natDegree≤G.natDegree)
    (hE:Q*(L*E)=canal G H A S) (hD:Q*(L*D)=canal G J A T)
    (hw:W≠0) (hb:B∣(G*W)^n) (hz:resultant R A 2 6=B*q) (hq:IsRelPrime q (G*W))
    (hra:resultant R A 2 6≠0)
    (hW:∀ρ:K→+*K,(∀x,ρ (ι x)=ι x) → W.map ρ=W)
    (hG:G≠0) (hU:U≠0) (hR:R.natDegree=2) (hQ:Q.natDegree=3) (hL:L.natDegree=1)
    (hr:R.IsPrimitive) (hp:Q.IsPrimitive) (hl:L.IsPrimitive)
    (ha:A.natDegree≤6) (he:E.natDegree≤2) (hd:D.natDegree≤2)
    (hi:Set.InjOn site ↑I) (hg:∀i∈I,G.eval (site i)≠0)
    (hA:gates I site value μ A (C U*(Q*R)))
    (hm:∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(L*E))) (μ i))
    (hn:∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(L*D))) (μ i))
    (hwe:weighted (Q*(L*E)) N z) (hwd:weighted (Q*(L*D)) N z)
    (hrq:IsRelPrime R Q) (hre:IsRelPrime R (L*E)) (ht:tile R (L*E) (L*D)=0)
    (hxp:¬ InPencil (L*E) (L*D)) :
    CanalCredit I site value μ Q R L U N z q.natDegree := by
  obtain ⟨x,y,«Z»,hx,hxy,hZ,h⟩:=canal_residual hR hr he hd hL hre ht hxp
  have he' : (Q*(L*E)).natDegree≤6:=natDegree_mul_le.trans
    ((Nat.add_le_add_left natDegree_mul_le _).trans (by omega))
  have hd' : (Q*(L*D)).natDegree≤6:=natDegree_mul_le.trans
    ((Nat.add_le_add_left natDegree_mul_le _).trans (by omega))
  have h₃ := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree)
    he' (hrq.mul_right hre)
  rw [hR] at h₃
  refine canal_credit h₀ h₁ hH hJ hE hD hw hb hz hq hra h₃ hW hG hU hR hQ hL hr hp hl ha
    he' hd' hi hg hA hm hn hwe hwd hx hxy hZ ?_
  calc
    _ = Q*L*(C x*D-C y*E) := by ring
    _ = _ := by rw [h];ring

end
end
section
variable {K : Type} [Field K] {E D L R Q A : (Polynomial K)[X]} {d N H x y z m : ℕ} {U F G T : (Polynomial K)}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι→ℕ}
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
theorem canal_direction
    (hQ : Q.natDegree=3) (hR : R.natDegree=2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : F*G≠0)
    (hB : weighted (C (F*G)*(Q*R)) N (H-N)) (hH : 6*N≤H)
    (hE : weighted (Q*(L*E)) N (H+G.natDegree)) (hD : weighted (Q*(L*D)) N (H+G.natDegree))
    (hL : L.natDegree=1) (hlp : L.IsPrimitive) (hiQ:Irreducible Q)
    (hmk : pivotMark L E D=0) (hmv : Flux.Wedge E D G)
    (hl : E.natDegree=2) (hd : D.natDegree≤2)
    (hne : resultant E D 2 2≠0) (hdisc : polarDisc 3 Q≠0) (hdR : polarDisc 2 R≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤7) (hg : ∀i∈I,G.eval (site i)≠0)
    (hc : gates I site value μ A (C (F*G)*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(L*E))) (μ i))
    (hn : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(L*D))) (μ i))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree)
    (hs:I.card≤2*N) (ht:CanalCredit I site value μ Q R L (F*G) N (H+G.natDegree) m) :
    wovenBill I μ H N (min m (2*N)) := by
  by_cases h:m≤2*N
  · rw [min_eq_left h]
    obtain ⟨T,ht,hT,hJ⟩:=ht
    exact woven_budget hQ hR hq hr he he' hU hB hH hE hD hL hlp hiQ hmk hmv hl hd hne
      hdisc hdR hi hμ hg hc hm hn hS ht hT hJ
  rw [min_eq_right (by omega)]
  exact wide_budget hQ hR hq hr he he' hU hB hH hE hD hL hlp hiQ hmk hmv hl hd hne
    hdisc hdR hi hμ hg hc hm hn hS hs

theorem canal_budget
    (hQ : Q.natDegree=3) (hR : R.natDegree=2)
    (hq : Q.IsPrimitive) (hr : R.IsPrimitive)
    (he : ((3:ℕ):K)≠0) (he' : ((2:ℕ):K)≠0) (hU : F*G≠0)
    (hB : weighted (C (F*G)*(Q*R)) N (H-N)) (hH : 6*N≤H)
    (hE : weighted (Q*(L*E)) N (H+G.natDegree)) (hD : weighted (Q*(L*D)) N (H+G.natDegree))
    (hL : L.natDegree=1) (hlp : L.IsPrimitive) (hiQ:Irreducible Q)
    (hmk : pivotMark L E D=0) (hmv : Flux.Wedge E D G)
    (hl : E.natDegree≤2) (hd : D.natDegree≤2)
    (hne : (E.natDegree=2 ∧ resultant E D 2 2≠0) ∨
      (D.natDegree=2 ∧ resultant D E 2 2≠0)) (hdisc : polarDisc 3 Q≠0) (hdR : polarDisc 2 R≠0)
    (hi : Set.InjOn site ↑I) (hμ : ∀i∈I,μ i≤7) (hg : ∀i∈I,G.eval (site i)≠0)
    (hc : gates I site value μ A (C (F*G)*(Q*R)))
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(L*E))) (μ i))
    (hn : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) (Q*(L*D))) (μ i))
    (hS : ∑i∈I,(F*G).rootMultiplicity (site i) ≤ F.natDegree)
    (hs:I.card≤2*N) (ht:CanalCredit I site value μ Q R L (F*G) N (H+G.natDegree) m) :
    wovenBill I μ H N (min m (2*N)) := by
  rcases hne with h|h
  · exact canal_direction hQ hR hq hr he he' hU hB hH hE hD hL hlp hiQ hmk hmv h.1 hd h.2
      hdisc hdR hi hμ hg hc hm hn hS hs ht
  have hmk':pivotMark L D E=0:=by rw [pivot_swap,hmk,neg_zero]
  have hmv':Flux.Wedge D E G:=by
    intro i j
    have h' := hmv j i
    rw [mul_comm (D.coeff i),mul_comm (E.coeff i)]
    exact h'
  exact canal_direction hQ hR hq hr he he' hU hB hH hD hE hL hlp hiQ hmk' hmv' h.1 hl h.2
    hdisc hdR hi hμ hg hc hn hm hS hs ht

end
section
open scoped Classical
variable {k:Type} [Field k] {σ τ:Frozen k→+*Frozen k} {A B:MvPolynomial (Fin 4) k}
    {P₀:k[X][X]} {Q R L E D:(Frozen k)[X][X]} {F G:(Frozen k)[X]}
set_option maxHeartbeats 650000
set_option maxRecDepth 21000
theorem swing_canal (σ:Frozen k→+*Frozen k) (G:(Frozen k)[X]) (A:(Frozen k)[X][X]) :
    swing σ G A=canal G (G.map σ-G) A (A.map (mapRingHom σ)-A) := by
  rw [swing,canal,map_sub]
  ring

theorem canal_trim (hf:F≠0)
    (hrel:IsRelPrime R (L*(C F*E))) (hm:pivotMark L (C F*E) (C F*D)=0)
    (ht:tile R (L*(C F*E)) (L*(C F*D))=0)
    (hn:¬InPencil (L*(C F*E)) (L*(C F*D)))
    (he:(C F*E).natDegree≤2) (hd:(C F*D).natDegree≤2)
    (hc:((C F*E).natDegree=2 ∧ resultant (C F*E) (C F*D) 2 2≠0) ∨
       ((C F*D).natDegree=2 ∧ resultant (C F*D) (C F*E) 2 2≠0)) :
    IsRelPrime R (L*E) ∧ pivotMark L E D=0 ∧ tile R (L*E) (L*D)=0 ∧
      ¬InPencil (L*E) (L*D) ∧ E.natDegree≤2 ∧ D.natDegree≤2 ∧
      ((E.natDegree=2 ∧ resultant E D 2 2≠0) ∨ (D.natDegree=2 ∧ resultant D E 2 2≠0)) := by
  rw [mul_left_comm L] at hrel
  rw [pivot_scale] at hm
  rw [mul_left_comm L (C F) E,mul_left_comm L (C F) D] at ht hn
  rw [tile_scale] at ht
  rw [natDegree_C_mul hf] at he hd
  simp only [natDegree_C_mul hf,resultant_C_mul_left,resultant_C_mul_right] at hc
  refine ⟨fun _ h h'=>hrel h (dvd_mul_of_dvd_right h' _),(mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ hf),
    (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ hf),?_,he,hd,?_⟩
  · rintro ⟨a,ha,b,h⟩
    exact hn ⟨a,ha,b,by rw [mul_left_comm,h,mul_left_comm]⟩
  rcases hc with h|h
  · exact Or.inl ⟨h.1,right_ne_zero_of_mul (right_ne_zero_of_mul h.2)⟩
  exact Or.inr ⟨h.1,right_ne_zero_of_mul (right_ne_zero_of_mul h.2)⟩

end
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e r c N : ℕ} {Q R : (Frozen k)[X][X]}
    {U : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
variable {E D L : (Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
set_option maxHeartbeats 820000
set_option maxRecDepth 24000
theorem protected_canal [Infinite k] [CharP k 2130706433] (N : ℕ)
    (hp : (fixedPlane k P₀).natDegree=5)
    (hsplit : fixedPlane k P₀=Q*R) (hqd : Q.natDegree=3)
    (hQ : Q∣angular k A B 5) (ha : (polar k A).natDegree≤6)
    (h : MvPolynomial.degreeOf 2 A ≤ 1 ∧ MvPolynomial.degreeOf 3 A ≤ 1)
    (hb : MvPolynomial.degreeOf 2 B ≤ 1 ∧ MvPolynomial.degreeOf 3 B ≤ 1)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : IsRelPrime R (angular k A B 5))
    (hr : IsRelPrime (polar k A) (polar k B))
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hx : X₀≠0) (hU : U≠0)
    (hH : 6*N≤ altitude N (law A B))
    (hwA : weighted (polar k A) N (altitude N (law A B))) (hw : weighted (polar k B) N (altitude N (law A B)-N))
    (hi : Set.InjOn site ↑I) (hs : I.card≤2*N)
    (hμ : ∀i∈I,μ i≤7)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hE : swing σ U (polar k A)=Q*(L*E)) (hD : swing τ U (polar k A)=Q*(L*D))
    (hlp:L.IsPrimitive) (hld:L.natDegree=1) (hrel:IsRelPrime R (L*E)) (hmk:pivotMark L E D=0)
    (htile:tile R (L*E) (L*D)=0) (hnp:¬InPencil (L*E) (L*D))
    (he:E.natDegree≤2) (hd:D.natDegree≤2)
    (hcross:(E.natDegree=2 ∧ resultant E D 2 2≠0) ∨ (D.natDegree=2 ∧ resultant D E 2 2≠0))
    (hir:Irreducible Q) (hmo:PlaneMoves σ) (hmv:PlaneMoves τ)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := fixedPlane k P₀
    ∃ q : (Frozen k)[X], q≠0 ∧ q∣resultant P (polar k A) 5 6 ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative 5 4) q ∧
      IsCoprime U q ∧ IsCoprime (X₀.map (Aster71.Plane.Cramer.incl k)) q ∧
      wovenBill I μ (altitude N (law A B)) N (min q.natDegree (2*N)) := by
  have hpn := ne_zero_of_natDegree_gt (by omega : 0<(fixedPlane k P₀).natDegree)
  have hp' := hpn
  rw [hsplit] at hp'
  have hrd : R.natDegree=2 := by
    have h₀ := hp
    rw [hsplit,natDegree_mul (left_ne_zero_of_mul hp') (right_ne_zero_of_mul hp'),hqd] at h₀
    omega
  obtain ⟨hf,_,hk'⟩ := simple_axis (by omega) hp (small_degree (by omega) (by omega)) hk
  have he' : ((2:ℕ):Frozen k)≠0 := small_degree (by omega) (by omega)
  have hks : IsRelPrime R R.derivative := by rw [hsplit] at hk;exact relay_simple hk
  obtain ⟨hfr,hdr,_⟩ := simple_axis (by omega) hrd he' hks
  have h₀ : Q∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_right Q R
  have h₁ : R∣fixedPlane k P₀ := by rw [hsplit]; exact dvd_mul_left R Q
  have h₂ : fixedPlane k P₀∣polar k B := by rw [hB];exact dvd_mul_left (fixedPlane k P₀) (C U)
  have hks' : IsRelPrime Q Q.derivative := by
    rw [hsplit,mul_comm Q R] at hk
    exact relay_simple hk
  have he₂ : ((2:ℕ):Frozen k)≠0 := small_degree Dp Dp
  have he₃ : ((3:ℕ):Frozen k)≠0 := small_degree Dp Dp
  obtain ⟨hfq,hdq,_⟩ := simple_axis (by decide : 2≤3) hqd he₃ hks'
  have hQA : IsRelPrime Q (polar k A) := fun _ h h' => hr h' (h.trans (h₀.trans h₂))
  have he₂' : (2:Frozen k)≠0 := by simpa using he₂
  have hr' : IsRelPrime R (polar k A) := fun _ h h' => hr h' (h.trans (h₁.trans h₂))
  have hr'' := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.natDegree) ha hr'
  rw [hrd] at hr''
  obtain ⟨F,G,rfl,hg⟩ := extract_constants U hU
  obtain ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,W,J₀,hwn,hwp,hj,hc₀,n,hj'⟩ :=
    canal_pass hp hsplit hqd hrd hk' ha hx hU hr''
  refine ⟨q,hqn,hdiv,h₃,h₄,h₅,h₆,?_⟩
  have hi' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ ha _ hb hxy => hi ha hb ((Aster71.Plane.Cramer.incl k).injective hxy)
  have hc : gates I (fun i => Aster71.Plane.Cramer.incl k (site i)) (fun i => Aster71.Plane.Cramer.incl k (value i)) μ
      (polar k A) (polar k B) := fun i h => center_contact_pow (ht i h)
  rw [hB,hsplit] at hc hw
  have hu := scalar_places hU hi (fun i _ => hg _)
  rw [←natDegree_map (Aster71.Plane.Cramer.incl k) (p:=F)] at hu
  have hpr := hfq.mul hlp
  rw [←mul_assoc] at hE hD
  obtain ⟨J,hL,rfl⟩ := tile_trim hσ hpr hU hE
  obtain ⟨M,hM,rfl⟩ := tile_trim hτ hpr hU hD
  rw [mul_assoc] at hL hM
  obtain ⟨hre,hp₀,h₇,h₈,h₉,h₁₀,h₁₁⟩:=canal_trim (left_ne_zero_of_mul hU) hrel hmk htile hnp he hd hcross
  obtain ⟨hl,hW,hM₁⟩ := tile_normal N hσ ha hqd hB hL hfq.ne_zero ht
  obtain ⟨hm,hZ,hM₂⟩ := tile_normal N hτ ha hqd hB hM hfq.ne_zero ht
  have hv : Flux.Wedge (Q*(L*J)) (Q*(L*M)) G := by
    intro i j
    rw [←hL,←hM,swing,swing]
    simp only [coeff_sub,coeff_C_mul]
    set «Y»:=(polar k A).map (mapRingHom σ)
    set «Z»:=(polar k A).map (mapRingHom τ)
    refine ⟨G*tilePair «Y» «Z» i j-(G.map σ)*tilePair (polar k A) «Z» i j-
      (G.map τ)*tilePair «Y» (polar k A) i j,?_⟩
    unfold tilePair
    ring
  rw [←mul_assoc,←mul_assoc] at hv
  have hwd := hv.strip hpr (right_ne_zero_of_mul hU)
  have h₁₂:=plane_canal hσ hmo h hb hf hp hsplit hir hqd hB hU
  have h₁₃:=plane_canal hτ hmv h hb hf hp hsplit hir hqd hB hU
  have hs₁:(G.map σ-G).natDegree≤G.natDegree := (natDegree_sub_le ..).trans
    (max_le natDegree_map_le le_rfl)
  have hs₂:(G.map τ-G).natDegree≤G.natDegree := (natDegree_sub_le ..).trans
    (max_le natDegree_map_le le_rfl)
  have hrq : IsRelPrime R Q := fun _ hm hm'=>hn hm (hm'.trans hQ)
  rw [swing_canal] at hL hM
  have h₁₄:=canal_flow h₁₂ h₁₃ hs₁ hs₂ hL.symm hM.symm hwn hj' hj hc₀ hr'' hwp
    (right_ne_zero_of_mul hU) hU hrd hqd hld hfr hfq hlp ha h₉ h₁₀ hi' (fun i _=>hg _) hc
    hM₁ hM₂ hW hZ hrq hre h₇ h₈
  exact canal_budget hqd hrd hfq hfr he₃ he₂ hU hw hH hW hZ hld hlp hir hp₀ hwd h₉ h₁₀ h₁₁
    hdq hdr hi' hμ (fun i _=>hg _) hc hM₁ hM₂ hu hs h₁₄

end
end
section
open Polynomial Finset
open QuadTaylor.Singular.Fine.Arrow QuadTaylor.Singular.Fine.Arrow.Origin
open scoped Classical
section
variable {k:Type} [Field k] {P₀:k[X][X]} {U:(Frozen k)[X]}
    {A B:MvPolynomial (Fin 4) k} {Q R E D:(Frozen k)[X][X]} {σ τ:Frozen k→+*Frozen k}
set_option maxHeartbeats 850000
set_option maxRecDepth 23000
theorem canal_anchor (hp:(fixedPlane k P₀).natDegree=5) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hm:∀V:MvPolynomial (Fin 4) k,(polar k V).map (mapRingHom σ)=polar k (nudge k V))
    (ha:MvPolynomial.degreeOf 2 A≤1) (hb:MvPolynomial.degreeOf 2 B≤1) :
    (swing σ U (polar k A)).map (mapRingHom σ)=swing σ U (polar k A) := by
  have hslide:Slides σ (-1) := by
    refine ⟨hσ,fun V=>?_⟩
    rw [hm]
    simp only [slide,neg_neg,map_one,nudge]
  have hi := angular_invariant hslide ha hb 5
  have hh : angular k A B 5=C ((fixedPlane k P₀).coeff 5)*swing σ U (polar k A) :=
    panel_map hσ hB (hm A) (hm B) 5
  rw [hh,Polynomial.map_mul,map_C,←coeff_map,fixed_plane_map hσ] at hi
  apply mul_left_cancel₀ _ hi
  rw [←hp,coeff_natDegree]
  exact C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf.ne_zero)

theorem canal_joint (hu:U≠0) (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (h₀:(swing σ U (polar k A)).map (mapRingHom σ)=swing σ U (polar k A))
    (h:InPencil (swing σ U (polar k A)) (swing τ U (polar k A))) :
    InPencil (swing σ U (polar k A)) (swing (σ.comp τ) U (polar k A)) := by
  have h₁:InPencil (swing σ U (polar k A)) ((swing τ U (polar k A)).map (mapRingHom σ)):=by
    obtain ⟨a,ha,b,hb⟩:=h
    have he:=congrArg (fun P:(Frozen k)[X][X]=>P.map (mapRingHom σ)) hb
    rw [Polynomial.map_mul,Polynomial.map_mul,map_C,map_C,h₀] at he
    exact ⟨a.map σ,Polynomial.map_ne_zero ha,b.map σ,he⟩
  apply InPencil.unscale (a:=U.map σ) _ (Polynomial.map_ne_zero hu)
  rw [swing_join]
  exact (h₁.scale _).add ((InPencil.self _).scale _)

theorem canal_axis
    (hA : MvPolynomial.degreeOf 2 A≤1 ∧ MvPolynomial.degreeOf 3 A≤1)
    (hb : MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (hp:(fixedPlane k P₀).natDegree=5) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀) (hu:U≠0)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) (hτ:∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hm:∀V:MvPolynomial (Fin 4) k,(polar k V).map (mapRingHom σ)=polar k (nudge k V))
    (ho:∀V:MvPolynomial (Fin 4) k,(polar k V).map (mapRingHom τ)=polar k (nudgeT k V))
    (h:InPencil (swing σ U (polar k A)) (swing τ U (polar k A))) :
    UniformAxis (swing σ U (polar k A)) U A := by
  have h₀:=canal_anchor hp hf hB hσ hm hA.1 hb.1
  have h₁:=canal_joint hu hσ h₀ h
  have hmove (P:MvPolynomial (Fin 4) k) :
      (polar k P).map (mapRingHom (σ.comp τ))=polar k (nudgeT k (nudge k P)) := by
    rw [←mapRingHom_comp,←Polynomial.map_map,ho,hm]
    change planeAt (Aster71.Plane.Cramer.incl k) (atS k) (atT k) (nudge k (nudgeT k P))=
      planeAt (Aster71.Plane.Cramer.incl k) (atS k) (atT k) (nudgeT k (nudge k P))
    rw [pane_s,pane_t,pane_t,pane_s]
  intro ρ hρ
  have hp₀:(fixedPlane k P₀).coeff 5≠0:=by
    rw [←hp,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hf.ne_zero
  apply InPencil.unscale _ hp₀
  rw [←panel_pull hρ hB,branch_shift hρ hA,branch_shift hρ hb,panel_span]
  apply InPencil.span
  · rw [panel,sub_self]
    exact InPencil.zero _
  · rw [panel_map hσ hB (hm A) (hm B)]
    exact (InPencil.self _).scale _
  · rw [panel_map hτ hB (ho A) (ho B)]
    exact h.scale _
  rw [panel_map (fun x=>by simp only [RingHom.comp_apply,hσ,hτ]) hB (hmove A) (hmove B)]
  exact h₁.scale _

end
section
variable {k:Type} [Field k] {P₀:k[X][X]} {U:(Frozen k)[X]}
    {A B:MvPolynomial (Fin 4) k} {Q R E D:(Frozen k)[X][X]} {σ:Frozen k→+*Frozen k}
set_option maxHeartbeats 1900000
set_option maxRecDepth 23000
theorem canal_lead (hp:(fixedPlane k P₀).natDegree=5) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀)
    (hn:angular k A B 5≠0) (hs:fixedPlane k P₀=Q*R)
    (h₀:Q∣angular k A B 5) (h₁:IsRelPrime R (angular k A B 5)) :
    ∃ (σ: Frozen k→+*Frozen k) (E:(Frozen k)[X][X]),
      (∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) ∧
      (∀V:MvPolynomial (Fin 4) k,(polar k V).map (mapRingHom σ)=polar k (nudge k V)) ∧ swing σ U (polar k A)=Q*E ∧
        E≠0 ∧ IsRelPrime R E := by
  obtain ⟨σ,hσ,hm⟩ := nudge_lift k
  have hp₀ : (fixedPlane k P₀).coeff 5≠0 := by
    rw [←hp,←leadingCoeff];exact leadingCoeff_ne_zero.mpr hf.ne_zero
  have hq : Q.IsPrimitive := fun g hg=>hf _ (hg.trans (by rw [hs];exact dvd_mul_right ..))
  have h₂ : angular k A B 5=C ((fixedPlane k P₀).coeff 5)*swing σ U (polar k A) :=
    panel_map hσ hB (hm A) (hm B) 5
  rw [h₂] at h₀ hn h₁
  obtain ⟨E,hE⟩ := (prim_relConst hq hp₀).dvd_of_dvd_mul_left h₀
  rw [hE] at hn h₁
  exact ⟨σ,E,hσ,hm,hE,right_ne_zero_of_mul (right_ne_zero_of_mul hn),
    h₁.of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left E Q) _)⟩

theorem canal_next
    (hA : MvPolynomial.degreeOf 2 A≤1 ∧ MvPolynomial.degreeOf 3 A≤1)
    (hb : MvPolynomial.degreeOf 2 B≤1 ∧ MvPolynomial.degreeOf 3 B≤1)
    (hp:(fixedPlane k P₀).natDegree=5) (hf:(fixedPlane k P₀).IsPrimitive)
    (hB:polar k B=C U*fixedPlane k P₀) (hu:U≠0)
    (hi:Irreducible Q) (hq:Q∣fixedPlane k P₀) (hh:Q.natDegree=3)
    (hs:Q∣angular k A B 5) (ht:Q∣angularT k A B 5)
    (hσ:∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x)
    (hm:∀V:MvPolynomial (Fin 4) k,(polar k V).map (mapRingHom σ)=polar k (nudge k V))
    (hE:swing σ U (polar k A)=Q*E)
    (hn:¬UniformAxis (Q*E) U A) :
    ∃ (τ:Frozen k→+*Frozen k) (D:(Frozen k)[X][X]),
      (∀x,τ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) ∧ PlaneMoves τ ∧ swing τ U (polar k A)=Q*D ∧ ¬InPencil E D := by
  obtain ⟨τ,hτ,ho⟩:=nudgeT_lift k
  obtain ⟨D,hD⟩:=branch_spread hA hb hp hf hB hu hi hq (by omega) hs ht hτ
  refine ⟨τ,D,hτ,right_moves ho,hD,?_⟩
  rintro ⟨a,ha,b,h⟩
  apply hn
  rw [←hE]
  apply canal_axis hA hb hp hf hB hu hσ hτ hm ho
  exact ⟨a,ha,b,by rw [hD,hE,mul_left_comm,h,mul_left_comm]⟩

end
end
end Aster71.Plane.Cramer.Tensor
end
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Plane.Cramer.Sieve.River
open MvPolynomial Finset Module
open scoped Classical
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open QuadTaylor.Singular.Fine.Arrow (Firm)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {P Q : Four k} {μ : κ → ℕ} {m : ℕ}
private theorem feeWoven (u:ℕ) (hu:u≤7) :
    55 * (toll 309 69 12264 (437-u) + toll 139 69 12264 (97-u)) +
    12 * (toll 662 200 12056 (700-u) + toll 472 200 12056 (320-u)) ≤
    55 * ((toll 139 69 12264 (267-u) + toll 309 69 12264 (267-u)) + toll 309 69 12264 (97-u)) +
    12 * ((toll 472 200 12056 (510-u) + toll 662 200 12056 (510-u)) + toll 662 200 12056 (320-u)) +
    1245658013461 * Tensor.wovenCost u + 16438493884988175 := by
  interval_cases u <;> decide +kernel

theorem endWoven (h : Firm Γ g S T I site value P Q)
    (hd : 6=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 5)
    (hs₁ : Supply P Q (mesh I site 170 * mesh I site 97) 5 12242 132162 m)
    (hs₂ : Supply P Q (mesh I site 190 * mesh I site 320) 5 12057 132162 m)
    (hc : (∑ i∈I,Tensor.wovenCost (μ i)) + 122117688 ≤
      44670756 + 154*altitude 132162 (law P Q) + 7*m) : False := by
  have ht : Chart Γ g S T P Q 5 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx₁:=hs₁.pureCurrent (D:=145) (B:=70) (J:=23) (L:=12265)
    (R:=132162*145+altitude 132162 (law P Q)+I.card*97)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hz₁:=ha.river (p:=170) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 97 170 ht₀ hx₁ (le_refl _)
  have hx₂:=hs₂.pureCurrent (D:=478) (B:=201) (J:=0) (L:=12057)
    (R:=132162*478+altitude 132162 (law P Q)+I.card*320)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hz₂:=ha.river (p:=190) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 320 190 ht₀ hx₂ (le_refl _)
  change altitude 132162 (law P Q)*1110927211625 + 12452762999560422000 +
    (170*I.card+17295585)*74806720411 + I.card*788694663694432 +
    (∑ i∈I, (toll 139 69 12264 (267-μ i) + toll 309 69 12264 (267-μ i))) + 1058*(m*149891049) + I.card*31403668946100 + (∑ i∈I, toll 309 69 12264 (97-μ i)) ≤
    13807330687511307360 + I.card*212118186382332 + 170*I.card*100675947831 +
    I.card*299794943167552 + (∑ i∈I, toll 309 69 12264 (437-μ i)) + I.card*31545999145276 + (∑ i∈I, toll 139 69 12264 (97-μ i)) +
    166442835 * (19163490+altitude 132162 (law P Q)+I.card*97+1-17295585) at hz₁
  change altitude 132162 (law P Q)*10898918651277 + 405460377634212407664 +
    (190*I.card+57057600)*217574694071 + I.card*5381987216990172 +
    (∑ i∈I, (toll 472 200 12056 (510-μ i) + toll 662 200 12056 (510-μ i))) + 0*(m*145395364) + I.card*955949364902028 + (∑ i∈I, toll 662 200 12056 (320-μ i)) ≤
    418360563588568217616 + I.card*2563948811478572 + 190*I.card*246120765081 +
    I.card*2717199160018672 + (∑ i∈I, toll 662 200 12056 (700-μ i)) + I.card*956945759331520 + (∑ i∈I, toll 472 200 12056 (320-μ i)) +
    0 * (63173436+altitude 132162 (law P Q)+I.card*320+1-57057600) at hz₂
  have hsize := h.size
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feeWoven (μ i) (hu i hi))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,←Finset.mul_sum] at hsum
  rw [sum_add_distrib] at hz₁ hz₂
  omega

end Aster71.Plane.Cramer.Sieve.River
end
