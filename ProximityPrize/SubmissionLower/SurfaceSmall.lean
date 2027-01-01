import ProximityPrize.SubmissionLower.SurfaceSection
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P I : Ideal (MvPolynomial Coord E)}
  {R H : MvPolynomial Coord E} {s v l r : ℕ}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}
theorem joint_degree (hd : dim I = 2) (hr : Prime R)
    (hm : R ∈ I) (hf : H ∉ Ideal.span {R}) (hg : H ∈ I) :
    affineDegree I ≤ (R.totalDegree:ℚ)*H.totalDegree := by
  have hi := Ideal.isPrime_span_singleton_of_prime hr
  have hi' : dim (Ideal.span {R}) = 3 := by
    have he := natDegree_affineHilbertPolynomial_span_singleton_add_one hr.ne_zero hi.ne_top
    rw [Nat.card_eq_fintype_card,Fintype.card_fin] at he
    exact Nat.succ.inj he
  have h₁ : dim (Ideal.span {R} ⊔ Ideal.span {H}) ≤ 2 :=
    (cut_drop hi hf).trans_eq (by rw [hi'])
  have h₂ : Ideal.span {R} ⊔ Ideal.span {H} ≤ I :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
      ((Ideal.span_singleton_le_iff_mem _).mpr hg)
  have h₃ := (coeff_mono (B:=ordinary E Coord) h₂ h₁).trans
    (coeff_principal hi hi' hf (show (ordinary E Coord).lifts H H.totalDegree from ⟨H,le_rfl,rfl⟩))
  rw [←affineDegree_span_singleton hr.ne_zero,ordinary_coeff hi',ordinary_coeff hd]
  norm_num [Nat.factorial] at h₃ ⊢
  linarith only [h₃]
theorem window {a b : ℚ} {m : ℕ}
    (ha : 0 < a) (ha' : a ≤ 1610000) (hm : a ≤ 210*m)
    (hb : 40000 ≤ b) (hb' : b ≤ 8150*a) :
    ∃ n c k j : ℕ, 2*n ≤ k*96 ∧ k+j ≤ 78750 ∧ j ≤ 31000 ∧ c ≤ m ∧ c ≤ n/4 ∧
      (n:ℚ)*a < j*b ∧ ((n:ℚ)*b+1 < c*(n:ℚ)^2/3 ∨
        c ≤ n/20 ∧ (n:ℚ)*b+1 < 19*c*(n:ℚ)^2/40) := by
  by_cases hhi : 2000*a ≤ b
  · refine ⟨3620000,min m 180000,75500,3000,by decide,by decide,by decide,
      min_le_left _ _,by omega,?_,?_⟩
    · push_cast;linarith
    right
    refine ⟨by omega,?_⟩
    rcases le_total m 180000 with h|h
    · rw [min_eq_left h];push_cast;linarith
    rw [min_eq_right h];push_cast;linarith
  let t := min 500000 ⌊7500*b/a⌋₊
  have ht : t ≤ 500000 := min_le_left _ _
  have hta : (t:ℚ)*a ≤ 7500*b :=
    (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (by have : 0 < b := (by linarith); positivity)))
  have hlo : 180 ≤ (t:ℚ) := by
    have hh : (180:ℚ) ≤ 7500*b/a := (le_div_iff₀ ha).mpr (by linarith)
    exact_mod_cast (le_min (by decide : 180 ≤ 500000) (Nat.le_floor hh))
  have hm' : 3*b+3 < 4*(t:ℚ)*m ∧ 3*b+3 < 4*(t:ℚ)*t := by
    have hx := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
    rcases le_total 500000 ⌊7500*b/a⌋₊ with hh|hh
    · have he : (t:ℚ) = 500000 := by rw [show t = 500000 from min_eq_left hh];norm_num
      rw [he] at hx ⊢
      constructor <;> linarith
    have hh' := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (7500*b/a))
    rw [show ⌊7500*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
    have hta' := mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
    have ht' := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
    constructor <;> linarith
  refine ⟨4*t,min m t,47000,31000,by omega,by decide,by decide,min_le_left _ _,by omega,?_,?_⟩
  · push_cast; linarith
  left
  have hc : 3*b+3 < 4*(t:ℚ)*(min m t:ℕ) := by
    rcases le_total m t with h|h
    · rw [min_eq_left h];exact hm'.1
    rw [min_eq_right h];exact hm'.2
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hlo,mul_lt_mul_of_pos_left hc (show (0:ℚ)<t by linarith)]
theorem tangent_mid [CharP E 2130706433] [Infinite E] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hi : I.IsPrime) (hd : dim I = 2)
    (hip : I ≤ P) (ht : Tangent D I) (hr : Prime R) (hm : R ∈ I)
    (hr' : pderiv 3 R ≠ 0) (h₀ : R.totalDegree ≤ 210)
    (hh : H ∈ I) (hh' : pderiv 3 H ∉ I)
    (ha : affineDegree I ≤ 1610000)
    (hz : 40000 ≤ affineDegree P) (hx : affineDegree P ≤ 8150*affineDegree I)
    (hs : 96 ≤ s) (hv : 96 ≤ v) (hf : 78750 ≤ r) : Tangent D P := by
  have he := Projection.base_dim hi hd hh hh'
  have hb : (Projection.base I).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨p,hp,hp'⟩ := Projection.prime_surface hb he
  have hp₀ : Projection.lower E p ∈ I := by
    change p ∈ Projection.base I
    rw [hp'];exact Ideal.mem_span_singleton_self _
  have hp₁ : Projection.lower E p ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
  have hbound : affineDegree I ≤ 210*p.totalDegree := by
    apply (joint_degree hd hr hm (Projection.independent hp₁ (Projection.lower_degree3 _) hr') hp₀).trans
    exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
      (by positivity) (by norm_num)
  obtain ⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩ :=
    window (affineDegree_pos hi.ne_top) ha hbound hz hx
  have hne : T.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty] at hh
    apply h.excess
    exact load_unit h.dim_eq (by rw [hh,card_empty,Nat.cast_zero]; positivity)
  obtain ⟨z,hz⟩ := hne
  have hsmall := curve_section_bound h.prime h.dim_eq (h.sites z hz) n
  have hlarge : (n:ℚ)*affineDegree P+1 <
      (affineHilbertFunction (Ideal.span {p}) n:ℚ) := by
    rcases hspace with h₀|⟨hd₀,h₀⟩
    · exact h₀.trans_le (section_min hp.ne_zero (Nat.cast_le.mpr hm') hn')
    exact h₀.trans_le (section_deep hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
  rw [affineDegree,show (affineHilbertPolynomial P).natDegree = 1 from h.dim_eq] at hlarge
  norm_num [Nat.factorial] at hlarge
  rw [←hp'] at hlarge
  have hrank := ((Nat.cast_le.mpr (Projection.base_bound P n) :
      (affineHilbertFunction (Projection.base P) n:ℚ) ≤ affineHilbertFunction P n).trans
      hsmall).trans_lt hlarge
  have hsub : Projection.base I ≤ Projection.base P := fun _ hg => hip hg
  obtain ⟨g,hg,hg',hdg⟩ := shrink_section hsub (Nat.cast_lt.mp hrank)
  let L := Projection.lower E g
  have hdg' : L.totalDegree ≤ n := (totalDegree_rename_le _ _).trans hdg
  have hcost : Tariff B s v L k := by
    have hk : 2*n ≤ k*s := hn.trans (Nat.mul_le_mul_left k hs)
    have hk' : 2*n ≤ k*v := hn.trans (Nat.mul_le_mul_left k hv)
    constructor
    · rw [h.speeds.first]
      exact WeightCap.of_total (by omega)
    rw [h.speeds.second]
    have hcap : WeightCap (fun i : Fin 3 => i.val) (g.totalDegree*2) g :=
      weight_ordinary (k:=2) (fun i : Fin 3 => show i.val ≤ 2 by omega) g
    apply (hcap.mono (show g.totalDegree*2 ≤ k*v by omega)).substitute (Projection.lower E).toRingHom
    · intro x
      change WeightCap Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
      rw [rename_C];exact WeightCap.const _
    intro i
    change WeightCap Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
    rw [rename_X];exact WeightCap.var _
  have hc' : Still D P j₁ L := h.still hcost (t:=1) (by decide) (by omega)
    (fun z hz => thick_one.mpr (h.sites z hz L hg)) hc.samples hc.deriv
  apply trace_tangent hi hd hip h.prime h.dim_eq ht (show L ∉ I from hg') hc' (by omega)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
    (affineDegree_pos hi.ne_top).le) ht'
end Aster71.Trace
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P J:Ideal (MvPolynomial Coord E)}
 {R F G A Z₀:MvPolynomial Coord E}{i a:Coord}
 {d:Derivation ℤ E E}{n k:ℕ}
theorem orbit_lower(hP:P.IsPrime)(hsep:pderiv 3 R∉P)
  (ht:Tangent ((scalarMotion d R).differential d) P)
  (h:active F 2)(hm:F∈P):dr d 1 (after 3) F∈P:=by
 have he:(scalarMotion d R).differential d F =
   pderiv 3 R*(Implicit.delta d (after 3) R 3 F):=by
  unfold scalarMotion Motion.differential Implicit.delta
  rw[dr_apply,dr_apply]
  simp only[Implicit.motion,mul_add,mul_sum,mul_assoc]
 have hu:=ht F hm
 rw[he,Implicit.delta_formula,h.silent (by decide:(2:Coord)<3),mul_zero,sub_zero] at hu
 exact(hP.mem_or_mem ((hP.mem_or_mem hu).resolve_left hsep)).resolve_left hsep
theorem advance{w:ℕ}(hP:P.IsPrime)(hsep:pderiv 3 R∉P)
  (ht:Tangent ((scalarMotion d R).differential d) P)
  (h:Law F i n w)(hm:F∈P)(hi:pderiv i F∉P)(hle:i≤2):
  ∃g u,g∈P∧Law g 2 n u∧u-2≤w-i.val∧pderiv 2 g∉P:=by
 generalize he:2-i.val=k
 induction k using Nat.strong_induction_on generalizing i F w with
 | ind k ih=>
  by_cases hi':i=2
  · subst i;exact⟨F,w,hm,h,by omega,hi⟩
  let a:Coord:=⟨i.val+1,by omega⟩
  have ha:i.val+1=a.val:=rfl
  have hh:=orbit_lower hP hsep ht (h.upper.weaken hle) hm
  have heq:dr d 1 (after 3) F=dr d 1 (after a) F:=by
   rw[dr_apply,dr_apply]
   congr 1
   refine sum_congr rfl fun m _=> ?_
   by_cases hm':m≤ i
   · simp only[after,dif_pos (show m<3 by omega),dif_pos (show m<a by omega)]
   rw[h.upper.silent (by omega:i< m),mul_zero,mul_zero]
  rw[heq] at hh
  obtain⟨g,u,hg,hl,he',hg'⟩:=ih (2-a.val) (by omega)
   (h.next (d:=d) (follows ha)) hh (by rwa[prolong_pd d h.upper ha]) (by omega) rfl
  exact⟨g,u,hg,hl,by omega,hg'⟩
theorem parameter[CharP E 2130706433](hp:P.IsPrime)(hs:pderiv 3 R∉P)
  (ht:Tangent ((scalarMotion d R).differential d) P)
  (hm:F∈P)(hne:F≠0)(hv:F.degreeOf 3=0)
  (hd:F.totalDegree<2130706433):
  ∃g∈P,active g 2∧pderiv 2 g∉P∧(pderiv 2 g).totalDegree≤F.totalDegree ∧
   weightedTotalDegree Fin.val (pderiv 2 g)≤weightedTotalDegree Fin.val F:=by
 have hn:=has_variable hp.ne_top hm hne
 let i:=F.vars.max' hn
 have hi:i∈F.vars:=max'_mem _ _
 have hl:i≤2:=by
  by_contra h
  exact mem_vars_iff_degreeOf_ne_zero.mp hi (by rw[show i=3 by omega,hv])
 have hq:Law F i F.totalDegree (weightedTotalDegree Fin.val F):=
  ⟨le_rfl,Finset.sup_le_iff.mp le_rfl,fun _ h=>le_max' _ _ h⟩
 obtain⟨f,k,b,hf,hk,hw,hfp,hk'⟩:=hq.descend hi hd hp.ne_top hm
 obtain⟨g,u,hg,hu,hl',hs'⟩:=advance hp hs ht hf hfp hk' (hk.trans hl)
 refine⟨g,hg,hu.upper,hs',(ordinary_partial ..).trans ((Nat.sub_le _ _).trans hu.ordinary),?_⟩
 exact(Finset.sup_le_iff.mpr (hu.index.pd 2)).trans (hl'.trans (hw.trans (Nat.sub_le _ _)))
theorem clear_top(ha:active A 2)(hz:active Z₀ 2)(G:MvPolynomial Coord E):
  ∃n q,active q 2∧ ∀P:Ideal (MvPolynomial Coord E),
   Z₀+MvPolynomial.X 3*A∈P→Ideal.Quotient.mk P q =
    Ideal.Quotient.mk P (G*A^n):=by
 induction G using MvPolynomial.induction_on with
 | C x=>exact⟨0,C x,by simp[active],fun _ _=>by simp⟩
 | add f g hf hg=>
  obtain⟨i,a,ha',he⟩:=hf
  obtain⟨j,b,hb',he'⟩:=hg
  refine⟨i+j,a*A^j+b*A^i,?_,fun P h=> ?_⟩
  · have hh:=kept_iff.mpr ha
    exact kept_iff.mp (by simpa using
     ((kept_iff.mpr ha').mul (hh.pow j)).add ((kept_iff.mpr hb').mul (hh.pow i)))
  rw[map_add,map_mul,map_mul _ b,he P h,he' P h]
  simp only[map_add,map_mul,map_pow,pow_add];ring
 | mul_X f i hf=>
  obtain⟨n,q,hq,he⟩:=hf
  by_cases hi:i=3
  · subst i
    refine⟨n+1,q*(-Z₀),kept_iff.mp ((kept_iff.mpr hq).mul (kept_iff.mpr hz).neg),fun P h=> ?_⟩
    have hh:=Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw[map_add,map_mul,add_comm,←eq_neg_iff_add_eq_zero] at hh
    rw[map_mul,he P h,map_neg,←hh]
    simp only[pow_succ,map_mul];ring
  have hu:active (MvPolynomial.X i:MvPolynomial Coord E) 2:=by
   intro j hj
   simp only[vars_X,mem_singleton] at hj
   omega
  refine⟨n,q*MvPolynomial.X i,kept_iff.mp ((kept_iff.mpr hq).mul (kept_iff.mpr hu)),fun P h=> ?_⟩
  rw[map_mul,he P h,←map_mul,mul_right_comm]
theorem transfer(hp:P.IsPrime)(hj:J.IsPrime)
  (hs:pderiv 3 R∉P)(hs':pderiv 3 R∉J)
  (ht:Tangent ((scalarMotion d R).differential d) P)
  (ht':Tangent ((scalarMotion d R).differential d) J)
  (he:Projection.base P=Projection.base J)(hf:F∈P)
  (hu:active F 2)(hv:pderiv 2 F∉P):J≤P:=by
 have iff₀ (G:MvPolynomial Coord E) (hg:active G 2):G∈P↔G∈J:=by
  conv_lhs=>rw[←Projection.back hg]
  change Projection.sectionAt 0 G∈Projection.base P↔_
  rw[he]
  change Projection.lower E (Projection.sectionAt 0 G)∈J↔_
  rw[Projection.back hg]
 have h:=orbit_lower hp hs ht hu hf
 have h':=orbit_lower hj hs' ht' hu ((iff₀ F hu).mp hf)
 rw[prolong d F (by rfl:(2:Coord).val+1=(3:Coord).val)] at h h'
 intro g hg
 obtain⟨n,q,hq,he⟩:=clear_top (active_pd (j:=2) hu) (active.shifted (d:=d) hu) g
 have hjq:q∈J:=Ideal.Quotient.eq_zero_iff_mem.mp ((he J h').trans
  (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ hg)))
 have hpq:=(iff₀ q hq).mpr hjq
 have hh:=Ideal.Quotient.eq_zero_iff_mem.mp ((he P h).symm.trans
  (Ideal.Quotient.eq_zero_iff_mem.mpr hpq))
 exact(hp.mem_or_mem hh).resolve_right fun e=>hv (hp.mem_of_pow_mem _ e)
end Aster71.Trace
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open Polynomial
open scoped Classical
variable{E R:Type} [Field E][CommRing R][Nontrivial R][Algebra E R]{S:Subalgebra E R}
 {P:Ideal R}{x:R}{A B:Derivation ℤ R R}
private theorem drop_term{L:Type} [CommRing L][Nontrivial L]{p q:Polynomial L}{n:ℕ}
  (hn:0<n)(hp:p.natDegree≤n)(hq:q.natDegree≤n)
  (hc:p.coeff n=q.coeff n):(p-q).natDegree<n:=by
 suffices hh:(p-q).natDegree≤n-1 by omega
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro i hi
 rw[coeff_sub,sub_eq_zero]
 rcases eq_or_ne n i with rfl|h
 · exact hc
 rw[coeff_eq_zero_of_natDegree_lt (show p.natDegree< i by omega),
  coeff_eq_zero_of_natDegree_lt (show q.natDegree< i by omega)]
private theorem pseudo_drop{L:Type} [CommRing L][Nontrivial L]{p q:Polynomial L}
  (h:p.natDegree≤q.natDegree)(hn:0<q.natDegree):
  (C p.leadingCoeff*q-C q.leadingCoeff*(p*Polynomial.X^(q.natDegree-p.natDegree))).natDegree <
   q.natDegree:=by
 apply drop_term hn (natDegree_C_mul_le _ _)
  ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_))
 · rw[coeff_C_mul,coeff_C_mul,coeff_mul_X_pow',ite_eq_left (by omega),
    Nat.sub_sub_self h,coeff_natDegree,coeff_natDegree,mul_comm]
 rw[natDegree_X_pow];omega
private theorem erase_drop{L:Type} [CommRing L][Nontrivial L]{p:Polynomial L}
  (hn:0<p.natDegree):(p-C p.leadingCoeff*Polynomial.X^p.natDegree).natDegree<p.natDegree:=by
 apply drop_term hn le_rfl ((natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le)
 rw[coeff_C_mul,coeff_X_pow_self,mul_one,coeff_natDegree]
theorem two_derivations(hp:P.IsPrime)
  (ha:∀y∈S,y∈P→ A y∈P)(hb:∀y∈S,y∈P→B y∈P)
  (p q:Polynomial S)(hf:aeval x p∈P)(hg:aeval x q∈P):
  A (aeval x p)*B (aeval x q)-A (aeval x q)*B (aeval x p)∈P:=by
 let e:Polynomial S →ₐ[S] R:=aeval x
 let φ:=Ideal.Quotient.mk P
 have he (p:Polynomial S):e (C p.leadingCoeff)∈S:=by
  rw[show e=aeval x from rfl,aeval_C];exact p.leadingCoeff.property
 let good (p q:Polynomial S):=φ (A (e p))*φ (B (e q))=φ (A (e q))*φ (B (e p))
 have hprod (D:Derivation ℤ R R) (v w:R) (hw:w∈P):
   φ (D (v*w))=φ v*φ (D w):=by
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,
   show φ w=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hw,zero_mul,add_zero]
 have aux (n:ℕ) (u v:Polynomial S) (hu:e u∈P) (hv:e v∈P)
   (hn:u.natDegree+v.natDegree≤n):good u v:=by
  induction n using Nat.strong_induction_on generalizing u v with
  | ind n ih=>
   have step (f g:Polynomial S) (hf:e f∈P) (hg:e g∈P)
     (hl:f.natDegree+g.natDegree≤n)(hle:f.natDegree≤g.natDegree):
     good f g:=by
    by_cases hf₀:f.natDegree=0
    · have hfs:e f∈S:=by
       rw[eq_C_of_natDegree_eq_zero hf₀,show e=aeval x from rfl,aeval_C]
       exact(f.coeff 0).property
      unfold good
      rw[show φ (A (e f))=0 from Ideal.Quotient.eq_zero_iff_mem.mpr (ha _ hfs hf),
        show φ (B (e f))=0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hb _ hfs hf),
        zero_mul,mul_zero]
    let c:=C f.leadingCoeff
    by_cases hlead:e c∈P
    · let f':=f-c*Polynomial.X^f.natDegree
      have hdeg:f'.natDegree<f.natDegree:=erase_drop (by omega)
      have hf':e f'∈P:=by
       unfold f'
       rw[map_sub,map_mul]
       exact Ideal.sub_mem _ hf (Ideal.mul_mem_right _ _ hlead)
      have hh:=ih (f'.natDegree+g.natDegree) (by omega) f' g hf' hg le_rfl
      have heq (D:Derivation ℤ R R) (hD:D (e c)∈P):
        φ (D (e f'))=φ (D (e f)):=by
       unfold f'
       rw[map_sub,map_mul,map_sub,map_sub,mul_comm (e c),hprod _ _ _ hlead,
        show φ (D (e c))=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hD,mul_zero,sub_zero]
      unfold good at hh ⊢
      rwa[heq A (ha _ (he f) hlead),heq B (hb _ (he f) hlead)] at hh
    let b:=C g.leadingCoeff*Polynomial.X^(g.natDegree-f.natDegree)
    let g':=c*g-b*f
    have hdeg:g'.natDegree<g.natDegree:=by
     unfold g' b c
     rw[mul_assoc,mul_comm (Polynomial.X^_) f]
     exact pseudo_drop hle (by omega)
    have hg':e g'∈P:=by
     unfold g'
     rw[map_sub,map_mul,map_mul]
     exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hg) (Ideal.mul_mem_left _ _ hf)
    have hh:=ih (f.natDegree+g'.natDegree) (by omega) f g' hf hg' le_rfl
    have heq (D:Derivation ℤ R R):
      φ (D (e g'))=φ (e c)*φ (D (e g))-φ (e b)*φ (D (e f)):=by
     unfold g'
     rw[map_sub,map_mul,map_mul,map_sub,map_sub,hprod _ _ _ hg,hprod _ _ _ hf]
    unfold good at hh ⊢
    rw[heq A,heq B] at hh
    have hn:φ (e c)≠0:=fun h=>hlead (Ideal.Quotient.eq_zero_iff_mem.mp h)
    haveI:=hp
    apply mul_left_cancel₀ hn
    linear_combination hh
   rcases le_total u.natDegree v.natDegree with h|h
   · exact step u v hu hv hn h
   exact(step v u hv hu (by omega) h).symm
 apply Ideal.Quotient.eq_zero_iff_mem.mp
 rw[map_sub,map_mul,map_mul,sub_eq_zero]
 exact aux _ p q hf hg le_rfl
end Aster71.Trace
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P : Ideal (MvPolynomial Coord E)}
  {F G : MvPolynomial Coord E} {s v l r : ℕ} {i : Coord} {w : Set Coord}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}
theorem present (h : G ∈ supported E (insert i w)) :
    ∃ p : Polynomial (supported E w), Polynomial.aeval (MvPolynomial.X i) p = G := by
  rw [supported_eq_adjoin_X,Set.image_insert_eq] at h
  induction h using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with rfl|hy
    · exact ⟨Polynomial.X, Polynomial.aeval_X _⟩
    have hy' : y ∈ supported E w := Algebra.subset_adjoin hy
    exact ⟨Polynomial.C ⟨y,hy'⟩,Polynomial.aeval_C ..⟩
  | algebraMap a =>
    exact ⟨Polynomial.C ⟨_,(supported E w).algebraMap_mem a⟩,Polynomial.aeval_C ..⟩
  | add x y _ _ ha hb =>
    obtain ⟨p,rfl⟩ := ha
    obtain ⟨q,rfl⟩ := hb
    exact ⟨p+q,map_add ..⟩
  | mul x y _ _ ha hb =>
    obtain ⟨p,rfl⟩ := ha
    obtain ⟨q,rfl⟩ := hb
    exact ⟨p*q,map_mul ..⟩
theorem insert_variable (hp : P.IsPrime)
    (hw : ∀ g ∈ supported E w, g ∈ P → D g ∈ P)
    (hi : i ∉ w) (hf : F ∈ supported E (insert i w))
    (hfp : F ∈ P) (hfa : pderiv i F ∉ P) (hfd : D F ∈ P) :
    ∀ g ∈ supported E (insert i w), g ∈ P → D g ∈ P := by
  intro g hg hgp
  let A := Derivation.restrictScalars ℤ (pderiv i : Derivation E (MvPolynomial Coord E) _)
  have ha : ∀ y ∈ supported E w, y ∈ P → A y ∈ P := by
    intro y hy _
    change pderiv i y ∈ P
    rw [pderiv_eq_zero_of_notMem_vars (fun h => hi (mem_supported.mp hy h))]
    exact Ideal.zero_mem _
  obtain ⟨p,rfl⟩ := present hf
  obtain ⟨q,rfl⟩ := present hg
  have hu := two_derivations hp ha hw p q hfp hgp
  have hh := Ideal.add_mem _ hu (Ideal.mul_mem_left _ (A (Polynomial.aeval (MvPolynomial.X i) q)) hfd)
  rw [sub_add_cancel] at hh
  exact (hp.mem_or_mem hh).resolve_left hfa
theorem base_vanish (hp : P.IsPrime) {x y : Coord → E} (hx : x ∈ zeroLocus E P)
    (hy : y ∈ zeroLocus E P) (hne : x 0 ≠ y 0)
    (h : G ∈ supported E {0}) (hg : G ∈ P) : G = 0 := by
  have h₀ : MvPolynomial.X 0 - MvPolynomial.C (x 0) ∉ P := by
    intro hm
    have hh := hy _ hm
    rw [map_sub,aeval_X,aeval_C,sub_eq_zero] at hh
    exact hne hh.symm
  have he : ∀ i ∈ G.vars, i = 0 := fun _ hi => mem_supported.mp h hi
  rw [←diagonal_only he] at hg ⊢
  generalize diagonal G = p at hg ⊢
  induction p using WellFounded.induction (measure Polynomial.natDegree).wf with
  | h p ih =>
    by_cases hzero : p = 0
    · rw [hzero,map_zero]
    have hval := hx _ hg
    have hc : (aeval x).comp (Polynomial.aeval (R:=E) (MvPolynomial.X (σ:=Coord) (R:=E) 0)) =
        Polynomial.aeval (x 0) := by ext; simp
    have he' : Polynomial.eval (x 0) p = 0 := by
      rw [←Polynomial.coe_aeval_eq_eval,←hc];exact hval
    obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr he'
    have hne' : q ≠ 0 := fun h => hzero (by rw [hq,h,mul_zero])
    have hd : q.natDegree < p.natDegree := by
      rw [hq,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hne',Polynomial.natDegree_X_sub_C];omega
    rw [hq,map_mul,map_sub,Polynomial.aeval_X,Polynomial.aeval_C] at hg ⊢
    rw [ih q hd ((hp.mem_or_mem hg).resolve_left h₀),mul_zero]
end Aster71.Trace
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P : Ideal (MvPolynomial Coord E)}
  {F G : MvPolynomial Coord E} {s v l r : ℕ} {i : Coord} {w : Set Coord}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}
theorem on_pair (hp : P.IsPrime) (hd : dim P = 1) {x : Coord → E} (hx : x ∈ zeroLocus E P)
    (hz : affineDegree P ≤ 40000) (hi : i ≠ 0) :
    ∃ G ∈ P, G ∈ supported E {i,0} ∧ G ≠ 0 ∧ G.totalDegree ≤ 80000 := by
  let a : Fin 2 → Coord := ![i,0]
  have hinj : Function.Injective a := by
    intro u v he
    fin_cases u <;> fin_cases v
    · rfl
    · exact (hi he).elim
    · exact (hi he.symm).elim
    · rfl
  let L := rename (R:=E) a
  let f := Ideal.quotientMapₐ P L (bot_le : (⊥ : Ideal (MvPolynomial (Fin 2) E)) ≤ P.comap L)
  let V := quotientDegreeLE (⊥ : Ideal (MvPolynomial (Fin 2) E)) 80000
  let g := f.toLinearMap.domRestrict V
  have hr : LinearMap.range g ≤ quotientDegreeLE P 80000 := by
    rintro _ ⟨⟨q,hq⟩,rfl⟩
    obtain ⟨p,hp',rfl⟩ := mem_quotientDegreeLE.mp hq
    exact mk_mem_quotientDegreeLE ((totalDegree_rename_le a p).trans hp')
  have hn : ¬ Function.Injective g := by
    intro h'
    have hb : affineHilbertFunction (⊥ : Ideal (MvPolynomial (Fin 2) E)) 80000 ≤
        affineHilbertFunction P 80000 :=
      LinearMap.finrank_le_finrank_of_injective
        (f:=g.codRestrict (quotientDegreeLE P 80000) (fun v => hr ⟨v,rfl⟩))
        (fun _ _ hh => h' (congrArg Subtype.val hh))
    have he := curve_section_bound hp hd hx 80000
    rw [affineDegree,show (affineHilbertPolynomial P).natDegree = 1 from hd] at hz
    rw [affineHilbertFunction_bot,Nat.card_fin,Nat.choose_two_right] at hb
    have ht : (3200120001:ℚ) ≤ affineHilbertFunction P 80000 := by exact_mod_cast hb
    norm_num [Nat.factorial] at hz he
    linarith only [ht,he,hz]
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨⟨q,hq⟩,he,hn⟩ := hn
  obtain ⟨p,hp',rfl⟩ := mem_quotientDegreeLE.mp hq
  refine ⟨L p,Ideal.Quotient.eq_zero_iff_mem.mp he,mem_supported.mpr ?_,?_,
    (totalDegree_rename_le a p).trans hp'⟩
  · intro z hz
    obtain ⟨k,_,rfl⟩ := mem_image.mp (vars_rename a p hz)
    fin_cases k <;> simp [a]
  · intro hh
    have h₀ := (map_eq_zero_iff _ (rename_injective a hinj)).mp hh
    exact hn (Subtype.ext (show Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial (Fin 2) E)) p = 0 by rw [h₀,map_zero]))
theorem pair_rel [CharP E 2130706433] (hp : P.IsPrime)
    {x y : Coord → E} (hx : x ∈ zeroLocus E P) (hy : y ∈ zeroLocus E P)
    (hne : x 0 ≠ y 0) (h : G ∈ supported E {i,0}) (hg : G ∈ P)
    (h₀ : G ≠ 0) (hd : G.totalDegree ≤ 80000) :
    ∃ F ∈ P, F ∈ supported E {i,0} ∧ F.totalDegree ≤ 80000 ∧ pderiv i F ∉ P := by
  induction G using WellFounded.induction (measure totalDegree).wf with
  | h G ih =>
    by_cases hv : i ∈ G.vars
    · by_cases hl : pderiv i G ∈ P
      · have hne' := active_partial (show G.totalDegree < 2130706433 by omega) hv
        have hl' : pderiv i G ∈ supported E {i,0} :=
          mem_supported.mpr (fun _ hu => mem_supported.mp h (partial_vars hu))
        have ht : 0 < G.totalDegree := (Nat.pos_of_ne_zero
          (mem_vars_iff_degreeOf_ne_zero.mp hv)).trans_le (degreeOf_le_totalDegree ..)
        have he := ordinary_partial G i
        exact ih _ (show (pderiv i G).totalDegree < G.totalDegree by omega)
          hl' hl hne' (by omega)
      exact ⟨G,hg,h,hd,hl⟩
    apply (h₀ (base_vanish hp hx hy hne (mem_supported.mpr ?_) hg)).elim
    intro k hk
    rcases mem_supported.mp h hk with rfl|hh
    · exact (hv hk).elim
    exact hh
theorem tangent_small [CharP E 2130706433] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hz : affineDegree P ≤ 40000)
    (hs : 96 ≤ s) (hv : 96 ≤ v) (hf : 78750 ≤ r) (hl : l ≤ r)
    (hj : Set.InjOn (fun z => j z 0) (T : Set K)) : Tangent D P := by
  have hmany : 1 < T.card := by
    by_contra! h'
    apply h.excess
    have he : 1 ≤ (r:ℚ)/l := by
      rw [le_div_iff₀ (by exact_mod_cast h.speeds.pos),one_mul]
      exact_mod_cast hl
    exact load_unit h.dim_eq ((show (T.card:ℚ) ≤ 1 by exact_mod_cast h').trans he)
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hmany
  have hm : j x 0 ≠ j y 0 := fun he => hne (hj hx hy he)
  have hu : ∀ w : Finset Coord, ∀ g ∈ supported E (insert 0 (w:Set Coord)), g ∈ P → D g ∈ P := by
    intro w
    induction w using Finset.induction_on with
    | empty =>
      intro g hg hgp
      rw [Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord) = {0} by ext; simp] at hg
      rw [base_vanish h.prime (h.sites _ hx) (h.sites _ hy) hm hg hgp,map_zero]
      exact Ideal.zero_mem _
    | @insert i w hi ih =>
      rw [coe_insert,Set.insert_comm]
      by_cases hed : i = 0
      · subst i
        simpa using ih
      let u := insert (0:Coord) (w:Set Coord)
      have hw₀ : (0:Coord) ∈ u := Set.mem_insert _ _
      have hi' : i ∉ u := by simp [u,hi,hed]
      obtain ⟨g,hg,hwg,hg₀,hdg⟩ := on_pair h.prime h.dim_eq (h.sites _ hx) hz hed
      obtain ⟨f,hf',hfw,hfd,hfp⟩ :=
        pair_rel h.prime (h.sites _ hx) (h.sites _ hy) hm hwg hg hg₀ hdg
      have hd := h.impose hc hf' (k:=2500) (n:=2) (by omega) (by omega) (by omega)
      have hh : f ∈ supported E (insert i u) :=
        supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
      exact insert_variable h.prime ih hi' hh hf' hfp (hd 1 (by decide))
  intro g hg
  exact hu univ g (mem_supported.mpr (by simp)) hg
end Aster71.Trace
end
end
