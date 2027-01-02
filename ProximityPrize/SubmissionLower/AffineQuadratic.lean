import ProximityPrize.SubmissionLower.AffineConic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace aaa.Plane
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable{A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable{D₁ L L':Derivation ℤ Φ Φ}
variable{G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable{R:MvPolynomial Coord E}
variable{U₂ V₂ J₂:MvPolynomial Coord E}
namespace abV
def adG(φ:MvPolynomial Coord E →ₐ[E] Φ)(δ:Derivation ℤ Φ Φ)
  (h:∀{x:Φ},x∈base φ 2→δ x∈base φ 2):
  Derivation ℤ (base φ 2) (base φ 2) where
 toLinearMap:={
  toFun:=fun x=>⟨δ x,h x.property⟩
  map_add':=fun x y=>Subtype.ext (map_add δ (x:Φ) y)
  map_smul':=fun k x=>Subtype.ext (map_smul δ.toLinearMap k (x:Φ))
 }
 map_one_eq_zero':=Subtype.ext (Derivation.map_one_eq_zero δ)
 leibniz':=fun x y=>Subtype.ext (δ.leibniz (x:Φ) y)
theorem descend(φ:MvPolynomial Coord E →ₐ[E] Φ)(δ:Derivation ℤ Φ Φ)
  (h:∀{x:Φ},x∈base φ 2→δ x∈base φ 2)
  (n:ℕ)(u:base φ 2):
  abX (adG φ δ h) n u↔abX δ n (u:Φ):=by
 induction n generalizing u with
 | zero=>
  change adG φ δ h u=0↔δ (u:Φ)=0
  exact⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩
 | succ n ih=>
  rw[abX.step,abX.step,ih];rfl
theorem adB(φ:MvPolynomial Coord E →ₐ[E] Φ)(δ:Derivation ℤ Φ Φ)
  (h:∀{x:Φ},x∈base φ 2→δ x∈base φ 2)
  (n:ℕ)(c u:base φ 2):
  abW (adG φ δ h) c n u→abW δ (c:Φ) n (u:Φ):=by
 induction n generalizing u with
 | zero=>
  change shift _ _ u=0→shift δ (c:Φ) (u:Φ)=0
  exact fun h=>congrArg Subtype.val h
 | succ n ih=>
  rw[abW.step,abW.step]
  exact ih _
theorem nonsquare(hp:aab.principal φ H)(hH:φ (pd 3 H)≠0)
  (hact:active (P*Q) 2)
  (hP:Squarefree P)(hn:P*Q≠0)
  (hu:Q.degreeOf 1<P.degreeOf 1)(x:base φ 2):(x:Φ)^2≠φ (P*Q):=by
 intro he
 obtain⟨L,M,hl,hm,hnm,h⟩:=ady x.property
 have hm':M≠0:=fun h=>hnm (by rw[h,map_zero])
 have hx:L*L=P*Q*(M*M):=by
  apply ac3 hp hH
   (acg (hl.weaken Dp) (hl.weaken Dp))
   (acg hact (acg (hm.weaken Dp) (hm.weaken Dp)))
  rw[map_mul,map_mul,map_mul φ M,h,←he];ring
 obtain⟨R,S,T,h₀,h₁,hc⟩:=peel L M
 rw[h₁] at hm'
 have hv:S^2=P*Q*T^2:=by
  apply mul_left_cancel₀ (pow_ne_zero 2 (left_ne_zero_of_mul hm'))
  rw[h₀,h₁] at hx
  linear_combination hx
 have hs:P∣S:=(hP.dvd_pow_iff_dvd (by decide:2≠0)).mp (by
  rw[hv];exact dvd_mul_of_dvd_left (dvd_mul_right ..) _)
 have hh:P∣Q:=by
  apply(hc.of_dvd_left hs).pow_right.dvd_of_dvd_mul_right (z:=T^2)
  obtain⟨U,hU⟩:=hs
  refine⟨U^2,mul_left_cancel₀ (left_ne_zero_of_mul hn) ?_⟩
  rw[hU] at hv
  linear_combination -hv
 obtain⟨U,hU⟩:=hh
 have hn':=right_ne_zero_of_mul hn
 rw[hU] at hn' hu
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')] at hu
 omega
set_option maxHeartbeats 4800000 in
theorem adz[CharP Φ 2130706433][CharP E 2130706433]
  (hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)(hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2)(hg:G.degreeOf 3=1)
  (hf:Flow φ d₀ D₀)(hz:D₀ z=0)(ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 0)(ha':φ A₀≠0)
  (hb:active B₁ 2)(hb':B₁.weightedTotalDegree Fin.val≤3)
  (h₂:G=A₀*TT+B₁)(hα:active P 1)(hβ:active Q 1)
  (hγ:active R 1)(hP:P.degreeOf 1≤2)(hQ:Q.degreeOf 1≤4)
  (hns:∀t:base φ 2,(t:Φ)^2≠φ P)
  (hsq:(2*φ G)^2=φ P*axis φ 2^2+φ Q*axis φ 2+φ R):
  P∣(pd 1 P)^24:=by
 obtain⟨δ,h,hδ⟩:=adk hp hφ hH
 let K:=base φ 2
 let e:=adG φ δ (fun {x} hx=>h.adl hx)
 let M:=adG φ (adr φ D₀ δ) (fun {x} hx=>hf.adt h hx)
 have he (n:ℕ) (u:K):abX e n u↔abX δ n (u:Φ):=descend φ δ _ n u
 have hm (t:K) (n:ℕ) (ht:abX e n t):abX e (n+1) (M t):=by
  exact(he _ _).mpr (hf.ada h t.property ((he _ _).mp ht))
 have hd₀ (t:K):D₀ (algebraMap K Φ t)=algebraMap K Φ (M t)+axis φ 2*algebraMap K Φ (e t):=
  (sub_add_cancel (D₀ (t:Φ)) (axis φ 2*δ t)).symm
 have hB:=abR B₁
 obtain⟨h₃,h₄,h₅⟩:=acO hb (by omega)
 let a:K:=⟨φ P,ac6 φ hα⟩
 let b:K:=⟨φ Q,ac6 φ hβ⟩
 let c:K:=⟨φ R,ac6 φ hγ⟩
 let d:K:=⟨2*φ A₀,mul_mem (by norm_num) (ac6 φ (ha.weaken Dp))⟩
 let k:K:=⟨2*φ (pd 2 B₁),mul_mem (by norm_num) (ac6 φ h₃)⟩
 let r:K:=⟨2*φ (B₁-SS*pd 2 B₁),mul_mem (by norm_num) (ac6 φ h₄)⟩
 have hn₂:(2:Φ)≠0:=by
  rw[show(2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
 have hnx:∀t:K,axis φ 2≠algebraMap K Φ t:=by
  intro t he
  have hu:Transcendental K (axis φ 2):=acT (independent hp hH) 2
  exact hu (by rw[he];exact isIntegral_algebraMap.isAlgebraic)
 have hny:∀u v:K,2*φ G≠algebraMap K Φ u*axis φ 2+algebraMap K Φ v:=by
  intro u v he
  have hv:2*φ G∈floorRing φ:=by
   rw[he]
   exact add_mem (mul_mem (floor_base u.property) (acF φ
    (show active SS 2 from by intro i hi;exact le_of_eq (by simpa using hi)))) (floor_base v.property)
  have h₀:(2:Φ)⁻¹∈floorRing φ:=floor_base (inv_mem (by norm_num))
  have hu:=mul_mem h₀ hv
  rw[inv_mul_cancel_left₀ hn₂] at hu
  exact abJ hp hd hg hu
 have hv:2*φ G=algebraMap K Φ d*D₀ (axis φ 2)+algebraMap K Φ k*axis φ 2+algebraMap K Φ r:=by
  change 2*φ G=2*φ A₀*D₀ (axis φ 2)+2*φ (pd 2 B₁)*axis φ 2+2*φ (B₁-SS*pd 2 B₁)
  rw[show D₀ (axis φ 2)=φ TT from hf.next 2 Dp,h₂,map_add,map_mul,map_sub,map_mul]
  unfold axis;ring
 have hd':d≠0:=fun h=>mul_ne_zero hn₂ ha' (congrArg Subtype.val h)
 have hed:e d=0:=by
  apply Subtype.ext
  change δ (2*φ A₀)=0
  rw[δ.leibniz,smul_eq_mul,smul_eq_mul,hδ _ (ha.weaken Dp),ha.silent Dp,map_zero,
   show δ 2=0 by rw[show(2:Φ)=1+1 by norm_num,map_add];simp]
  ring
 have hna:∀t:K,t^2≠a:=by
  intro t h
  exact hns t ((map_pow (algebraMap K Φ) t 2).symm.trans (congrArg (algebraMap K Φ) h))
 have hnk:(2:K)≠0:=by
  intro hh;apply hn₂
  simpa only[map_ofNat,map_zero] using congrArg (algebraMap K Φ) hh
 have hb₀:abX e 4 b:=(he _ _).mpr (adx hδ (hβ.weaken Dp) hQ)
 have ha₀:abX δ 2 (φ P):=adx hδ (hα.weaken Dp) hP
 obtain⟨v,hv₀,hw,hm'⟩:=ab3 ht hz hd₀ hm hs
  (hf.generated hφ hz hs (2*φ G)) hnx hny hnk hna hb₀ ((he _ a).mpr ha₀) (c:=c) hsq hv hd' hed
 have hp₀:φ P≠0:=by simpa using Ne.symm (hns 0)
 have hw':abW δ (δ (φ P)/(2*φ P)) 11 (v:Φ):=adB φ δ (fun {x} hx=>h.adl hx) 11 (e a/(2*a)) v hw
 exact force (r₁:=δ (φ P)/(2*φ P)) (y:=(v:Φ)) hp hH hδ (hα.weaken Dp) ha₀ (by rw[mul_div_cancel₀ _ (mul_ne_zero hn₂ hp₀)])
  (fun h=>hv₀ (Subtype.ext h)) ((he _ _).mp hm') hw'
theorem adC[CharP E 2130706433]
  (hd:P.degreeOf 2≤4)(h:pd 2 (pd 2 P)=0):P.degreeOf 2≤1:=by
 have hh:=degreeOf_pderiv_le_sub_one 2 P
 have hj:(pd 2 P).degreeOf 2=0:=by
  by_contra he
  exact abG (by omega) he h
 have hl:=degreeOf_mul_le 2 SS (pd 2 P)
 rw[degreeOf_X_self,hj] at hl
 have hv:=degreeOf_sub_le 2 P (SS*pd 2 P)
 have he:(P-SS*pd 2 P).degreeOf 2=0:=by
  by_contra he
  apply abG (by omega) he
  rw[map_sub,pderiv_mul,pderiv_X_self,h];ring
 have hu:=degreeOf_add_le 2 (P-SS*pd 2 P) (SS*pd 2 P)
 rw[sub_add_cancel] at hu
 omega
theorem shape[CharP E 2130706433](hΔ:active Δ 2)(hw:abo Fin.val 6 Δ)
  (hd:Δ.degreeOf 2=2)(hP:P=pd 2 (pd 2 Δ)+pd 2 (pd 2 Δ)):
  active P 1∧P≠0∧P.degreeOf 1≤2 ∧
  ∃Q R:MvPolynomial Coord E,active Q 1∧active R 1∧Q.degreeOf 1≤4 ∧
   Δ+Δ+(Δ+Δ)=P*SS^2+Q*SS+R:=by
 have hd':=degreeOf_pderiv_le_sub_one 2 Δ
 have hd'':=degreeOf_pderiv_le_sub_one 2 (pd 2 Δ)
 have hh:active (pd 2 (pd 2 Δ)) 1:=abC (acB (j:=2) (acB (j:=2) hΔ)) (by omega)
 have hp:active P 1:=by
  rw[hP]
  exact aca.mp ((aca.mpr hh).add (aca.mpr hh))
 have hs:active SS 2:=by intro i hi;exact le_of_eq (by simpa using hi)
 have hc:abo Fin.val 2 P:=by
  rw[hP]
  exact((hw.pd 2).pd 2).add ((hw.pd 2).pd 2)
 have ht:=abQ P 1
 have hvc:P.weightedTotalDegree Fin.val≤2:=Finset.sup_le_iff.mpr hc
 change 1*P.degreeOf 1≤_ at ht
 refine⟨hp,?_,by omega,?_⟩
 · have hn:pd 2 (pd 2 Δ)≠0:=by
    intro h;have:=adC (by omega) h;omega
   have h₂:(2:E)≠0:=by
    rw[show(2:E)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff E 2130706433];decide
   rw[hP,←two_mul]
   exact mul_ne_zero (show(2:MvPolynomial Coord E)≠0 from by
    simpa only[map_ofNat] using (map_ne_zero_iff (C (σ:=Coord)) (C_injective _ _)).mpr h₂) hn
 let F:=Δ+Δ+(Δ+Δ)-SS*(SS*P)
 have hcap:abo Fin.val 6 F:=
  ((hw.add hw).add (hw.add hw)).sub ((abo.var 2).mul ((abo.var 2).mul hc))
 have hact:active F 2:=
  aca.mp (((aca.mpr hΔ).add (aca.mpr hΔ)).add
   ((aca.mpr hΔ).add (aca.mpr hΔ)) |>.sub
    (aca.mpr (acg hs (acg hs (hp.weaken Dp)))))
 have hdeg:F.degreeOf 2≤1:=by
  have hl:F.weightedTotalDegree Fin.val≤6:=Finset.sup_le_iff.mpr hcap
  apply adC (by have:=abR F;omega)
  unfold F
  simp only[map_sub,map_add,pderiv_mul,pderiv_X_self,hp.silent (show(1:Coord)<2 by decide),
   mul_zero,add_zero,one_mul]
  linear_combination -2*hP
 obtain⟨h₁,h₂,h₃⟩:=acO hact hdeg
 refine⟨_,_,h₁,h₂,?_,?_⟩
 · have hv:abo Fin.val 4 (pd 2 F):=hcap.pd 2
   simpa using (abQ (pd 2 F) 1).trans
    (show(pd 2 F).weightedTotalDegree Fin.val≤4 from Finset.sup_le_iff.mpr hv)
 unfold F;ring
theorem adA[CharP E 2130706433](hP:Squarefree P)
  (hn:P*Q≠0)(hu:(P*Q).degreeOf 1≤4)
  (hd:P*Q∣(pderiv 1 (P*Q))^24):P.degreeOf 1≤Q.degreeOf 1:=by
 have hp:=left_ne_zero_of_mul hn
 have hq:=right_ne_zero_of_mul hn
 have hh:P∣pderiv 1 (P*Q):=
  (hP.dvd_pow_iff_dvd (by decide:24≠0)).mp ((dvd_mul_right ..).trans hd)
 rw[pderiv_mul] at hh
 have h:P∣Q*pderiv 1 P:=by
  simpa[mul_comm] using ((dvd_add_left (dvd_mul_right P (pderiv 1 Q))).mp
   (show P∣Q*pderiv 1 P+P*pderiv 1 Q by simpa[add_comm,mul_comm] using hh))
 rw[degreeOf_mul_eq hp hq] at hu
 obtain⟨j,hj,hj'⟩:=abt hp (ι:=1) (by omega)
 let d:=(pderiv (R:=E) (σ:=Coord) 1).restrictScalars ℤ
 have he:P∣Q*(pderiv 1)^[j] P:=abx (D:=d) hP h j
 obtain⟨U,hU⟩:=he
 have hv:P*U≠0:=hU ▸ mul_ne_zero hq hj
 have hm:=congrArg (degreeOf (1:Coord)) hU
 rw[degreeOf_mul_eq hq hj,hj',degreeOf_mul_eq hp (right_ne_zero_of_mul hv)] at hm
 omega
theorem adD[CharP Φ 2130706433][CharP E 2130706433]
  (hp:aab.principal φ H)(hφ:Fractions φ.toRingHom)(hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2)(hg:G.degreeOf 3=1)
  (hf:Flow φ d₀ D₀)(hz:D₀ z=0)(ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 0)(ha':φ A₀≠0)
  (hb:active B₁ 2)(hb':B₁.weightedTotalDegree Fin.val≤3)
  (hΔ:active Δ 2)(hw:Δ.weightedTotalDegree Fin.val≤6)
  (h₁:(φ G)^2=φ Δ)(h₂:G=A₀*TT+B₁)
  (hΔ':Δ=P*Q)(hn:Δ≠0)
  (hh:P.degreeOf 2<Q.degreeOf 2)(hsq:Squarefree P)(hdeg:Δ.degreeOf 2=2):
  P.weightedTotalDegree Fin.val≤1:=by
 have hn':P*Q≠0:=by rwa[←hΔ']
 have hu:P.degreeOf 2=0:=by
  rw[hΔ',degreeOf_mul_eq (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')] at hdeg
  omega
 have hp₁:=abC (abB (by rwa[←hΔ']) hn').1 hu
 let L:=pd 2 (pd 2 Q)+pd 2 (pd 2 Q)
 have he:P*L=pd 2 (pd 2 Δ)+pd 2 (pd 2 Δ):=by
  rw[hΔ',pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero hu,zero_mul,zero_add,pderiv_mul,
   pderiv_eq_zero_of_degreeOf_eq_zero hu,zero_mul,zero_add]
  unfold L;ring
 obtain⟨hl,hnl,hsize,R,F,hr,hf',hv,hshape⟩:=
  shape hΔ (Finset.sup_le_iff.mp hw) hdeg he
 by_contra! h
 have ht₀:=abp hp₁
 have hd':=hsize
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hnl) (right_ne_zero_of_mul hnl)] at hd'
 have hu':L.degreeOf 1<P.degreeOf 1:=by omega
 have hv':(2*φ G)^2=φ (P*L)*axis φ 2^2+φ R*axis φ 2+φ F:=by
  have hh:=congrArg φ hshape
  simp only[map_add,map_mul,map_pow] at hh
  rw[map_mul φ P L]
  unfold axis
  linear_combination hh+4*h₁
 have hx:=adz hp hφ hH hd hg hf hz ht hs ha ha' hb hb' h₂ hl hr hf' hsize hv
  (nonsquare hp hH (hl.weaken Dp) hsq hnl hu') hv'
 exact hu'.not_ge (adA hsq hnl (by omega) hx)
end abV
end aaa.Plane
end
