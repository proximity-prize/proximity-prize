import ProximityPrize.SubmissionLower.Sky013
import ProximityPrize.SubmissionLower.LegacyPart183
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCut -/
namespace Quartz71.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
noncomputable section
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators
open Koala7000.Bezout3Cap (pointKer4 DimLE4 dimLE4_after_section one_le_lengthAt4)
open Koala7014.Bezout4Cap
open Koala7014.CascadePair (sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2 minimalPrime_surfCut_dim1)
open Koala7000.StaticDiff (na0X one_le_curveDeg4_U_of_domZ)
open Koala7014.IsolatedJet22J (Kcost1 lamMode1)
open Koala7000.FloorBeforeFrob (isolatedCurve22J_of_minimalPrime)
def onPlane:Poly4 →ₐ[BaseField] Poly4:=aeval ![MvPolynomial.X 0,MvPolynomial.X 1,0,MvPolynomial.X 3]
lemma onPlane_fixed{P:Poly4}(hP:P.degreeOf 2=0):onPlane P=P:=by
 classical
 have hmem:∀m∈P.support,m 2=0:=by
  intro m hm
  rw[degreeOf_eq_sup] at hP
  exact Nat.eq_zero_of_le_zero ((Finset.le_sup (f:=fun t:Fin 4 →₀ ℕ=>t 2) hm).trans hP.le)
 conv_lhs=>rw[P.as_sum,map_sum]
 conv_rhs=>rw[P.as_sum]
 refine Finset.sum_congr rfl fun m hm=> ?_
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by intro i;simp),Fin.prod_univ_four,hmem _ hm]
 simp[onPlane,algebraMap_eq]
lemma van_plane(P:Poly4):MvPolynomial.X 2∣P-onPlane P:=by
 induction P using MvPolynomial.induction_on with
 | C r=>simp[onPlane]
 | add p q hp hq=>rw[map_add,add_sub_add_comm];exact dvd_add hp hq
 | mul_X p k hp=>
  have hk:(MvPolynomial.X 2:Poly4)∣MvPolynomial.X k-onPlane (MvPolynomial.X k):=by
   fin_cases k<;>simp[onPlane]
  rw[map_mul]
  convert dvd_add (dvd_mul_of_dvd_left hp (MvPolynomial.X k))
   (dvd_mul_of_dvd_right hk (onPlane p)) using 1
  ring
def surface(f:Poly4):=Ideal.span {MvPolynomial.X 2,f}
lemma surface_mem{f:Poly4}(hplane:onPlane f=f)(Q:Poly4):
  Q∈surface f↔f∣onPlane Q:=by
 have he:surface f=Ideal.span {MvPolynomial.X 2}⊔Ideal.span {f}:=by
  rw[surface,Ideal.span_insert,sup_comm]
 rw[he]
 constructor
 · intro h
   obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp h
   obtain⟨u,rfl⟩:=Ideal.mem_span_singleton.mp ha
   obtain⟨v,rfl⟩:=Ideal.mem_span_singleton.mp hb
   have hv:onPlane (MvPolynomial.X 2)=0:=by simp[onPlane]
   rw[map_add,map_mul,map_mul,hv,hplane,zero_mul,zero_add]
   exact dvd_mul_right _ _
 · intro h
   have h1:=Ideal.mem_span_singleton.mpr (van_plane Q)
   have h2:=Ideal.mem_span_singleton.mpr h
   exact Submodule.mem_sup.mpr ⟨_,h1,_,h2,sub_add_cancel _ _⟩
lemma surface_prime{f:Poly4}(hf:Irreducible f)(hplane:onPlane f=f):
  (surface f).IsPrime:=by
 have hp:=UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
 constructor
 · intro htop
   have hu:=(surface_mem hplane 1).mp (by rw[htop];trivial)
   rw[map_one] at hu
   exact hf.not_isUnit (isUnit_of_dvd_one hu)
 · intro a b hab
   rw[surface_mem hplane,map_mul] at hab
   rw[surface_mem hplane,surface_mem hplane]
   exact hp.dvd_or_dvd hab
lemma surface_min{f:Poly4}(hf:Irreducible f)(hplane:onPlane f=f):
  (Ideal.span {MvPolynomial.X 2,f}).IsMinimalPrime (surface f):=
 ⟨⟨surface_prime hf hplane,le_rfl⟩,fun _ h _=>h.2⟩
lemma surface_proper{f:Poly4}(hf:f≠0)(hplane:onPlane f=f):
  ¬ MvPolynomial.X 2∣f:=by
 rintro ⟨a,ha⟩
 apply hf
 calc
  f= onPlane f:=hplane.symm
  _=0:=by rw[ha,map_mul];simp[onPlane]
lemma surface_cut_degrees{f g:Poly4}(hf:Irreducible f)
  (hplane:onPlane f=f)(hg:g∉surface f){x y:Class4}
  (hx:Chamber4 x.1)(hy:Chamber4 y.1)
  (hfx:HasCap4 f x)(hgy:HasCap4 g y)
  (T:Finset (Ideal Poly4))
  (hT:∀C∈T,(surface f⊔Ideal.span {g}).IsMinimalPrime C)
  (v:Class4)(hv:Chamber4 v.1):
  ∑C∈T,curveDeg4 C v≤(I4 x y nae9 v:ℚ):=by
 let P:=surface f
 have hP:=surface_prime hf hplane
 have hmin:=surface_min hf hplane
 have hir:Irreducible (MvPolynomial.X 2:Poly4):=prime_X.irreducible
 have hn:=surface_proper hf.ne_zero hplane
 obtain⟨hd,hnd⟩:=minimalPrime_pair_dim2 hir hn hmin
 let cs:Fin 4→ Class4:= ![v,y,unitClass4,unitClass4]
 have hcov:CoversCoords4 cs:=coversCoords4_of_unit (i:=2) (by simp[cs,leClass4,leCap4])
 have hc:∀i,Chamber4 (cs i).1:=fun i=>by
  fin_cases i<;>first | exact hv | exact hy | exact chamber4_unit
 have hdiv:=naX1 hcov P {0} 1 hP (by decide) (by simpa using hd)
  g (by simpa[cs] using hgy) hg T id (fun _=>1) (Set.injOn_id _)
  (fun C hC=>⟨hT C hC,one_le_lengthAt4 (hT C hC)⟩)
 have hsum: ∑C∈T,((1:ℕ):ℚ)*mixedDeg4 cs C {0}= ∑C∈T,curveDeg4 C v:=by
  refine Finset.sum_congr rfl fun C hC=> ?_
  rw[Nat.cast_one,one_mul]
  have hdim:=(minimalPrime_surfCut_dim1 hP hd hnd hg (hT C hC)).1
  exact naX7 hdim hc
   (by simp[cs,leClass4,leCap4,addClass4,addCap4,unitClass4,unitCap4])
 dsimp only[id] at hdiv
 rw[hsum,show insert (1:Fin 4) ({0}:Finset (Fin 4))={0,1} by decide] at hdiv
 have hb:=sum_surfs_mixedDeg4_le_I4 naI8 hx hv hy hir hn naQ5 hfx
  {P} (fun S hS=>by rw[Finset.mem_singleton.mp hS];exact hmin)
 rw[Finset.sum_singleton,naT5,na3U,na3T] at hb
 exact hdiv.trans hb
lemma coordinate_free{C:Ideal Poly4}(hC:C.IsPrime)
  {a b:Fin 4→BaseField}(ha:C≤pointKer4 a)(hb:C≤pointKer4 b)
  {i:Fin 4}(hab:a i≠b i):
  ∀f:Polynomial BaseField,f≠0→ Polynomial.aeval (MvPolynomial.X i) f∉C:=by
 intro f
 induction hdeg:f.natDegree using Nat.strong_induction_on generalizing f with
 | ind n ih=>
  intro hf h
  have hev:f.eval (a i)=0:=by
   have h0:=RingHom.mem_ker.mp (ha h)
   have he:MvPolynomial.eval a (Polynomial.aeval (MvPolynomial.X i) f)=f.eval (a i):=by
    clear hdeg ih hf h h0 n
    induction f using Polynomial.induction_on' with
    | add p q hp hq=>simp[map_add,hp,hq]
    | monomial n r=>simp[Polynomial.eval_monomial]
   rwa[he] at h0
  obtain⟨g,hg⟩:=Polynomial.dvd_iff_isRoot.mpr hev
  rw[hg,map_mul] at h
  rcases hC.mem_or_mem h with h1|h2
  · have hb0:=RingHom.mem_ker.mp (hb h1)
    simp only[map_sub,Polynomial.aeval_X,Polynomial.aeval_C,MvPolynomial.algebraMap_eq,
     MvPolynomial.eval_X,MvPolynomial.eval_C,sub_eq_zero] at hb0
    exact hab hb0.symm
  · have hg0:g≠0:=fun he=>hf (by rw[hg,he,mul_zero])
    have hd:=Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (a i)) hg0
    rw[←hg,Polynomial.natDegree_X_sub_C] at hd
    exact ih g.natDegree (by omega) g rfl hg0 h2
theorem selZ_inj(keep:Keep)(M:Model){Γ:Finset K}(F:Family M Γ):
  Function.Injective fun γ=>selectedJet keep M F γ 3:=by
 intro a b he
 have hm:M.label a=M.label b:=by
  apply(algebraMap K L).injective
  apply Polynomial.C_injective
  exact IsFractionRing.injective (Polynomial L) BaseField he
 exact sub_left_inj.mp hm
lemma selY_inj(keep:Keep)(M:Model){Γ:Finset K}(F:Family M Γ):
  Set.InjOn (fun γ=>selectedJet keep M F γ 0) (Γ:Set K):=by
 intro a ha b hb he
 apply F.distinct ha hb
 have hL:liftPoly (F.scalar a)=liftPoly (F.scalar b):=
  IsFractionRing.injective (Polynomial L) BaseField he
 exact Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL
def charge(x y:Class4)(l:Cap4)(R:ℕ):ℤ:=
 10000*I4 x y nae9 nae9+10000*I4 x y nae9 UClass4 +
 (R:ℤ)*I4 x y nae9 (l,0)
theorem curve_count(keep:Keep)(hk₂:keep.second=false)(M:Model){Γ:Finset K}
  (F:Family M Γ)(hlo:0≤M.overhead)(hhi:M.overhead≤5433)
  {f g:Poly4}(hf:Irreducible f)(hp:onPlane f=f)(hg:onPlane g=g)(hnd:¬f∣g)
  {x y:Class4}(hx:Chamber4 x.1)(hy:Chamber4 y.1)
  (hfx:HasCap4 f x)(hgy:HasCap4 g y)
  {l:Cap4}(hkeep:Admissible keep l)(hch:Chamber4 l)(hpos:1≤l.1)
  {R:ℕ}(heps:1000*lamMode1 178363 (131071+M.overhead.toNat) l<129*p7000)
  (hk:Kcost1 178363 (131071+M.overhead.toNat) l≤R)
  (h1:x.1.1+y.1.1≤l.1+2)
  (h2:x.1.2.1+y.1.2.1≤l.2.1+1)
  (h3:x.1.2.2.1+y.1.2.2.1=0)
  (h4:x.1.2.2.2+y.1.2.2.2≤l.2.2.2+1)
  (hU:I4 x y nae9 UClass4<(p7000:ℤ))
  {Δ:Finset K}(hs:Δ⊆Γ)
  (hvf:∀γ∈Δ,eval (selectedJet keep M F γ) f=0)
  (hvg:∀γ∈Δ,eval (selectedJet keep M F γ) g=0):
  10000*(Δ.card:ℤ)≤charge x y l R:=by
 have hP:=surface_prime hf hp
 have hir:Irreducible (MvPolynomial.X 2:Poly4):=prime_X.irreducible
 have hgP:g∉surface f:=by rw[surface_mem hp,hg];exact hnd
 obtain⟨hdim,hndim⟩:=minimalPrime_pair_dim2 hir (surface_proper hf.ne_zero hp) (surface_min hf hp)
 let J:=surface f⊔Ideal.span {g}
 let Q (γ:K):=selectedJet keep M F γ
 let pts (C:Ideal Poly4):=Δ.filter fun γ=>C≤pointKer4 (Q γ)
 let T:=J.minimalPrimesFinset.filter fun C=>(pts C).Nonempty
 have hmin:∀C∈T,J.IsMinimalPrime C:=fun C hC=>
  Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
 have hall:Δ⊆T.biUnion pts:=by
  intro γ hγ
  have he:J≤pointKer4 (Q γ):=by
   refine sup_le ?_ (by rw[Ideal.span_singleton_le_iff_mem];exact RingHom.mem_ker.mpr (hvg γ hγ))
   rw[surface,Ideal.span_le]
   rintro P (rfl|rfl)
   · apply RingHom.mem_ker.mpr
     rw[MvPolynomial.eval_X]
     simp[Q,selectedJet,hk₂]
   · exact RingHom.mem_ker.mpr (hvf γ hγ)
  have:(pointKer4 (Q γ)).IsPrime:=RingHom.ker_isPrime _
  obtain⟨C,hm,hle⟩:=Ideal.exists_minimalPrimes_le he
  have hγC:γ∈pts C:=Finset.mem_filter.mpr ⟨hγ,hle⟩
  exact Finset.mem_biUnion.mpr ⟨C,Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hm,γ,hγC⟩,hγC⟩
 have hdv:=surface_cut_degrees hf hp hgP hx hy hfx hgy T hmin
 let k:=131071+M.overhead.toNat
 have hone:∀C∈T,
   10000*((pts C).card:ℚ)≤10000*curveDeg4 C nae9+10000*curveDeg4 C UClass4 +
    (R:ℚ)*curveDeg4 C (l,0):=by
  intro C hC
  have hc:=hmin C hC
  obtain⟨hc1,hc0⟩:=minimalPrime_surfCut_dim1 hP hdim hndim hgP hc
  have hnonneg (v:Class4):0≤curveDeg4 C v:=
   mixedDeg4_nonneg _ C {0} (by simpa using hc1)
  have hJ:=hnonneg nae9
  have hV:=hnonneg UClass4
  have hL:=hnonneg (l,0)
  have hRL:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) R) hL
  by_cases hsingle:(pts C).card≤1
  · have hb:((pts C).card:ℚ)≤1:=by exact_mod_cast hsingle
    obtain⟨γ,hγ⟩:=(Finset.mem_filter.mp hC).2
    have ha:C≤pointKer4 (Q γ):=(Finset.mem_filter.mp hγ).2
    by_cases hx3:MvPolynomial.X 3-MvPolynomial.C (Q γ 3)∈C
    · linarith [na0X hc.isPrime hc1 hc0 ha hx3]
    · linarith [one_le_curveDeg4_U_of_domZ hc.isPrime hc1 ha hx3]
  obtain⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp (lt_of_not_ge hsingle)
  have hxa:C≤pointKer4 (Q a):=(Finset.mem_filter.mp ha).2
  have hxb:C≤pointKer4 (Q b):=(Finset.mem_filter.mp hb).2
  have hsub:pts C⊆Γ:=(Finset.filter_subset _ _).trans hs
  have hz:=coordinate_free hc.isPrime hxa hxb
   (show Q a 3≠Q b 3 from fun h=>hab (selZ_inj keep M F h))
  have hy0:=coordinate_free hc.isPrime hxa hxb
   (show Q a 0≠Q b 0 from fun h=>hab (selY_inj keep M F (hsub ha) (hsub hb) h))
  have hdeg:curveDeg4 C UClass4<(p7000:ℚ):=by
   have h:=surface_cut_degrees hf hp hgP hx hy hfx hgy {C}
    (fun t ht=>(Finset.mem_singleton.mp ht).symm ▸ hc) UClass4 chamber4_U
   rw[Finset.sum_singleton] at h
   exact h.trans_lt (by exact_mod_cast hU)
  have he:J=Ideal.span {MvPolynomial.X 2,f,g}:=by
   unfold J surface;rw[Ideal.span_insert,Ideal.span_insert,Ideal.span_insert]
   ac_rfl
  rw[he] at hc
  have hi:=isolatedCurve22J_of_minimalPrime (k:=0) (L0:=l)
   hch hpos (by
    change 1000*(0*(l.1-l.2.1)+235368+0*l.2.1)<274861129857
    simp) hc.isPrime hc1 hz hy0 hdeg
   naI8 hx hy
   (by change 1+_+_≤l.1+3;omega)
   (by change 1+_+_≤l.2.1+2;omega)
   (by change 1+_+_≤l.2.2.1+1;omega)
   (by change 2+_+_≤l.2.2.2+3;omega)
   naQ5 hfx hgy hc
  have hi':=selected_jet keep M F hlo hhi l C hkeep (retune (T':=178363) (k':=131071+M.overhead.toNat) hi heps)
   (pts C) hsub (fun γ hγ f hf=>by
    have h0:C≤pointKer4 (Q γ):=(Finset.mem_filter.mp hγ).2
    exact RingHom.mem_ker.mp (h0 hf))
  rw[na10 hc1 hch] at hi'
  push_cast at hi'
  have hkk:(Kcost1 178363 k l:ℚ)≤(R:ℚ):=by exact_mod_cast hk
  have hll:=mul_le_mul_of_nonneg_right hkk hL
  unfold k at hll
  linarith
 have hb:(Δ.card:ℚ)≤ ∑C∈T,((pts C).card:ℚ):=by
  exact_mod_cast (Finset.card_le_card hall).trans (Finset.card_biUnion_le)
 have ht:=Finset.sum_le_sum hone
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at ht
 have hc:10000*(Δ.card:ℚ)≤(charge x y l R:ℚ):=by
  unfold charge
  push_cast
  linarith [hdv nae9 naI8,hdv UClass4 chamber4_U,mul_le_mul_of_nonneg_left (hdv (l,0) hch) (Nat.cast_nonneg (α:=ℚ) R)]
 exact_mod_cast hc
end
end Quartz71.Curve
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzScalar -/
noncomputable section
namespace Quartz71
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
section
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open Koala7014.Bezout4Cap
open Bezoutian3Cap7000 (baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
namespace Curve
variable{d e l R:ℕ}{P:Poly4}
theorem value_class(h₁:P.degreeOf 1=0)(h₂:P.degreeOf 2=0)
  (hd:P.degreeOf 0≤d)(he:P.degreeOf 3≤e):
  HasCap4 P ((d,0,0,0),e):=by
 intro m hm
 have h0:=(le_degreeOf_of_mem_support 0 hm).trans hd
 have h1:=(le_degreeOf_of_mem_support 1 hm).trans h₁.le
 have h2:=(le_degreeOf_of_mem_support 2 hm).trans h₂.le
 have h3:=(le_degreeOf_of_mem_support 3 hm).trans he
 exact⟨h3,h2,by omega,by omega,by change m 0+m 1+m 2≤d;omega⟩
theorem value_proper(hp:P≠0)(h₁:P.degreeOf 1=0):¬ MvPolynomial.X 1∣P:=by
 rintro ⟨f,hf⟩
 have hn:f≠0:=fun h=>hp (hf.trans (by rw[h,mul_zero]))
 rw[hf,degreeOf_mul_eq (X_ne_zero _) hn,degreeOf_X] at h₁
 simp at h₁
theorem value_charge(d e l R:ℕ):
  charge (ray2,0) ((d,0,0,0),e) (l,0,0,0) R =
   10000*(d:ℤ)+10000*(e:ℤ)+(R:ℤ)*l*e:=by
 simp[charge,I4,M4,M4Z,cap4Z,ray2,nae9,UClass4]
 ring
theorem value_plane(M:Model)(G:Family M t)(hlo:0≤M.overhead)
  (hhi:M.overhead≤5433)(hΓ:Γ⊆t)(hp:P≠0)
  (h₁:P.degreeOf 1=0)(h₂:P.degreeOf 2=0)(hd:P.degreeOf 0≤d)
  (he:P.degreeOf 3≤e)(hp0:1≤l)(hl:d≤l+1)(hdp:d<p7000)
  (heps:1000*lamMode1 178363 (131071+M.overhead.toNat) (l,0,0,0)<129*p7000)
  (hk:Kcost1 178363 (131071+M.overhead.toNat) (l,0,0,0)≤R)
  (hv:∀z∈Γ,eval (selectedJet value M G z) P=0):
  10000*Γ.card≤10000*d+10000*e+R*l*e:=by
 have hir:Irreducible (MvPolynomial.X 1:Poly4):=prime_X.irreducible
 have hy:Chamber4 (((d,0,0,0),e):Class4).1:=by simp[Chamber4]
 have hfix:onPlane (MvPolynomial.X 1)=MvPolynomial.X 1:=by simp[onPlane]
 have hkeep:Admissible value (l,0,0,0):=⟨Or.inr rfl,Or.inr rfl⟩
 have hu:I4 (ray2,0) ((d,0,0,0),e) nae9 UClass4<(p7000:ℤ):=by
  simpa[I4,M4,M4Z,cap4Z,ray2,nae9,UClass4] using hdp
 have hx:Chamber4 ((ray2,0):Class4).1:=na1X
 have hv':∀z∈Γ,eval (selectedJet value M G z) (MvPolynomial.X 1)=0:=by
  intro z _
  rw[eval_X]
  rfl
 have h:=curve_count value rfl M G hlo hhi hir hfix (onPlane_fixed h₂)
  (value_proper hp h₁) hx hy na0j (value_class h₁ h₂ hd he) hkeep
  (by simp[Chamber4]) hp0 heps hk (by change 1+d≤l+2;omega)
  (by change 1+0≤0+1;decide) (by change 0+0=0;decide) (by change 1+0≤0+1;decide) hu hΓ hv' hv
 rw[value_charge] at h
 exact_mod_cast h
end Curve
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
/- QuartzLinear -/
section
open Finset Polynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
section Transfer
open Matrix
variable{R E D ι:Type*} [CommRing R][Field E][Field D][Fintype ι][DecidableEq ι]
theorem specialize_kernel{j:R →+* E}(hj:Function.Injective j)(ρ:R →+* D)
  (A:Matrix ι ι R){v:ι→E}(hne:v≠0)(hv:(A.map j) *ᵥ v=0):
  ∃w≠0,(A.map ρ) *ᵥ w=0:=by
 have hd:=Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hne,hv⟩
 apply Matrix.exists_mulVec_eq_zero_iff.mpr
 have hz:=hj (((j.map_det A).trans hd).trans (map_zero j).symm)
 exact(ρ.map_det A).symm.trans (by rw[hz,map_zero])
end Transfer
section Linear
variable{k:ℕ}
private abbrev Grid(k:ℕ):=Fin k ⊕ Fin k
private def rows{R:Type*} [CommRing R](s y:Grid k→R):
  Matrix (Grid k) (Grid k) R:=
 Matrix.of fun i=>Sum.elim
  (fun j:Fin k=>y i*s i^j.val)
  (fun j:Fin k=>s i^j.val)
private theorem rows_map{R E:Type*} [CommRing R][CommRing E]
  (s y:Grid k→R)(j:R →+* E):
  (rows s y).map j=rows (j ∘ s) (j ∘ y):=by
 ext i b
 cases b<;>simp only[Matrix.map_apply,rows,Matrix.of_apply,Sum.elim_inl,
  Sum.elim_inr,Function.comp_apply,map_mul,map_pow]
private theorem rows_mul{R:Type*} [CommRing R](s y v:Grid k→R)(i:Grid k):
  (rows s y).mulVec v i =
   y i*(∑j:Fin k,s i^j.val*v (.inl j)) +
    ∑j:Fin k,s i^j.val*v (.inr j):=by
 rw[Matrix.mulVec_apply,dotProduct,Fintype.sum_sum_type,mul_sum]
 simp only[Matrix.row,rows,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,mul_assoc]
private theorem rows_injective{E:Type*} [Field E]{s y v:Grid k→E}{d:E}
  (hl:Function.Injective (fun j:Fin k=>s (.inl j)))
  (hr:Function.Injective (fun j:Fin k=>s (.inr j)))
  (he:∀j,y (.inl j)=d)(hne:∀j,y (.inr j)≠d)
  (hv:(rows s y).mulVec v=0):v=0:=by
 have ha:(fun j:Fin k=>d*v (.inl j)+v (.inr j))=0:=by
  apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hl
  intro i
  have h:=congrFun hv (.inl i)
  rw[rows_mul,he,mul_sum] at h
  simp only[mul_add,sum_add_distrib]
  simpa only[Pi.zero_apply,mul_left_comm d] using h
 have hb:(fun j:Fin k=>v (.inl j))=0:=by
  apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hr
  intro i
  have h:=congrFun hv (.inr i)
  rw[rows_mul,Pi.zero_apply] at h
  have hc: ∑j:Fin k,s (.inr i)^j.val*(d*v (.inl j)+v (.inr j))=0:=by
   simp only[show ∀j:Fin k,d*v (.inl j)+v (.inr j)=0 from fun j=>congrFun ha j,
    mul_zero,sum_const_zero]
  simp only[mul_add,sum_add_distrib,←mul_left_comm d,←mul_sum] at hc
  apply(mul_eq_zero.mp (show(y (.inr i)-d) *
    (∑j:Fin k,s (.inr i)^j.val*v (.inl j))=0 by
   rw[sub_mul]
   exact sub_eq_zero.mpr (add_right_cancel (h.trans hc.symm)))).resolve_left
  exact sub_ne_zero.mpr (hne i)
 ext j
 cases j with
 | inl j=>exact congrFun hb j
 | inr j=>
  have h:d*v (.inl j)+v (.inr j)=0:=congrFun ha j
  simpa only[show v (.inl j)=0 from congrFun hb j,mul_zero,zero_add,Pi.zero_apply] using h
private theorem rows_kernel{E:Type*} [Field E]{s y:Grid k→E}
  {P Q:Polynomial E}(hp:P.natDegree<k)(hq:Q.natDegree<k)
  (hn:P≠0∨Q≠0)
  (hv:∀j,y j*P.eval (s j)+Q.eval (s j)=0):
  ∃v≠0,(rows s y).mulVec v=0:=by
 let v:Grid k→E:=Sum.elim (fun j=>P.coeff j.val) (fun j=>Q.coeff j.val)
 refine⟨v,?_,?_⟩
 · intro h
   rcases hn with hn|hn
   · exact leadingCoeff_ne_zero.mpr hn (congrFun h (.inl ⟨_,hp⟩))
   · exact leadingCoeff_ne_zero.mpr hn (congrFun h (.inr ⟨_,hq⟩))
 · funext i
   rw[rows_mul,Pi.zero_apply]
   have h:=hv i
   rw[eval_eq_sum_range' hp,eval_eq_sum_range' hq,←Fin.sum_univ_eq_sum_range,
    ←Fin.sum_univ_eq_sum_range] at h
   simpa only[v,Sum.elim_inl,Sum.elim_inr,mul_comm ((s i)^_)] using h
private theorem choose_distinct{Γ:Finset K}(h:k≤Γ.card):
  ∃f:Fin k→K,Function.Injective f∧ ∀i,f i∈Γ:=by
 obtain⟨f⟩:=Function.Embedding.nonempty_of_card_le
  (show Fintype.card (Fin k)≤Fintype.card Γ by simpa using h)
 exact⟨fun i=>(f i).val,Subtype.val_injective.comp f.injective,fun i=>(f i).property⟩
theorem linear_split{e:ℕ}{P Q:Polynomial XField}
  (hP:P.natDegree≤e)(hQ:Q.natDegree≤e)(hn:P≠0∨Q≠0)
  (hv:∀z∈Γ,physical (g z)*P.eval (seed z)+Q.eval (seed z)=0):
  SplitAt r g Γ e:=by
 intro i
 by_contra! hbad
 obtain⟨l,hl,hleft⟩:=choose_distinct (k:=e+1) hbad.1
 obtain⟨m,hm,hright⟩:=choose_distinct (k:=e+1) hbad.2
 let z:Grid (e+1)→K:=Sum.elim l m
 have hz (j):z j∈Γ:=by
  cases j with
  | inl j=>exact(mem_filter.mp (hleft j)).1
  | inr j=>exact(mem_filter.mp (hright j)).1
 let s (j):=C (algebraMap K L (z j))
 let y (j):=liftPoly (g (z j))
 let ρ:=evalRingHom (algebraMap K L (P1.node i))
 let ι:=algebraMap (Polynomial L) XField
 have hs:ι ∘ s=seed ∘ z:=by
  funext j
  exact RatFunc.algebraMap_C _
 obtain⟨v,hv₀,hv₁⟩:=rows_kernel (s:=seed ∘ z) (y:=ι ∘ y)
  (Nat.lt_succ_iff.mpr hP) (Nat.lt_succ_iff.mpr hQ) hn (fun j=>hv (z j) (hz j))
 rw[←hs,←rows_map] at hv₁
 obtain⟨u,hu₀,hu₁⟩:=specialize_kernel (RatFunc.algebraMap_injective L) ρ (rows s y) hv₀ hv₁
 rw[rows_map] at hu₁
 have hse (j):(ρ ∘ s) j=algebraMap K L (z j):=eval_C
 have hye (j):(ρ ∘ y) j=algebraMap K L ((g (z j)).eval (P1.node i)):=
  eval_map_apply _ _
 refine hu₀ (rows_injective (d:=algebraMap K L (r i)) ?_ ?_ ?_ ?_ hu₁)
 · intro x y h
   simp only[hse] at h
   exact hl ((algebraMap K L).injective h)
 · intro x y h
   simp only[hse] at h
   exact hm ((algebraMap K L).injective h)
 · intro j
   rw[hye]
   exact congrArg (algebraMap K L) (mem_filter.mp (hleft j)).2
 · intro j h
   rw[hye] at h
   exact(mem_filter.mp (hright j)).2 ((algebraMap K L).injective h)
theorem Input.linear_value(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {e:ℕ}(he:1≤e){P Q:Polynomial XField}
  (hP:P.natDegree≤e)(hQ:Q.natDegree≤e)(hn:P≠0∨Q≠0)
  (hv:∀z∈Γ,physical (g z)*P.eval (seed z)+Q.eval (seed z)=0):
  Γ.card<7*e:=
 h.lt_seven hΓ he (linear_split hP hQ hn hv)
end Linear
end
/- QuartzSlices -/
section
open MvPolynomial Finset
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{H:Law}{d:Fin 4 →₀ ℕ}{i j:ℕ}
theorem seed_frob(z:K):seed (σ z)=seed z^p:=by
 change seed (z^p)=seed z^p
 simp only[seed,map_pow]
def tag(d:Fin 4 →₀ ℕ):ℕ:=d 2+p*d 3
def seedDegree(H:Law):ℕ:=degreeOf 2 H+p*degreeOf 3 H
def sliceSupport(H:Law)(i j:ℕ):=
 H.support.filter fun d=>d 0=i∧d 1=j
def slice(H:Law)(i j:ℕ):Polynomial XField:=
 ∑d∈sliceSupport H i j,Polynomial.monomial (tag d) (H.coeff d)
theorem slice_degree(H:Law)(i j:ℕ):(slice H i j).natDegree≤ seedDegree H:=by
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd=> ?_
 have hs:d∈H.support:=(mem_filter.mp hd).1
 exact(Polynomial.natDegree_monomial_le _).trans
  (Nat.add_le_add (le_degreeOf_of_mem_support 2 hs)
   (Nat.mul_le_mul_left _ (le_degreeOf_of_mem_support 3 hs)))
theorem tag_inj(h:degreeOf 2 H<p):Set.InjOn tag (sliceSupport H i j):=by
 intro u hu v hv he
 obtain⟨hu,hu₀,hu₁⟩:=mem_filter.mp hu
 obtain⟨hv,hv₀,hv₁⟩:=mem_filter.mp hv
 have hu₂:=(le_degreeOf_of_mem_support 2 hu).trans_lt h
 have hv₂:=(le_degreeOf_of_mem_support 2 hv).trans_lt h
 unfold tag at he
 unfold Soft.Twist.p at hu₂ hv₂ he
 ext k
 fin_cases k
 · exact hu₀.trans hv₀.symm
 · exact hu₁.trans hv₁.symm
 · change u 2=v 2
   omega
 · change u 3=v 3
   omega
theorem slice_coeff(h:degreeOf 2 H<p)(hd:d∈sliceSupport H i j):
  (slice H i j).coeff (tag d)=H.coeff d:=by
 rw[slice,Polynomial.finsetSum_coeff,sum_eq_single_of_mem d hd,Polynomial.coeff_monomial_same]
 intro u hu hne
 exact Polynomial.coeff_monomial_of_ne _ (fun he=>hne (tag_inj h hd hu he).symm)
theorem slice_ne(h:degreeOf 2 H<p)(hd:d∈H.support):
  slice H (d 0) (d 1)≠0:=by
 have hc:=slice_coeff (i:=d 0) (j:=d 1) h (mem_filter.mpr ⟨hd,rfl,rfl⟩)
 intro hz
 rw[hz,Polynomial.coeff_zero] at hc
 exact(mem_support_iff.mp hd) hc.symm
theorem slice_zero_bound(h:degreeOf 2 H<p)(hd:d∈H.support)
  (hv:∀z∈Γ,(slice H (d 0) (d 1)).eval (seed z)=0):
  Γ.card≤ seedDegree H:=
 (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (slice_ne h hd)
  seed_injective.injOn hv).trans (slice_degree ..)
def jetIndex(d:Fin 4 →₀ ℕ):=(d 0,d 1)
theorem eval_slices(S:Finset (ℕ×ℕ))(hs:∀d∈H.support,jetIndex d∈S)
  (u v:XField)(z:K):
  eval ![u,v,seed z,seed (σ z)] H =
   ∑k∈S,u^k.1*v^k.2*(slice H k.1 k.2).eval (seed z):=by
 rw[eval_eq',←sum_fiberwise_of_maps_to hs]
 refine sum_congr rfl fun k _=> ?_
 rw[slice,Polynomial.eval_finsetSum,mul_sum]
 have he:(H.support.filter fun d=>jetIndex d=k)=sliceSupport H k.1 k.2:=by
  cases k
  ext d
  simp only[mem_filter,sliceSupport,jetIndex,Prod.mk.injEq]
 rw[he]
 refine sum_congr rfl fun d hd=> ?_
 obtain⟨_,hd₀,hd₁⟩:=mem_filter.mp hd
 rw[Polynomial.eval_monomial,Fin.prod_univ_four,hd₀,hd₁]
 change H.coeff d*(u^k.1*v^k.2*seed z^d 2*seed (σ z)^d 3)=_
 rw[seed_frob,tag,pow_add,pow_mul]
 ac_rfl
theorem eval_linear_slices(hu:degreeOf 0 H≤1)(hv:degreeOf 1 H=0)
  (g:Decoders)(z:K):
  eval (point g z) H =
   physical (g z)*(slice H 1 0).eval (seed z)+(slice H 0 0).eval (seed z):=by
 have hs:∀d∈H.support,jetIndex d∈({(1,0),(0,0)}:Finset (ℕ×ℕ)):=by
  intro d hd
  have h₀:=(le_degreeOf_of_mem_support 0 hd).trans hu
  have h₁:=(le_degreeOf_of_mem_support 1 hd).trans hv.le
  simp only[jetIndex,mem_insert,mem_singleton,Prod.mk.injEq]
  omega
 rw[point,eval_slices _ hs]
 simp
theorem Input.linear_law(h:Input r g t B V F a w)(hΓ:Γ⊆t)(hn:H≠0)
  (hu:degreeOf 0 H≤1)(hv:degreeOf 1 H=0)(hm:degreeOf 2 H<p)
  (he:1≤ seedDegree H)(hh:Counts g Γ H):
  Γ.card<7*seedDegree H:=by
 refine h.linear_value hΓ he (slice_degree H 1 0) (slice_degree H 0 0) ?_ ?_
 · obtain⟨d,hd⟩:=support_nonempty.mpr hn
   have h₀:=(le_degreeOf_of_mem_support 0 hd).trans hu
   have h₁:=(le_degreeOf_of_mem_support 1 hd).trans hv.le
   have hc:=slice_ne hm hd
   rw[show d 1=0 by omega] at hc
   rcases show d 0=1∨d 0=0 by omega with h₀|h₀
   · exact .inl (h₀ ▸ hc)
   · exact .inr (h₀ ▸ hc)
 · intro z hz
   rw[←eval_linear_slices hu hv]
   exact hh z hz
end
end
end Quartz71
end
/- QuartzValue -/
noncomputable section
namespace Quartz71
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Bezoutian3Cap7000 (baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
namespace Curve
def toBase:Law →+* Poly4:=MvPolynomial.map baseFieldEquivRatFunc.symm.toRingHom
def scalarPoint(g:Decoders)(z:K):Fin 4→XField:= ![physical (g z),0,0,seed z]
theorem toBase_support(H:Law):(toBase H).support=H.support:=
 support_map_of_injective _ baseFieldEquivRatFunc.symm.toRingHom.injective
theorem toBase_ne{H:Law}(h:H≠0):toBase H≠0:=by
 rw[←support_nonempty,toBase_support]
 exact support_nonempty.mpr h
theorem toBase_degree(H:Law)(i:Fin 4):degreeOf i (toBase H)=degreeOf i H:=by
 rw[degreeOf_eq_sup,degreeOf_eq_sup,toBase_support]
theorem toBase_point(g:Decoders)(z:K):
  baseFieldEquivRatFunc.symm.toRingHom ∘ scalarPoint g z=point4 value g z:=by
 funext i
 apply baseFieldEquivRatFunc.injective
 change baseFieldEquivRatFunc (baseFieldEquivRatFunc.symm _)=_
 rw[AlgEquiv.apply_symm_apply]
 fin_cases i
 · exact(baseFieldEquivRatFunc_algebraMap _).symm
 · exact(map_zero baseFieldEquivRatFunc).symm
 · exact(map_zero baseFieldEquivRatFunc).symm
 · change seed z=baseFieldEquivRatFunc
    (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L z)))
   rw[baseFieldEquivRatFunc_algebraMap,RatFunc.algebraMap_C]
   rfl
theorem toBase_eval(h:Input r g t B V F a w)(H:Law)(z:K)
  (hv:eval (scalarPoint g z) H=0):
  eval (selectedJet value _ (fromInput h) z) (toBase H)=0:=by
 rw[fromInput_jet,←toBase_point,toBase,←map_eval,hv,map_zero]
end Curve
open Quartz71.Curve
variable{H:Law}{d e l R:ℕ}
theorem Input.scalar_cost(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hp:H≠0)(h₁:H.degreeOf 1=0)(h₂:H.degreeOf 2=0)
  (hd:H.degreeOf 0≤d)(he:H.degreeOf 3≤e)(hp0:1≤l)
  (hl:d≤l+1)(hdp:d<p7000)
  (heps:1000*lamMode1 178363 (131071+(B.natDegree-a)) (l,0,0,0)<129*p7000)
  (hk:Kcost1 178363 (131071+(B.natDegree-a)) (l,0,0,0)≤R)
  (hv:∀z∈Γ,eval (scalarPoint g z) H=0):
  10000*Γ.card≤10000*d+10000*e+R*l*e:=by
 have ht:(model r (B.natDegree-a)).overhead≤5433:=by
  have:=h.upper
  simp only[model]
  omega
 have h₁':=(toBase_degree H 1).trans h₁
 have h₂':=(toBase_degree H 2).trans h₂
 have hd':=(toBase_degree H 0).le.trans hd
 have he':=(toBase_degree H 3).le.trans he
 have hm:(model r (B.natDegree-a)).overhead.toNat=B.natDegree-a:=by simp[model]
 exact value_plane _ (fromInput h) (by simp[model]) ht hΓ (toBase_ne hp)
  h₁' h₂' hd' he' hp0 hl hdp (by rw[hm];exact heps) (by rw[hm];exact hk)
  (fun z hz=>toBase_eval h H z (hv z hz))
theorem Input.scalar_small(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hp:H≠0)(h₁:H.degreeOf 1=0)(h₂:H.degreeOf 2=0)
  (hd:H.degreeOf 0≤d)(he:H.degreeOf 3≤e)(hlo:2≤d)(hhi:d≤448)
  (hv:∀z∈Γ,eval (scalarPoint g z) H=0):
  10000*Γ.card≤10000*d+10000*e+89000*(d-1)*e:=by
 have hb:=h.upper
 obtain⟨heps,hk⟩:=value_cost (d:=d-1) (k:=131071+(B.natDegree-a))
  (by omega) (by omega)
 exact h.scalar_cost hΓ hp h₁ h₂ hd he (by omega) (by omega) (hhi.trans_lt (by decide))
  heps hk hv
end Quartz71
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCompress -/
noncomputable section
namespace Quartz71
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
section
abbrev Exp4:=Fin 4 →₀ ℕ
def reindex(H:Law)(S:Finset Exp4)(f:Exp4→Exp4):Law:=
 ∑d∈S,monomial (f d) (H.coeff d)
variable{H:Law}{S:Finset Exp4}{f:Exp4→Exp4}{d:Exp4}{i:Fin 4}{k:ℕ}
theorem reindex_coeff(hf:Set.InjOn f S)(hd:d∈S):
  (reindex H S f).coeff (f d)=H.coeff d:=by
 rw[reindex,coeff_sum,sum_eq_single_of_mem d hd,coeff_monomial,ite_eq_left rfl]
 intro u hu hne
 rw[coeff_monomial,ite_eq_right (fun he=>hne (hf hu hd he))]
theorem reindex_ne(hf:Set.InjOn f S)(hd:d∈S)(hh:d∈H.support):
  reindex H S f≠0:=by
 have hc:=reindex_coeff (H:=H) hf hd
 intro hz
 simp only[hz,AddMonoidAlgebra.coeff_zero] at hc
 exact(mem_support_iff.mp hh) hc.symm
theorem reindex_degree(hc:∀d∈S,f d i≤k):degreeOf i (reindex H S f)≤k:=by
 rw[degreeOf_eq_sup]
 apply Finset.sup_le_iff.mpr
 intro u hu
 unfold reindex at hu
 obtain⟨d,hd,he⟩:=mem_biUnion.mp (support_sum hu)
 rw[support_monomial] at he
 split at he
 · exact(notMem_empty _ he).elim
 · rw[mem_singleton] at he
   exact he ▸ hc d hd
theorem reindex_eval(H:Law)(S:Finset Exp4)(f:Exp4→Exp4)(P:Fin 4→XField):
  eval P (reindex H S f) =
   ∑d∈S,H.coeff d*(P 0^f d 0*P 1^f d 1*P 2^f d 2*P 3^f d 3):=by
 rw[reindex,map_sum]
 refine sum_congr rfl fun d _=> ?_
 rw[eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_four]
def packExp(d:Exp4):Exp4:=
 Finsupp.single 0 (d 0)+Finsupp.single 1 (d 1)+Finsupp.single 3 (tag d)
@[simp] theorem packExp0 (d:Exp4):packExp d 0=d 0:=by simp[packExp]
@[simp] theorem packExp1 (d:Exp4):packExp d 1=d 1:=by simp[packExp]
@[simp] theorem packExp2 (d:Exp4):packExp d 2=0:=by simp[packExp]
@[simp] theorem packExp3 (d:Exp4):packExp d 3=tag d:=by simp[packExp]
def pack(H:Law):Law:=reindex H H.support packExp
theorem pack_ne(hm:degreeOf 2 H<p)(hn:H≠0):pack H≠0:=by
 obtain⟨d,hd⟩:=support_nonempty.mpr hn
 refine reindex_ne ?_ hd hd
 intro u hu v hv he
 have hs (j:Fin 4):=DFunLike.congr_fun he j
 have h₀:=hs 0
 have h₁:=hs 1
 have h₃:=hs 3
 simp only[packExp0,packExp1,packExp3] at h₀ h₁ h₃
 exact tag_inj (i:=v 0) (j:=v 1) hm (mem_filter.mpr ⟨hu,h₀,h₁⟩)
  (mem_filter.mpr ⟨hv,rfl,rfl⟩) h₃
theorem pack_degree0(H:Law):degreeOf 0 (pack H)≤degreeOf 0 H:=by
 refine reindex_degree fun d hd=> ?_
 rw[packExp0]
 exact le_degreeOf_of_mem_support 0 hd
theorem pack_degree1(H:Law):degreeOf 1 (pack H)≤degreeOf 1 H:=by
 refine reindex_degree fun d hd=> ?_
 rw[packExp1]
 exact le_degreeOf_of_mem_support 1 hd
theorem pack_degree2(H:Law):degreeOf 2 (pack H)=0:=by
 exact Nat.eq_zero_of_le_zero (reindex_degree fun d _=>(packExp2 d).le)
theorem pack_degree3(H:Law):degreeOf 3 (pack H)≤ seedDegree H:=by
 refine reindex_degree fun d hd=> ?_
 rw[packExp3]
 exact Nat.add_le_add (le_degreeOf_of_mem_support 2 hd)
  (Nat.mul_le_mul_left _ (le_degreeOf_of_mem_support 3 hd))
theorem pack_eval(H:Law)(u v:XField)(z:K):
  eval ![u,v,0,seed z] (pack H)=eval ![u,v,seed z,seed (σ z)] H:=by
 rw[pack,reindex_eval,eval_eq' _ H]
 refine sum_congr rfl fun d hd=> ?_
 rw[Fin.prod_univ_four,packExp0,packExp1,packExp2,packExp3,pow_zero,mul_one]
 change H.coeff d*(u^d 0*v^d 1*seed z^tag d) =
  H.coeff d*(u^d 0*v^d 1*seed z^d 2*seed (σ z)^d 3)
 rw[seed_frob,tag,pow_add,pow_mul,mul_assoc (u^d 0*v^d 1)]
theorem pack_scalar(hv:degreeOf 1 H=0)(g:Decoders)(z:K):
  eval (Curve.scalarPoint g z) (pack H)=eval (point g z) H:=by
 rw[Curve.scalarPoint,pack_eval,eval_eq',eval_eq']
 refine sum_congr rfl fun d hd=> ?_
 have h:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans hv.le)
 rw[Fin.prod_univ_four,Fin.prod_univ_four,h,pow_zero,pow_zero]
 rfl
theorem Input.value_small(h:Input r g t B V F a w)(hΓ:Γ⊆t)(hn:H≠0)
  {D E:ℕ}(hd:degreeOf 0 H≤D)(hv:degreeOf 1 H=0)
  (hm:degreeOf 2 H<p)(he:seedDegree H≤E)(hlo:2≤D)(hhi:D≤448)
  (hh:Counts g Γ H):
  10000*Γ.card≤10000*D+10000*E+89000*(D-1)*E:=by
 refine h.scalar_small hΓ (pack_ne hm hn)
  (Nat.eq_zero_of_le_zero ((pack_degree1 H).trans hv.le)) (pack_degree2 H)
  ((pack_degree0 H).trans hd) ((pack_degree3 H).trans he) hlo hhi ?_
 intro z hz
 rw[pack_scalar hv]
 exact hh z hz
end
/- QuartzTwist -/
section
variable{H:Law}{d:Fin 4 →₀ ℕ}{z:K}
theorem jet_index(hd:d∈H.support):d 0+d 1≤jetDegree H:=by
 have h:Finsupp.weight ![1,1,0,0] d≤jetDegree H:=Finset.le_sup hd
 rw[Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four] at h
 simpa using h
def atom(H:Law)(i j:ℕ)(z:K):XField:=(slice H i j).eval (seed z)
theorem atom_sum(H:Law)(i j:ℕ)(z:K):
  atom H i j z= ∑d∈sliceSupport H i j,H.coeff d *
   (seed z^d 2*seed (σ z)^d 3):=by
 simp only[atom,slice,Polynomial.eval_finsetSum,Polynomial.eval_monomial,tag,pow_add,
  pow_mul,seed_frob]
end
end Quartz71
end
end
