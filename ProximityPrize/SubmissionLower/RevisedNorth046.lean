import ProximityPrize.SubmissionLower.RevisedSky013
import ProximityPrize.SubmissionLower.RevisedLegacyPart183
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 100000
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzCut -/
namespace a6I.Curve
noncomputable section
open MvPolynomial Finset
open dRo.dTh (dVZ bdH bb9)
open K1 (K I)
open a6C (L a7X)
open scoped Classical BigOperators
open dRo.mvx (mv4 mvy mvG mv3)
open bd8.dTf
open bd8.rUL (mEZ mEV mEW)
open dRo.mCk (mDp mDq)
open bd8.bd9 (ge9 dTi)
open dRo.rUK (mDY)
def npv:bdH →ₐ[dVZ] bdH:=aeval ![MvPolynomial.X 0,MvPolynomial.X 1,0,MvPolynomial.X 3]
lemma npw{P:bdH}(hP:P.degreeOf 2=0):npv P=P:=by
 classical
 have hmem:∀m∈P.support,m 2=0:=by
  intro m hm
  rw[degreeOf_eq_sup] at hP
  exact Nat.eq_zero_of_le_zero ((Finset.le_sup (f:=fun t:Fin 4 →₀ ℕ=>t 2) hm).trans hP.le)
 conv_lhs=>rw[P.as_sum,map_sum]
 conv_rhs=>rw[P.as_sum]
 refine Finset.sum_congr rfl fun m hm=> ?_
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by intro i;simp),Fin.prod_univ_four,hmem _ hm]
 simp[npv,algebraMap_eq]
lemma npG(P:bdH):MvPolynomial.X 2∣P-npv P:=by
 induction P using MvPolynomial.induction_on with
 | C r=>simp[npv]
 | add p q hp hq=>rw[map_add,add_sub_add_comm];exact dvd_add hp hq
 | mul_X p k hp=>
  have hk:(MvPolynomial.X 2:bdH)∣MvPolynomial.X k-npv (MvPolynomial.X k):=by
   fin_cases k<;>simp[npv]
  rw[map_mul]
  convert dvd_add (dvd_mul_of_dvd_left hp (MvPolynomial.X k))
   (dvd_mul_of_dvd_right hk (npv p)) using 1
  ring
def agK(f:bdH):=Ideal.span {MvPolynomial.X 2,f}
lemma npC{f:bdH}(hplane:npv f=f)(Q:bdH):
  Q∈agK f↔f∣npv Q:=by
 have he:agK f=Ideal.span {MvPolynomial.X 2}⊔Ideal.span {f}:=by
  rw[agK,Ideal.span_insert,sup_comm]
 rw[he]
 constructor
 · intro h
   obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp h
   obtain⟨u,rfl⟩:=Ideal.mem_span_singleton.mp ha
   obtain⟨v,rfl⟩:=Ideal.mem_span_singleton.mp hb
   have hv:npv (MvPolynomial.X 2)=0:=by simp[npv]
   rw[map_add,map_mul,map_mul,hv,hplane,zero_mul,zero_add]
   exact dvd_mul_right _ _
 · intro h
   have h1:=Ideal.mem_span_singleton.mpr (npG Q)
   have h2:=Ideal.mem_span_singleton.mpr h
   exact Submodule.mem_sup.mpr ⟨_,h1,_,h2,sub_add_cancel _ _⟩
lemma npE{f:bdH}(hf:Irreducible f)(hplane:npv f=f):
  (agK f).IsPrime:=by
 have hp:=UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
 constructor
 · intro htop
   have hu:=(npC hplane 1).mp (by rw[htop];trivial)
   rw[map_one] at hu
   exact hf.not_isUnit (isUnit_of_dvd_one hu)
 · intro a b hab
   rw[npC hplane,map_mul] at hab
   rw[npC hplane,npC hplane]
   exact hp.dvd_or_dvd hab
lemma npD{f:bdH}(hf:Irreducible f)(hplane:npv f=f):
  (Ideal.span {MvPolynomial.X 2,f}).IsMinimalPrime (agK f):=
 ⟨⟨npE hf hplane,le_rfl⟩,fun _ h _=>h.2⟩
lemma npF{f:bdH}(hf:f≠0)(hplane:npv f=f):
  ¬ MvPolynomial.X 2∣f:=by
 rintro ⟨a,ha⟩
 apply hf
 calc
  f=npv f:=hplane.symm
  _=0:=by rw[ha,map_mul];simp[npv]
lemma npB{f g:bdH}(hf:Irreducible f)
  (hplane:npv f=f)(hg:g∉agK f){x y:mwh}
  (hx:geX x.1)(hy:geX y.1)
  (hfx:mwv f x)(hgy:mwv g y)
  (T:Finset (Ideal bdH))
  (hT:∀C∈T,(agK f⊔Ideal.span {g}).IsMinimalPrime C)
  (v:mwh)(hv:geX v.1):
  ∑C∈T,mxj C v≤(I4 x y mwC v:ℚ):=by
 let P:=agK f
 have hP:=npE hf hplane
 have hmin:=npD hf hplane
 have hir:Irreducible (MvPolynomial.X 2:bdH):=prime_X.irreducible
 have hn:=npF hf.ne_zero hplane
 obtain⟨hd,hnd⟩:=mEV hir hn hmin
 let cs:Fin 4→mwh:= ![v,y,myy,myy]
 have hcov:mwi cs:=mxi (i:=2) (by simp[cs,mx4,mx3])
 have hc:∀i,geX (cs i).1:=fun i=>by
  fin_cases i<;>first | exact hv | exact hy | exact mxc
 have hdiv:=mxr hcov P {0} 1 hP (by decide) (by simpa using hd)
  g (by simpa[cs] using hgy) hg T id (fun _=>1) (Set.injOn_id _)
  (fun C hC=>⟨hT C hC,mv3 (hT C hC)⟩)
 have hsum: ∑C∈T,((1:ℕ):ℚ)*mya cs C {0}= ∑C∈T,mxj C v:=by
  refine Finset.sum_congr rfl fun C hC=> ?_
  rw[Nat.cast_one,one_mul]
  have hdim:=(mEW hP hd hnd hg (hT C hC)).1
  exact myc hdim hc
   (by simp[cs,mx4,mx3,mwX,mwW,myy,myx])
 dsimp only[id] at hdiv
 rw[hsum,show insert (1:Fin 4) ({0}:Finset (Fin 4))={0,1} by decide] at hdiv
 have hb:=mEZ mw6 hx hv hy hir hn mxO hfx
  {P} (fun S hS=>by rw[Finset.mem_singleton.mp hS];exact hmin)
 rw[Finset.sum_singleton,mwz,mwB,mwA] at hb
 exact hdiv.trans hb
lemma npt{C:Ideal bdH}(hC:C.IsPrime)
  {a b:Fin 4→dVZ}(ha:C≤ mv4 a)(hb:C≤ mv4 b)
  {i:Fin 4}(hab:a i≠b i):
  ∀f:Polynomial dVZ,f≠0→ Polynomial.aeval (MvPolynomial.X i) f∉C:=by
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
theorem npz(keep:ggT)(M:Model){Γ:Finset K}(F:Family M Γ):
  Function.Injective fun γ=>gg1 keep M F γ 3:=by
 intro a b he
 have hm:M.label a=M.label b:=by
  apply(algebraMap K L).injective
  apply Polynomial.C_injective
  exact IsFractionRing.injective (Polynomial L) dVZ he
 exact sub_left_inj.mp hm
lemma npy(keep:ggT)(M:Model){Γ:Finset K}(F:Family M Γ):
  Set.InjOn (fun γ=>gg1 keep M F γ 0) (Γ:Set K):=by
 intro a ha b hb he
 apply F.distinct ha hb
 have hL:a7X (F.scalar a)=a7X (F.scalar b):=
  IsFractionRing.injective (Polynomial L) dVZ he
 exact Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL
def charge(x y:mwh)(l:dTg)(R:ℕ):ℤ:=
 10000*I4 x y mwC mwC+10000*I4 x y mwC mwU +
 (R:ℤ)*I4 x y mwC (l,0)
theorem npu(keep:ggT)(hk₂:keep.second=false)(M:Model){Γ:Finset K}
  (F:Family M Γ)(hlo:0≤M.gfZ)(hhi:M.gfZ≤5588)
  {f g:bdH}(hf:Irreducible f)(hp:npv f=f)(hg:npv g=g)(hnd:¬f∣g)
  {x y:mwh}(hx:geX x.1)(hy:geX y.1)
  (hfx:mwv f x)(hgy:mwv g y)
  {l:dTg}(hkeep:Admissible keep l)(hch:geX l)(hpos:1≤l.1)
  {R:ℕ}(heps:1000*dTi 178276 (131071+M.gfZ.toNat) l<129*bb9)
  (hk:ge9 178276 (131071+M.gfZ.toNat) l≤R)
  (h1:x.1.1+y.1.1≤l.1+2)
  (h2:x.1.2.1+y.1.2.1≤l.2.1+1)
  (h3:x.1.2.2.1+y.1.2.2.1=0)
  (h4:x.1.2.2.2+y.1.2.2.2≤l.2.2.2+1)
  (hU:I4 x y mwC mwU<(bb9:ℤ))
  {Δ:Finset K}(hs:Δ⊆Γ)
  (hvf:∀γ∈Δ,eval (gg1 keep M F γ) f=0)
  (hvg:∀γ∈Δ,eval (gg1 keep M F γ) g=0):
  10000*(Δ.card:ℤ)≤charge x y l R:=by
 have hP:=npE hf hp
 have hir:Irreducible (MvPolynomial.X 2:bdH):=prime_X.irreducible
 have hgP:g∉agK f:=by rw[npC hp,hg];exact hnd
 obtain⟨hdim,hndim⟩:=mEV hir (npF hf.ne_zero hp) (npD hf hp)
 let J:=agK f⊔Ideal.span {g}
 let Q (γ:K):=gg1 keep M F γ
 let pts (C:Ideal bdH):=Δ.filter fun γ=>C≤ mv4 (Q γ)
 let T:=J.minimalPrimesFinset.filter fun C=>(pts C).Nonempty
 have hmin:∀C∈T,J.IsMinimalPrime C:=fun C hC=>
  Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
 have hall:Δ⊆T.biUnion pts:=by
  intro γ hγ
  have he:J≤ mv4 (Q γ):=by
   refine sup_le ?_ (by rw[Ideal.span_singleton_le_iff_mem];exact RingHom.mem_ker.mpr (hvg γ hγ))
   rw[agK,Ideal.span_le]
   rintro P (rfl|rfl)
   · apply RingHom.mem_ker.mpr
     rw[MvPolynomial.eval_X]
     simp[Q,gg1,hk₂]
   · exact RingHom.mem_ker.mpr (hvf γ hγ)
  have:(mv4 (Q γ)).IsPrime:=RingHom.ker_isPrime _
  obtain⟨C,hm,hle⟩:=Ideal.exists_minimalPrimes_le he
  have hγC:γ∈pts C:=Finset.mem_filter.mpr ⟨hγ,hle⟩
  exact Finset.mem_biUnion.mpr ⟨C,Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hm,γ,hγC⟩,hγC⟩
 have hdv:=npB hf hp hgP hx hy hfx hgy T hmin
 let k:=131071+M.gfZ.toNat
 have hone:∀C∈T,
   10000*((pts C).card:ℚ)≤10000*mxj C mwC+10000*mxj C mwU +
    (R:ℚ)*mxj C (l,0):=by
  intro C hC
  have hc:=hmin C hC
  obtain⟨hc1,hc0⟩:=mEW hP hdim hndim hgP hc
  have hnonneg (v:mwh):0≤ mxj C v:=
   myd _ C {0} (by simpa using hc1)
  have hJ:=hnonneg mwC
  have hV:=hnonneg mwU
  have hL:=hnonneg (l,0)
  have hRL:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) R) hL
  by_cases hsingle:(pts C).card≤1
  · have hb:((pts C).card:ℚ)≤1:=by exact_mod_cast hsingle
    obtain⟨γ,hγ⟩:=(Finset.mem_filter.mp hC).2
    have ha:C≤ mv4 (Q γ):=(Finset.mem_filter.mp hγ).2
    by_cases hx3:MvPolynomial.X 3-MvPolynomial.C (Q γ 3)∈C
    · linarith [mDp hc.isPrime hc1 hc0 ha hx3]
    · linarith [mDq hc.isPrime hc1 ha hx3]
  obtain⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp (lt_of_not_ge hsingle)
  have hxa:C≤ mv4 (Q a):=(Finset.mem_filter.mp ha).2
  have hxb:C≤ mv4 (Q b):=(Finset.mem_filter.mp hb).2
  have hsub:pts C⊆Γ:=(Finset.filter_subset _ _).trans hs
  have hz:=npt hc.isPrime hxa hxb
   (show Q a 3≠Q b 3 from fun h=>hab (npz keep M F h))
  have hy0:=npt hc.isPrime hxa hxb
   (show Q a 0≠Q b 0 from fun h=>hab (npy keep M F (hsub ha) (hsub hb) h))
  have hdeg:mxj C mwU<(bb9:ℚ):=by
   have h:=npB hf hp hgP hx hy hfx hgy {C}
    (fun t ht=>(Finset.mem_singleton.mp ht).symm ▸ hc) mwU mw7
   rw[Finset.sum_singleton] at h
   exact h.trans_lt (by exact_mod_cast hU)
  have he:J=Ideal.span {MvPolynomial.X 2,f,g}:=by
   unfold J agK;rw[Ideal.span_insert,Ideal.span_insert,Ideal.span_insert]
   ac_rfl
  rw[he] at hc
  have hi:=mDY (k:=0) (L0:=l)
   hch hpos (by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (bd8.bd9.rUI _ _ _))
    simp[bd8.bd9.gf4,bd8.bd9.bec,bb9]<;>split_ifs<;>omega) hc.isPrime hc1 hz hy0 hdeg
   mw6 hx hy
   (by change 1+_+_≤l.1+3;omega)
   (by change 1+_+_≤l.2.1+2;omega)
   (by change 1+_+_≤l.2.2.1+1;omega)
   (by change 2+_+_≤l.2.2.2+3;omega)
   mxO hfx hgy hc
  have hi':=npA keep M F hlo hhi l C hkeep (npx (T':=178276) (k':=131071+M.gfZ.toNat) hi heps)
   (pts C) hsub (fun γ hγ f hf=>by
    have h0:C≤ mv4 (Q γ):=(Finset.mem_filter.mp hγ).2
    exact RingHom.mem_ker.mp (h0 hf))
  rw[mxp hc1 hch] at hi'
  push_cast at hi'
  have hkk:(ge9 178276 k l:ℚ)≤(R:ℚ):=by exact_mod_cast hk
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
  linarith [hdv mwC mw6,hdv mwU mw7,mul_le_mul_of_nonneg_left (hdv (l,0) hch) (Nat.cast_nonneg (α:=ℚ) R)]
 exact_mod_cast hc
end
end a6I.Curve
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzScalar -/
noncomputable section
namespace a6I
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
section
open MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
open dRo.dTh (bb9 dVZ bdH)
open bd8.bd9 (ge8 dTi ge9)
open bd8.dTf
open geU (gft gfu)
namespace Curve
variable{d e l R:ℕ}{P:bdH}
theorem np8(h₁:P.degreeOf 1=0)(h₂:P.degreeOf 2=0)
  (hd:P.degreeOf 0≤d)(he:P.degreeOf 3≤e):
  mwv P ((d,0,0,0),e):=by
 intro m hm
 have h0:=(le_degreeOf_of_mem_support 0 hm).trans hd
 have h1:=(le_degreeOf_of_mem_support 1 hm).trans h₁.le
 have h2:=(le_degreeOf_of_mem_support 2 hm).trans h₂.le
 have h3:=(le_degreeOf_of_mem_support 3 hm).trans he
 exact⟨h3,h2,by omega,by omega,by change m 0+m 1+m 2≤d;omega⟩
theorem nqb(hp:P≠0)(h₁:P.degreeOf 1=0):¬ MvPolynomial.X 1∣P:=by
 rintro ⟨f,hf⟩
 have hn:f≠0:=fun h=>hp (hf.trans (by rw[h,mul_zero]))
 rw[hf,degreeOf_mul_eq (X_ne_zero _) hn,degreeOf_X] at h₁
 simp at h₁
theorem np7(d e l R:ℕ):
  charge (myj,0) ((d,0,0,0),e) (l,0,0,0) R =
   10000*(d:ℤ)+10000*(e:ℤ)+(R:ℤ)*l*e:=by
 simp[charge,I4,M4,M4Z,mw0,myj,mwC,mwU]
 ring
theorem nqa(M:Model)(G:Family M t)(hlo:0≤M.gfZ)
  (hhi:M.gfZ≤5588)(hΓ:Γ⊆t)(hp:P≠0)
  (h₁:P.degreeOf 1=0)(h₂:P.degreeOf 2=0)(hd:P.degreeOf 0≤d)
  (he:P.degreeOf 3≤e)(hp0:1≤l)(hl:d≤l+1)(hdp:d<bb9)
  (heps:1000*dTi 178276 (131071+M.gfZ.toNat) (l,0,0,0)<129*bb9)
  (hk:ge9 178276 (131071+M.gfZ.toNat) (l,0,0,0)≤R)
  (hv:∀z∈Γ,eval (gg1 value M G z) P=0):
  10000*Γ.card≤10000*d+10000*e+R*l*e:=by
 have hir:Irreducible (MvPolynomial.X 1:bdH):=prime_X.irreducible
 have hy:geX (((d,0,0,0),e):mwh).1:=by simp[geX]
 have hfix:npv (MvPolynomial.X 1)=MvPolynomial.X 1:=by simp[npv]
 have hkeep:Admissible value (l,0,0,0):=⟨Or.inr rfl,Or.inr rfl⟩
 have hu:I4 (myj,0) ((d,0,0,0),e) mwC mwU<(bb9:ℤ):=by
  simpa[I4,M4,M4Z,mw0,myj,mwC,mwU] using hdp
 have hx:geX ((myj,0):mwh).1:=mw9
 have hv':∀z∈Γ,eval (gg1 value M G z) (MvPolynomial.X 1)=0:=by
  intro z _
  rw[eval_X]
  rfl
 have h:=npu value rfl M G hlo hhi hir hfix (npw h₂)
  (nqb hp h₁) hx hy mxN (np8 h₁ h₂ hd he) hkeep
  (by simp[geX]) hp0 heps hk (by change 1+d≤l+2;omega)
  (by change 1+0≤0+1;decide) (by change 0+0=0;decide) (by change 1+0≤0+1;decide) hu hΓ hv' hv
 rw[np7] at h
 exact_mod_cast h
end Curve
end
section
/- QuartzLinear -/
section
open Finset Polynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
section Transfer
open Matrix
variable{R E D ι:Type*} [CommRing R][Field E][Field D][Fintype ι][DecidableEq ι]
theorem np1{j:R →+* E}(hj:Function.Injective j)(ρ:R →+* D)
  (A:Matrix ι ι R){v:ι→E}(hne:v≠0)(hv:(A.map j) *ᵥ v=0):
  ∃w≠0,(A.map ρ) *ᵥ w=0:=by
 have hd:=Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hne,hv⟩
 apply Matrix.exists_mulVec_eq_zero_iff.mpr
 have hz:=hj (((j.map_det A).trans hd).trans (map_zero j).symm)
 exact(ρ.map_det A).symm.trans (by rw[hz,map_zero])
end Transfer
section Linear
variable{k:ℕ}
private abbrev aAv(k:ℕ):=Fin k ⊕ Fin k
private def rows{R:Type*} [CommRing R](s y:aAv k→R):
  Matrix (aAv k) (aAv k) R:=
 Matrix.of fun i=>Sum.elim
  (fun j:Fin k=>y i*s i^j.val)
  (fun j:Fin k=>s i^j.val)
private theorem npS{R E:Type*} [CommRing R][CommRing E]
  (s y:aAv k→R)(j:R →+* E):
  (rows s y).map j=rows (j ∘ s) (j ∘ y):=by
 ext i b
 cases b<;>simp only[Matrix.map_apply,rows,Matrix.of_apply,Sum.elim_inl,
  Sum.elim_inr,Function.comp_apply,map_mul,map_pow]
private theorem dfg{R:Type*} [CommRing R](s y v:aAv k→R)(i:aAv k):
  (rows s y).mulVec v i =
   y i*(∑j:Fin k,s i^j.val*v (.inl j)) +
    ∑j:Fin k,s i^j.val*v (.inr j):=by
 rw[Matrix.mulVec_apply,dotProduct,Fintype.sum_sum_type,mul_sum]
 simp only[Matrix.row,rows,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,mul_assoc]
private theorem npQ{E:Type*} [Field E]{s y v:aAv k→E}{d:E}
  (hl:Function.Injective (fun j:Fin k=>s (.inl j)))
  (hr:Function.Injective (fun j:Fin k=>s (.inr j)))
  (he:∀j,y (.inl j)=d)(hne:∀j,y (.inr j)≠d)
  (hv:(rows s y).mulVec v=0):v=0:=by
 have ha:(fun j:Fin k=>d*v (.inl j)+v (.inr j))=0:=by
  apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hl
  intro i
  have h:=congrFun hv (.inl i)
  rw[dfg,he,mul_sum] at h
  simp only[mul_add,sum_add_distrib]
  simpa only[Pi.zero_apply,mul_left_comm d] using h
 have hb:(fun j:Fin k=>v (.inl j))=0:=by
  apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hr
  intro i
  have h:=congrFun hv (.inr i)
  rw[dfg,Pi.zero_apply] at h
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
private theorem npR{E:Type*} [Field E]{s y:aAv k→E}
  {P Q:Polynomial E}(hp:P.natDegree<k)(hq:Q.natDegree<k)
  (hn:P≠0∨Q≠0)
  (hv:∀j,y j*P.eval (s j)+Q.eval (s j)=0):
  ∃v≠0,(rows s y).mulVec v=0:=by
 let v:aAv k→E:=Sum.elim (fun j=>P.coeff j.val) (fun j=>Q.coeff j.val)
 refine⟨v,?_,?_⟩
 · intro h
   rcases hn with hn|hn
   · exact leadingCoeff_ne_zero.mpr hn (congrFun h (.inl ⟨_,hp⟩))
   · exact leadingCoeff_ne_zero.mpr hn (congrFun h (.inr ⟨_,hq⟩))
 · funext i
   rw[dfg,Pi.zero_apply]
   have h:=hv i
   rw[eval_eq_sum_range' hp,eval_eq_sum_range' hq,←Fin.sum_univ_eq_sum_range,
    ←Fin.sum_univ_eq_sum_range] at h
   simpa only[v,Sum.elim_inl,Sum.elim_inr,mul_comm ((s i)^_)] using h
private theorem npH{Γ:Finset K}(h:k≤Γ.card):
  ∃f:Fin k→K,Function.Injective f∧ ∀i,f i∈Γ:=by
 obtain⟨f⟩:=Function.Embedding.nonempty_of_card_le
  (show Fintype.card (Fin k)≤Fintype.card Γ by simpa using h)
 exact⟨fun i=>(f i).val,Subtype.val_injective.comp f.injective,fun i=>(f i).property⟩
theorem npO{e:ℕ}{P Q:Polynomial a6N}
  (hP:P.natDegree≤e)(hQ:Q.natDegree≤e)(hn:P≠0∨Q≠0)
  (hv:∀z∈Γ,awu (g z)*P.eval (seed z)+Q.eval (seed z)=0):
  kbQ r g Γ e:=by
 intro i
 by_contra! hbad
 obtain⟨l,hl,hleft⟩:=npH (k:=e+1) hbad.1
 obtain⟨m,hm,hright⟩:=npH (k:=e+1) hbad.2
 let z:aAv (e+1)→K:=Sum.elim l m
 have hz (j):z j∈Γ:=by
  cases j with
  | inl j=>exact(mem_filter.mp (hleft j)).1
  | inr j=>exact(mem_filter.mp (hright j)).1
 let s (j):=C (algebraMap K L (z j))
 let y (j):=a7X (g (z j))
 let ρ:=evalRingHom (algebraMap K L (P1.node i))
 let ι:=algebraMap (Polynomial L) a6N
 have hs:ι ∘ s=seed ∘ z:=by
  funext j
  exact RatFunc.algebraMap_C _
 obtain⟨v,hv₀,hv₁⟩:=npR (s:=seed ∘ z) (y:=ι ∘ y)
  (Nat.lt_succ_iff.mpr hP) (Nat.lt_succ_iff.mpr hQ) hn (fun j=>hv (z j) (hz j))
 rw[←hs,←npS] at hv₁
 obtain⟨u,hu₀,hu₁⟩:=np1 (RatFunc.algebraMap_injective L) ρ (rows s y) hv₀ hv₁
 rw[npS] at hu₁
 have hse (j):(ρ ∘ s) j=algebraMap K L (z j):=eval_C
 have hye (j):(ρ ∘ y) j=algebraMap K L ((g (z j)).eval (P1.node i)):=
  eval_map_apply _ _
 refine hu₀ (npQ (d:=algebraMap K L (r i)) ?_ ?_ ?_ ?_ hu₁)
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
theorem Input.m6u(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {e:ℕ}(he:1≤e){P Q:Polynomial a6N}
  (hP:P.natDegree≤e)(hQ:Q.natDegree≤e)(hn:P≠0∨Q≠0)
  (hv:∀z∈Γ,awu (g z)*P.eval (seed z)+Q.eval (seed z)=0):
  Γ.card<7*e:=
 h.npP hΓ he (npO hP hQ hn hv)
end Linear
end
/- QuartzSlices -/
section
open MvPolynomial Finset
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{H:Law}{d:Fin 4 →₀ ℕ}{i j:ℕ}
theorem npU(z:K):seed (σ z)=seed z^p:=by
 change seed (z^p)=seed z^p
 simp only[seed,map_pow]
def tag(d:Fin 4 →₀ ℕ):ℕ:=d 2+p*d 3
def a8L(H:Law):ℕ:=degreeOf 2 H+p*degreeOf 3 H
def npW(H:Law)(i j:ℕ):=
 H.support.filter fun d=>d 0=i∧d 1=j
def slice(H:Law)(i j:ℕ):Polynomial a6N:=
 ∑d∈npW H i j,Polynomial.monomial (tag d) (H.coeff d)
theorem npY(H:Law)(i j:ℕ):(slice H i j).natDegree≤a8L H:=by
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd=> ?_
 have hs:d∈H.support:=(mem_filter.mp hd).1
 exact(Polynomial.natDegree_monomial_le _).trans
  (Nat.add_le_add (le_degreeOf_of_mem_support 2 hs)
   (Nat.mul_le_mul_left _ (le_degreeOf_of_mem_support 3 hs)))
theorem np2(h:degreeOf 2 H<p):Set.InjOn tag (npW H i j):=by
 intro u hu v hv he
 obtain⟨hu,hu₀,hu₁⟩:=mem_filter.mp hu
 obtain⟨hv,hv₀,hv₁⟩:=mem_filter.mp hv
 have hu₂:=(le_degreeOf_of_mem_support 2 hu).trans_lt h
 have hv₂:=(le_degreeOf_of_mem_support 2 hv).trans_lt h
 unfold tag at he
 unfold a6J.a6M.p at hu₂ hv₂ he
 ext k
 fin_cases k
 · exact hu₀.trans hv₀.symm
 · exact hu₁.trans hv₁.symm
 · change u 2=v 2
   omega
 · change u 3=v 3
   omega
theorem npX(h:degreeOf 2 H<p)(hd:d∈npW H i j):
  (slice H i j).coeff (tag d)=H.coeff d:=by
 rw[slice,Polynomial.finsetSum_coeff,sum_eq_single_of_mem d hd,Polynomial.coeff_monomial_same]
 intro u hu hne
 exact Polynomial.coeff_monomial_of_ne _ (fun he=>hne (np2 h hd hu he).symm)
theorem npZ(h:degreeOf 2 H<p)(hd:d∈H.support):
  slice H (d 0) (d 1)≠0:=by
 have hc:=npX (i:=d 0) (j:=d 1) h (mem_filter.mpr ⟨hd,rfl,rfl⟩)
 intro hz
 rw[hz,Polynomial.coeff_zero] at hc
 exact(mem_support_iff.mp hd) hc.symm
def npM(d:Fin 4 →₀ ℕ):=(d 0,d 1)
theorem npJ(S:Finset (ℕ×ℕ))(hs:∀d∈H.support,npM d∈S)
  (u v:a6N)(z:K):
  eval ![u,v,seed z,seed (σ z)] H =
   ∑k∈S,u^k.1*v^k.2*(slice H k.1 k.2).eval (seed z):=by
 rw[eval_eq',←sum_fiberwise_of_maps_to hs]
 refine sum_congr rfl fun k _=> ?_
 rw[slice,Polynomial.eval_finsetSum,mul_sum]
 have he:(H.support.filter fun d=>npM d=k)=npW H k.1 k.2:=by
  cases k
  ext d
  simp only[mem_filter,npW,npM,Prod.mk.injEq]
 rw[he]
 refine sum_congr rfl fun d hd=> ?_
 obtain⟨_,hd₀,hd₁⟩:=mem_filter.mp hd
 rw[Polynomial.eval_monomial,Fin.prod_univ_four,hd₀,hd₁]
 change H.coeff d*(u^k.1*v^k.2*seed z^d 2*seed (σ z)^d 3)=_
 rw[npU,tag,pow_add,pow_mul]
 ac_rfl
end
end
end a6I
end
/- QuartzValue -/
noncomputable section
namespace a6I
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
open dRo.dTh (bb9 dVZ bdH)
open bd8.bd9 (dTi ge9)
open geU (gft gfu)
namespace Curve
def toBase:Law →+* bdH:=MvPolynomial.map gft.symm.toRingHom
def m6G(g:a5j)(z:K):Fin 4→a6N:= ![awu (g z),0,0,seed z]
theorem toBase_support(H:Law):(toBase H).support=H.support:=
 support_map_of_injective _ gft.symm.toRingHom.injective
theorem toBase_ne{H:Law}(h:H≠0):toBase H≠0:=by
 rw[←support_nonempty,toBase_support]
 exact support_nonempty.mpr h
theorem toBase_degree(H:Law)(i:Fin 4):degreeOf i (toBase H)=degreeOf i H:=by
 rw[degreeOf_eq_sup,degreeOf_eq_sup,toBase_support]
theorem toBase_point(g:a5j)(z:K):
  gft.symm.toRingHom ∘ m6G g z=ggX value g z:=by
 funext i
 apply gft.injective
 change gft (gft.symm _)=_
 rw[AlgEquiv.apply_symm_apply]
 fin_cases i
 · exact(gfu _).symm
 · exact(map_zero gft).symm
 · exact(map_zero gft).symm
 · change seed z=gft
    (algebraMap (Polynomial L) dVZ (Polynomial.C (algebraMap K L z)))
   rw[gfu,RatFunc.algebraMap_C]
   rfl
theorem toBase_eval(h:Input r g t B V F a w)(H:Law)(z:K)
  (hv:eval (m6G g z) H=0):
  eval (gg1 value _ (npK h) z) (toBase H)=0:=by
 rw[npL,←toBase_point,toBase,←map_eval,hv,map_zero]
end Curve
open a6I.Curve
variable{H:Law}{d e l R:ℕ}
theorem Input.npT(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hp:H≠0)(h₁:H.degreeOf 1=0)(h₂:H.degreeOf 2=0)
  (hd:H.degreeOf 0≤d)(he:H.degreeOf 3≤e)(hp0:1≤l)
  (hl:d≤l+1)(hdp:d<bb9)
  (heps:1000*dTi 178276 (131071+(B.natDegree-a)) (l,0,0,0)<129*bb9)
  (hk:ge9 178276 (131071+(B.natDegree-a)) (l,0,0,0)≤R)
  (hv:∀z∈Γ,eval (m6G g z) H=0):
  10000*Γ.card≤10000*d+10000*e+R*l*e:=by
 have ht:(model r (B.natDegree-a)).gfZ≤5588:=by
  have:=h.upper
  simp only[model]
  omega
 have h₁':=(toBase_degree H 1).trans h₁
 have h₂':=(toBase_degree H 2).trans h₂
 have hd':=(toBase_degree H 0).le.trans hd
 have he':=(toBase_degree H 3).le.trans he
 have hm:(model r (B.natDegree-a)).gfZ.toNat=B.natDegree-a:=by simp[model]
 exact nqa _ (npK h) (by simp[model]) ht hΓ (toBase_ne hp)
  h₁' h₂' hd' he' hp0 hl hdp (by rw[hm];exact heps) (by rw[hm];exact hk)
  (fun z hz=>toBase_eval h H z (hv z hz))
theorem Input.m6J(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hp:H≠0)(h₁:H.degreeOf 1=0)(h₂:H.degreeOf 2=0)
  (hd:H.degreeOf 0≤d)(he:H.degreeOf 3≤e)(hlo:2≤d)(hhi:d≤448)
  (hv:∀z∈Γ,eval (m6G g z) H=0):
  10000*Γ.card≤10000*d+10000*e+89000*(d-1)*e:=by
 have hb:=h.upper
 obtain⟨heps,hk⟩:=np9 (d:=d-1) (k:=131071+(B.natDegree-a))
  (by omega) (by omega)
 exact h.npT hΓ hp h₁ h₂ hd he (by omega) (by omega) (hhi.trans_lt (by decide))
  heps hk hv
end a6I
end
end
