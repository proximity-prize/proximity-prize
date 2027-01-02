-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart163
import ArkLib.Data.MvPolynomial.WeightAtMost
import ArkLib.ToMathlib.Polynomial.HasseTaylor.Shift
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineDegree
import ArkLib.ToMathlib.RingTheory.MvPolynomial.CoefficientEvaluation
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.Tactic.ClearExcept
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Minpoly.IsConjRoot
set_option linter.all false

set_option Elab.async false

noncomputable section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
section Merged_KoalaRectPoleLocal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace mnZ
noncomputable section
open Polynomial
open a6C (Shape)
open dZW (l5f ke9)
open kbE l2I
open mn1 (moC mo3 mpz)
open mn2 (dQB Offset Pivot moA moV input mpj mpm mpy mpA mpD mqw mqx)
open scoped BigOperators Matrix Polynomial
open mn2 (mpB mqC)
def mHt{F:Type} [CommSemiring F](U:Fin 2→ℕ)(P:l2Y F):Prop:=
 ∀j i a e,l7r P j i a e≠0→ ∀z,e z≤U z
def mHL{F:Type} [Field F](U:Fin 2→ℕ)(d:ℕ)(side:Fin 2)(g:Seed F):Prop:=
 ∀z,g.degreeOf z≤U z+if z=side then d else 0
theorem mHN{R S:Type} [CommSemiring R][CommSemiring S](f:R →+* S)
  {U:Fin 2→ℕ}{P:l2Y R}(hP:mHt U P):
  mHt U (l5C f P):=by
 intro j i a e hne
 apply hP j i a e
 intro hz
 apply hne
 simpa[l7r,l5C,Polynomial.coeff_map,MvPolynomial.coeff_map] using
  (congrArg f hz).trans (map_zero f)
theorem mHM{F ι:Type} [Field F][Fintype ι]
  {U:Fin 2→ℕ}{P:ι→l2Y F}(hP:∀k,mHt U (P k))(v:ι→F):
  mHt U (Fintype.linearCombination F P v):=by
 intro j i a e hne z
 by_contra hbad
 apply hne
 change l6B j i a e (Fintype.linearCombination F P v)=0
 rw[Fintype.linearCombination_apply,map_sum]
 refine Finset.sum_eq_zero fun k _=> ?_
 have he:l7r (P k) j i a e=0:=by
  by_contra hz
  exact hbad (hP k j i a e hz z)
 rw[map_smul]
 change v k•l7r (P k) j i a e=0
 rw[he,smul_zero]
private theorem mHS{F:Type} [Field F](α:F)(P:l2Y F)
  {U:Fin 2→ℕ}(hP:mHt U P)(j i t:ℕ)(z:Fin 2):
  (l5d α j i t P).degreeOf z≤U z:=by
 have hc (a:ℕ):(((P.coeff j).coeff i).coeff a).degreeOf z≤U z:=by
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro e he
  exact hP j i a e (MvPolynomial.mem_support_iff.mp he) z
 rw[l5e,l5c,taylor_coeff,eval_eq_sum_range]
 refine(MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _=> ?_)
 rw[hasseDeriv_coeff]
 have he:
   ((k+t).choose t:Seed F)*((P.coeff j).coeff i).coeff (k+t) *
     (algebraMap F (Seed F) α)^k =
    MvPolynomial.C (((k+t).choose t:F)*α^k) *
     ((P.coeff j).coeff i).coeff (k+t):=by
  simp only[MvPolynomial.algebraMap_eq,map_mul,map_pow,map_natCast]
  ring
 rw[he]
 exact(MvPolynomial.degreeOf_mul_le _ _ _).trans
  (by simpa only[MvPolynomial.degreeOf_C,zero_add] using hc (k+t))
theorem mHD{F:Type} [Field F]{s:Shape}{t:Offset s}
  (α:F)(side:Fin 2)(v:dQB s t→(Polynomial F)){U:Fin 2→ℕ}{d:ℕ}
  (hd:∀u,(v u).natDegree≤d){P:l2Y F}(hP:mHt U P):
  mHL U d side (mpA α side v P):=by
 intro z
 rw[mpB]
 refine(MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun u _=> ?_)
 refine(MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
 have hg:(input α u P).degreeOf z≤U z:=mHS α P hP _ _ _ _
 have hf:=mqC side (v u)
 by_cases hz:z=side
 · rw[ite_eq_left hz]
   have hv:=(MvPolynomial.degreeOf_le_totalDegree ((v u).toMvPolynomial side) z).trans
    (hf.2.trans (hd u))
   exact(Nat.add_le_add hv hg).trans_eq (Nat.add_comm _ _)
 · have ho:z=ke9 side:=by fin_cases z<;>fin_cases side<;>simp_all[ke9]
   have hv:((v u).toMvPolynomial side).degreeOf z≤0:=ho.symm ▸ hf.1
   simpa only[ite_eq_right hz,zero_add,add_zero] using Nat.add_le_add hv hg
def mHr:Prop:=
 ∀(F:Type) [Field F] [CharP F K1.p] (s:Shape),
  s.B<K1.p→ ∀(U:Fin 2→ℕ) (H:(Polynomial F)) (lift:(Polynomial (kbN F)))
   (α:F)(side:Fin 2)(a b c:F),
   H.eval α=0→H.derivative.eval α≠0→ b≠0 →
   lift.eval (algebraMap F (kbN F) α)=residue side a b c →
   ∃d:Fin (mpz s)→ℕ,
    (∑r,d r)≤ mo3 s.B s.J ∧
    ∃lAZ:Fin (mpz s)→l2Y F →ₗ[F] Seed F,
     (∀r P,mHt U P→mHL U (d r) side (lAZ r P)) ∧
     ∀P,l2W s P→(∀r,lAZ r P=0) →
      (l5f ((Polynomial.X (R:=kbN F) -
        Polynomial.C (algebraMap F (kbN F) α))^(s.B+s.J)):
       l2z (kbN F))∣forward H lift P
theorem mHx(hLocal:mn2.c1)(hBasis:mn2.c2):mHr:=by
 classical
 intro F _ _ s _ U H lift α side a b c hH _ hb hz
 have hRows (t:Offset s):=
  hBasis F (Pivot s t) (dQB s t) _ _ (moA F s t a b c hb)
 choose Q L d hL hdeg hsum using hRows
 let lAZ (t:Offset s) (r:Pivot s t):=mpA α side (Q t r)
 let e:=mqw s
 refine⟨fun k=>d (e k).1 (e k).2,mqx s d hsum,
  fun k=>lAZ (e k).1 (e k).2, ?_, ?_⟩
 · intro k P hP
   exact mHD α side _ (hdeg _ _) hP
 · intro P hP hzero
   have ht (t:Offset s) (r:Pivot s t):lAZ t r P=0:=by
    let testAt (k:Σ t:Offset s,Pivot s t):=lAZ k.1 k.2 P
    have hk:testAt (e (e.symm ⟨t,r⟩))=0:=hzero (e.symm ⟨t,r⟩)
    rw[e.apply_symm_apply] at hk
    exact hk
   let z:=residue side a b c
   have hslots:=hLocal F s α z
    (fun t q=>mpm (kbN F) (moV s t) (moC s.B s.J t.val q.val)
     (mpj s t q)) P hP
    (fun t=>mpD t α side a b c P (Q t) (L t) (hL t) (ht t))
   have hd:=l2K.proof F s (l5x s α z P) hslots
   rw[←l2J.proof F s α z P hP] at hd
   exact l7V H lift α z (s.B+s.J) P hH hz
    (l5u α z (s.B+s.J) P hd)
theorem mHy:mHr:=
 mHx mn3.proof mn4.proof
end
end mnZ
end Merged_KoalaRectPoleLocal
section Merged_KoalaRectPole
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace mnZ
noncomputable section
open Polynomial
open a6C (L Shape)
open dZW kbE kbF
open P1 (K I)
open mn1 (mo3 mpz)
open scoped BigOperators Polynomial
open kbE (l6g)
def mHC(h:ℕ)(s:Shape)(U:Fin 2→ℕ):ℕ:=
 2*h*mpz s*((U 0+1)*(U 1+1)) +
  h*(U 0+U 1+2)*mo3 s.B s.J
private abbrev hOd(U:Fin 2→ℕ)(d:ℕ)(side:Fin 2):=
 ∀z:Fin 2,Fin (U z+(if z=side then d else 0)+1)
private def mHQ{U:Fin 2→ℕ}{d:ℕ}{side:Fin 2}(k:hOd U d side):Exponent:=
 Finsupp.equivFunOnFinite.symm (fun z=>(k z).val)
private theorem mHG(F:Type)[Field F](U:Fin 2→ℕ)(d:ℕ)(side:Fin 2):
  ∃read:Seed F →ₗ[F] (hOd U d side→F),
   ∀g,mHL U d side g→ read g=0→ g=0:=by
 let read:Seed F →ₗ[F] (hOd U d side→F):=
  LinearMap.pi fun k=>MvPolynomial.lcoeff F (mHQ k)
 refine⟨read, ?_⟩
 intro g hg hzero
 apply MvPolynomial.ext
 intro e
 simp only[AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
 by_contra hn
 have he (z:Fin 2):e z≤U z+if z=side then d else 0:=
  (MvPolynomial.le_degreeOf_of_mem_support z (MvPolynomial.mem_support_iff.mpr hn)).trans (hg z)
 let k:hOd U d side:=fun z=>⟨e z,Nat.lt_succ_of_le (he z)⟩
 have hz:=congrFun hzero k
 change g.coeff (Finsupp.equivFunOnFinite.symm (fun z=>e z))=0 at hz
 exact hn ((Finsupp.equivFunOnFinite.symm_apply_apply e) ▸ hz)
private theorem mHR(U:Fin 2→ℕ)(d:ℕ)(side:Fin 2):
  Fintype.card (hOd U d side) =
   (U 0+1)*(U 1+1)+(U (ke9 side)+1)*d:=by
 rw[Fintype.card_pi]
 simp only[Fintype.card_fin,Fin.prod_univ_two]
 fin_cases side<;>simp[ke9]<;>ring
private abbrev mHu{h:ℕ}(s:Shape)(U:Fin 2→ℕ)
  (side:Fin (2*h)→Fin 2)(d:Fin (2*h)→Fin (mpz s)→ℕ):=
 Σ t:Fin (2*h),Σ r:Fin (mpz s),hOd U (d t r) (side t)
private theorem mHO{h:ℕ}{F:Type} [Field F]{H:(Polynomial F)}
  {lift:(Polynomial (kbN F))}(G:l2X h H lift)(hG:Balanced G)(s:Shape)
  (U:Fin 2→ℕ)(d:Fin (2*h)→Fin (mpz s)→ℕ)
  (hd:∀t,(∑r,d t r)≤ mo3 s.B s.J):
  Fintype.card (mHu s U G.side d)≤ mHC h s U:=by
 classical
 simp only[mHu,Fintype.card_sigma,mHR]
 let base:=(U 0+1)*(U 1+1)
 let moment:=mo3 s.B s.J
 calc
  (∑t:Fin (2*h), ∑r:Fin (mpz s),(base+(U (ke9 (G.side t))+1)*d t r)) ≤
    ∑t:Fin (2*h),(mpz s*base+(U (ke9 (G.side t))+1)*moment):=by
   apply Finset.sum_le_sum
   intro t _
   rw[Finset.sum_add_distrib]
   simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
   rw[←Finset.mul_sum]
   exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hd t)) _
  _=mHC h s U:=by
   obtain⟨e,he⟩:=hG
   simp_rw [he]
   rw[e.sum_comp (fun p=>mpz s*base+(U (ke9 p.1)+1)*moment),
    Fintype.sum_prod_type,Fin.sum_univ_two]
   simp only[show ke9 (0:Fin 2)=1 by decide,
    show ke9 (1:Fin 2)=0 by decide]
   simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
   change h*(mpz s*base+(U 1+1)*moment) +
    h*(mpz s*base+(U 0+1)*moment)=mHC h s U
   dsimp[base,moment,mHC]
   ring
private theorem mqD{F ι:Type} [Field F][CharP F K1.p][Fintype ι]{h:ℕ}
  {H:(Polynomial F)}{lift:(Polynomial (kbN F))}(G:l2X h H lift)(hG:Balanced G)
  (s:Shape)(hs:s.B<K1.p)(U:Fin 2→ℕ)(P:ι→l2Y F)
  (hP:∀k,l2W s (P k))(hrect:∀k,mHt U (P k))
  {n:ℕ}(M:Matrix (Fin n) ι F)
  (hM:∀v,M.mulVec v=0↔l2P s H lift (Fintype.linearCombination F P v)):
  M.rank≤ mHC h s U:=by
 classical
 have ht (t:Fin (2*h)):=mHy F s hs U H lift (G.root t) (G.side t) (G.a t) (G.b t) (G.c t)
  (G.afN t) (G.simple t) (G.dNz t) (G.l3z t)
 choose d hd lAZ hwindow htest using ht
 have hread (t:Fin (2*h)) (r:Fin (mpz s)):=mHG F U (d t r) (G.side t)
 choose read hread using hread
 let f:(ι→F) →ₗ[F] (mHu s U G.side d→F):=
  LinearMap.pi fun r=>
   ((LinearMap.proj r.2.2).comp (read r.1 r.2.1)).comp
    ((lAZ r.1 r.2.1).comp (Fintype.linearCombination F P))
 have hker:LinearMap.ker f≤LinearMap.ker M.mulVecLin:=by
  intro v hv
  apply LinearMap.mem_ker.mpr
  apply(hM v).mpr
  apply l6g s G
  intro t
  apply htest t _ (l7l hP v)
  intro r
  apply hread t r _ (hwindow t r _ (mHM hrect v))
  funext k
  exact congrFun (LinearMap.mem_ker.mp hv) ⟨t,r,k⟩
 have hn:=Submodule.finrank_mono hker
 have hr:Module.finrank F (LinearMap.range f)≤ mHC h s U:=by
  refine(LinearMap.range f).finrank_le.trans ?_
  rw[Module.finrank_pi]
  exact mHO G hG s U d hd
 have hf:=f.finrank_range_add_finrank_ker
 have hm:=M.mulVecLin.finrank_range_add_finrank_ker
 unfold Matrix.rank
 omega
theorem aCw{h:ℕ}(hpos:0<h)(hchar:h<K1.p){D:dZ0 h}
  (Crt:dZR D)(word:I→ L)(s:Shape)(hs:s.B<K1.p)(W:ℕ)
  (U:Fin 2→ℕ)(R:Submodule L Source)(hR:∀P∈R,mHt U P):
  Module.finrank L (l3R h word s W⊓R:Submodule L Source)≤ mHC h s U +
   Module.finrank L (complete Crt word s W⊓R:Submodule L Source):=by
 classical
 obtain⟨E,hE⟩:=mou hpos hchar D Crt
 let A:Submodule L Source:=l3R h word s W⊓R
 let B:Submodule L Source:=complete Crt word s W⊓R
 let _:Module.Finite L (l3R h word s W):=l3S h word s W
 let hA:A≤l3R h word s W:=inf_le_left
 let _:Module.Finite L A:=Module.Finite.of_injective
  (Submodule.inclusion hA) (Submodule.inclusion_injective hA)
 let hBA:B≤A:=inf_le_inf inf_le_left le_rfl
 let _:Module.Finite L B:=Module.Finite.of_injective
  (Submodule.inclusion hBA) (Submodule.inclusion_injective hBA)
 let d:=Module.finrank L A
 let basis:=Module.finBasis L A
 let P:Fin d→ Source:=fun k=>basis k
 have hP (k:Fin d):l2W s (P k):=l3T (basis k).property.1
 have hrect (k:Fin d):mHt U (P k):=hR _ (basis k).property.2
 obtain⟨n,M,hspecial,hg⟩:=l2L.proof E s (Fin d) P hP
 let embed:=genericPoint.comp (Polynomial.C (R:=L))
 let _:CharP L K1.p:=charP_of_injective_ringHom (algebraMap K L).injective K1.p
 let _:CharP kbC K1.p:=
  charP_of_injective_ringHom (f:=embed) (fyV.comp Polynomial.C_injective) K1.p
 have hgen:=mqD E.l40 hE s hs U _
  (fun k=>l7m embed (hP k)) (fun k=>mHN embed (hrect k)) _ hg
 have hrank:=(kgp M).trans hgen
 let f:=(M.map kgn).mulVecLin
 have hf:∀v:Fin d→ L,
   Fintype.linearCombination L P v=((basis.equivFun.symm v:A):Source):=by
  intro v
  rw[Fintype.linearCombination_apply,Module.Basis.equivFun_symm_apply]
  symm
  simpa only[map_smul,Submodule.subtype_apply,P] using
   map_sum A.subtype (fun k=>v k•basis k) Finset.univ
 have hk (v:LinearMap.ker f):
   ((basis.equivFun.symm (v:Fin d→ L):A):Source)∈B:=by
  have hv:=(hspecial v.val).mp (LinearMap.mem_ker.mp v.property)
  rw[hf] at hv
  exact⟨⟨(basis.equivFun.symm v.val).property.1,hv⟩,(basis.equivFun.symm v.val).property.2⟩
 let g:LinearMap.ker f →ₗ[L] B:=
  LinearMap.codRestrict _ ((A.subtype.comp basis.equivFun.symm.toLinearMap).comp
   (LinearMap.ker f).subtype) hk
 have hginj:Function.Injective g:=by
  intro v w hvw
  apply Subtype.ext
  apply basis.equivFun.symm.injective
  apply Subtype.ext
  exact congrArg (fun x:B=>(x:Source)) hvw
 have hkd:=LinearMap.finrank_le_finrank_of_injective hginj
 have hdf:=f.finrank_range_add_finrank_ker
 rw[Module.finrank_pi,Fintype.card_fin] at hdf
 change Module.finrank L (LinearMap.range f)≤_ at hrank
 change d≤ mHC h s U+Module.finrank L B
 omega
end
end mnZ
end Merged_KoalaRectPole
section Merged_KoalaRectPoleBridge
set_option autoImplicit false
namespace mnX
open K1 (I)
open a6C (L Shape)
open dZW (dZR dZ0)
open mn1 (mo3 mpz)
theorem mHJ{h:ℕ}(hpos:0<h)(hchar:h<K1.p){D:dZ0 h}
  (Crt:dZR D)(word:I→ L)(s:Shape)(hs:s.B<K1.p)(W:ℕ)
  (U:Fin 2→ℕ):
  Module.finrank L (mp1 h word s W U) ≤
   2*h*mpz s*area U+h*(U 0+U 1+2)*mo3 s.B s.J +
    Module.finrank L (mpY Crt word s W U):=
 mnZ.aCw hpos hchar Crt word s hs W U (mqA U) (fun _ hp=>hp)
end mnX
end Merged_KoalaRectPoleBridge
section Merged_KoalaRectBridgeCore
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace mnX
noncomputable section
open Finset Polynomial
open K1 (I)
open a6C (L FX Jet Equation Shape lGd lF7)
open dZW
open lER (hEX Parent lE2 dZZ)
open mn1 (mpz mnE mo3)
open scoped BigOperators
theorem mHK{h:ℕ}(hpos:0<h)(hraw:h≤131070)(hchar:h<K1.p)
  {D:dZ0 h}(Crt:dZR D)(word:I→ L)(s:Shape)(W:ℕ)
  (U:Fin 2→ℕ)(hbox:U 0+U 1≤ s.U)(hs:s.B<K1.p)(hw:l6z h s W)
  {nodes moment:ℕ}(hnodes:mnE s≤nodes)(hmoment:mo3 s.B s.J≤ moment):
  area U*lGd s (fun q j=>W+1+j-q*(131071-h)) ≤
   mp5 h nodes moment U + ∑t∈range (W+1),Module.finrank FX (mp6 Crt word s t U):=by
 have hvol:=mpS h s W U (hraw.trans (by decide)) hbox hw
 have hphys:=mqk h word s W U
 have hpole:=mHJ hpos hchar Crt word s hs W U
 have hsum:=mqu hraw Crt word s W U
 have hm:=Nat.mul_le_mul_left (h*(U 0+U 1+2)) hmoment
 have hn:=Nat.mul_le_mul_left (area U) hnodes
 rw[show 2*h*mpz s*area U=2*h*area U*mpz s by ring] at hpole
 unfold mp5
 omega
theorem mHH{h:ℕ}(hpos:0<h){D:dZ0 h}(Crt:dZR D)(word:I→ L)
  (A:ℕ)(s:Shape)(U:Fin 2→ℕ)(hsmall:s.m*A<K1.p)
  {qs:Finset hEX}(hgeo:∀q∈qs,Parent q)
  (hpass:∀q∈qs, ∀P∈l4p Crt word s (s.m*A-1),P∈q.asIdeal)
  {f:Equation}(hprod:lE2 qs f){W:ℕ}(hW:W<s.m*A)
  {P:Jet}(hP:P∈mp6 Crt word s W U)(hn:P≠0):
  f^(mqm A h s W-P.natDegree)∣P.leadingCoeff:=by
 have htri:=mp8 Crt word s W U hP
 apply hprod.lFj P _ hn
 intro q hq
 apply mfr.proof _ _ _ (hgeo q hq)
 · have hd:=Nat.div_le_self (s.m*A-1-W) (2*h)
   unfold mqm
   omega
 intro a c hac
 change a+c<1+(s.m*A-1-W)/(2*h) at hac
 have hc:=(Nat.le_div_iff_mul_le (by omega:0<2*h)).mp
  (show a+c≤(s.m*A-1-W)/(2*h) by omega)
 rw[Nat.mul_comm (a+c),Nat.mul_add] at hc
 have hX:W+2*h*a+2*h*c≤ s.m*A-1:=by omega
 have ha:=mi0.mi7 Crt word htri 0 a
 have hb:=mi0.mi7 Crt word ha 1 c
 exact hpass q hq _ (l4t Crt word rfl rfl rfl le_rfl hX hb)
theorem mHI{h:ℕ}(hpos:0<h)(hraw:h≤131070)(hchar:h<K1.p)
  {D:dZ0 h}(Crt:dZR D)(word:I→ L)(A:ℕ)(s:Shape)
  (U d:Fin 2→ℕ)(hA:0<s.m*A)(hsmall:s.m*A<K1.p)(hbox:U 0+U 1≤ s.U)
  (hs:s.B<K1.p)(amP:s.B*(131071-h)≤ s.m*A)
  {nodes moment E:ℕ}(hnodes:mnE s≤nodes)(hmoment:mo3 s.B s.J≤ moment)
  (he:0<E){qs:Finset hEX}(hgeo:∀q∈qs,Parent q)
  (hpass:∀q∈qs, ∀P∈l4p Crt word s (s.m*A-1),P∈q.asIdeal)
  {f:Equation}(hf:f≠0)(hE:E≤f.natDegree)(hprod:lE2 qs f)
  (hslots:∀r,mqp U (moj f) r≤ mqp U d r):
  mqc A h s E U d≤ mp5 h nodes moment U:=by
 let top:=s.m*A
 have htop:top-1+1=top:=by dsimp[top];omega
 have hrawWidth:l6z h s (top-1):=by
  intro q hq j _
  rw[htop]
  exact(Nat.mul_le_mul_right _ hq).trans (amP.trans (by omega:top≤top+j))
 have hfloor:=mHK hpos hraw hchar Crt word s (top-1) U hbox hs hrawWidth hnodes hmoment
 rw[htop] at hfloor
 have hcap (W:ℕ) (hW:W∈range top):
   Module.finrank FX (mp6 Crt word s W U)≤ mpV A h s E U d W:=by
  apply mp4 _ _ _ _ _ _ _ _ hf hE (by omega) he
  · intro P hP j i hn
    exact l4u Crt word (mp8 Crt word s W U hP) j i hn
  · intro P hP
    exact mp7 Crt word hP
  · intro P hP hn
    exact mi0.mja hpos hraw Crt word s W P (mp8 Crt word s W U hP) hn
  · intro P hP hn
    exact mHH hpos Crt word A s U hsmall hgeo hpass hprod (mem_range.mp hW) hP hn
  · exact hslots
 have hsum:=sum_le_sum (s:=range top) hcap
 have htotal:=mpX A h s E U d (by omega) (by omega)
 change (∑W∈range top,mpV A h s E U d W)+mqc A h s E U d =
  area U*lGd s (fun q j=>top+j-q*(131071-h)) at htotal
 omega
end
end mnX
end Merged_KoalaRectBridgeCore
section Merged_R6960HelperPrefix
noncomputable section
set_option maxHeartbeats 1500000
namespace fAU.mHq
open Polynomial Finset
open a6C (Jet Shape lEB FX Seeds Equation)
open dHs (toJet dJB)
open lEQ (Active dual lFU mass lF2)
open lNt (lNC)
open lER (hEX Parent lE2)
open scoped Classical
open mrE (sections)
theorem mHE{R G H:Jet}{k:ℕ}(cop:IsRelPrime G H)
  (left:G^k∣R)(right:H^k∣R):(G*H)^k∣R:=by
 let:UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
 let:UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
 let:UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
 rw[mul_pow]
 exact(cop.pow_left.pow_right).mul_dvd left right
theorem mHF(G Q:Jet)(s t:Shape)(S:Finset (Ideal dJB))
  (k:ℕ)(pos:0<k)(index:Fin 4)(ng:G≠0)(nq:Q≠0)
  (cop:IsRelPrime (toJet G) (toJet Q))
  (js:s.J≤s.B)(jt:t.J≤t.B)
  (capsG:lEQ.lE5 (G^k) s)(capsQ:lEQ.lE5 Q t)
  (on:∀I∈S,Active I∧dual I∧toJet G∈I∧lFU I Q k):
  (k*k)*mass S index≤lNC s t index:=by
 let:UniqueFactorizationMonoid dJB:=MvPolynomial.uniqueFactorizationMonoid (Fin 4)
 have hcop:IsRelPrime (toJet (G^k)) (toJet Q):=by rw[map_pow];exact cop.pow_left
 apply sections (G^k) Q s t S index (k*k) (pow_ne_zero k ng) nq hcop js jt capsG capsQ (Nat.mul_pos pos pos)
 intro I hI
 obtain⟨act,hd,hg,hq⟩:=on I hI
 have ho:lFU I (G^k) k:=by
  let _:=act.prime
  refine⟨1,Ideal.one_notMem I,?_⟩
  rw[one_mul,map_pow]
  exact Ideal.mem_sup_left (Ideal.pow_mem_pow hg k)
 have len:=kW6.proof (G^k) Q I act k pos ho hq
 rw[ite_eq_left hd,pow_two] at len
 exact⟨act,fun _=>len⟩
open lQd
open lQd (lWN lXr)
theorem mHv{I:Ideal dJB}(act:Active I)(dualI:dual I)
  (R:Jet)(r:ℕ)(small:r<K1.p)
  (lAZ:∀t:List (Fin 2),t.length≤r→toJet (lWN R t)∈I):
  lFU I R (r+1):=by
 let a:=algebraMap a6C.Seeds dHs.SeedField
 have hc:lSq (I.map (lXj a)) (lXj a (toJet R)) r:=by
  intro t ht
  rw[←lXr]
  exact Ideal.mem_map_of_mem _ (lAZ _ ht)
 rw[←lUd] at hc
 exact lRC dualI (lQe.proof I act.prime act.lFE dualI act.lFF _ r small hc)
theorem mHz(s:Shape)(h N:ℕ)(hh:0<h)
  (rows:ℕ→Submodule FX Jet)(G H P:Jet)(g:Irreducible G)(h':Irreducible H)
  (cop:IsRelPrime G H)(gs:0<G.natDegree)(hs:0<H.natDegree)
  (gu:dHs.lFd G)(hu:dHs.lFd H)
  (np:P≠0)(inside:P∈rows (N-1))(small:s.U<K1.p)
  (pc:∀j i,((P.coeff j).coeff i).totalDegree≤s.U)
  (bio:∀W<N, ∀R∈rows W,lER.lE5 R s)
  (aGe:∀W<N, ∀R∈rows W,R≠0 →
   (R.leadingCoeff.natDegree+R.natDegree)*(131071-h)≤W+R.natDegree)
  (shift:∀W<N,∀R∈rows W,∀i a,W+2*h*a≤N-1→a6C.lF7 i a R∈rows (N-1))
  (abd:(∑W∈range N,fAU.mrI.fvB s h N W 2 0 1) <
   ∑W∈range N,Module.finrank FX (rows W))
  (allG:∀Q∈rows (N-1),G∣Q)(allH:∀Q∈rows (N-1),H∣Q):False:=by
 let F:=G*H
 have fn:F≠0:=mul_ne_zero g.ne_zero h'.ne_zero
 have ds:2≤F.natDegree:=by dsimp only[F];rw[natDegree_mul g.ne_zero h'.ne_zero];omega
 have du:1≤lNM.a8L F:=by
  obtain⟨j,i,pos⟩:=gu
  have ge:=(lNM.lPv G _).1 le_rfl j i
  dsimp only[F]
  rw[lNM.lPw g.ne_zero h'.ne_zero]
  omega
 have dg:F.natDegree+0≤lNM.jetDegree F:=by
  have co:(F.coeff F.natDegree).coeff F.leadingCoeff.natDegree≠0:=by
   rw[coeff_natDegree,coeff_natDegree]
   exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr fn)
  have:=(lNM.jetDegree_le F _).1 le_rfl _ _ co
  omega
 apply fAU.mrI.msS s h N 2 0 1 rows F fn ds du dg bio aGe abd
 intro W hw R hr
 apply mHE cop
 · exact fAU.mrI.msx hh hw g gs gu np (allG P inside) small pc
    (fun i a ha=>allG _ (shift W hw R hr i a ha))
 · exact fAU.mrI.msx hh hw h' hs hu np (allH P inside) small pc
    (fun i a ha=>allH _ (shift W hw R hr i a ha))
open lNR (lOx)
theorem mHA{ι:Type*} [Fintype ι](P:ι→Jet)(ks:ι→ℕ)
  (V:Submodule FX Jet)(nonempty:∃H∈V,H≠0)
  (proper:∀i,P i≠0)
  (avoid:∀i G,Irreducible G→G∣P i→0<G.natDegree→dHs.lFd G →
   ∃H∈V, ¬ G∣H):
  ∃H∈V,H≠0∧ ∀i,lER.lET (P i) (H^(ks i)):=by
 classical
 let:UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
 let:UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
 let:UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
 have prod:(∏i,P i)≠0:=Finset.prod_ne_zero_iff.mpr (fun i _=>proper i)
 obtain⟨H,inside,nh,all⟩:=lEP.lFq (∏i,P i) prod V nonempty (by
  intro G irr divides degree seeded
  obtain⟨i,_,di⟩:=irr.prime.exists_mem_finset_dvd divides
  exact avoid i G irr di degree seeded)
 refine⟨H,inside,nh,?_⟩
 intro i G irr left right degree
 apply lOx
 intro seeded
 exact all G irr (left.trans (Finset.dvd_prod_of_mem P (Finset.mem_univ i))) degree seeded
  (irr.prime.dvd_of_dvd_pow right)
open mlV (mnc mlY)
open mrC (msE)
def mHT(k:ℕ)(s:Shape):Shape:=⟨k*s.m,k*s.B,k*s.J,k*s.U⟩
theorem mHP(k:ℕ)(s t:Shape)(i:Fin 4):
  lNC (mHT k s) t i=k*lNC s t i:=by
 fin_cases i<;>simp[mHT,lNC,Nat.mul_sub,Nat.mul_add,
  Nat.mul_left_comm,Nat.mul_comm]
theorem mHw(G Q:Jet)(s t:Shape)(S:Finset (Ideal dJB))
  (k:ℕ)(hk:0<k)(i:Fin 4)(ng:G≠0)(nq:Q≠0)
  (cop:IsRelPrime (toJet G) (toJet Q))
  (hs:s.J≤s.B)(ht:t.J≤t.B)
  (hc:lEQ.lE5 (G^k) (mHT k s))(hq:lEQ.lE5 Q t)
  (on:∀I∈S,Active I∧dual I∧toJet G∈I∧lFU I Q k):
  k*mass S i≤lNC s t i:=by
 have bound:=mHF G Q (mHT k s) t S k hk i ng nq cop
  (Nat.mul_le_mul_left _ hs) ht hc hq on
 rw[mHP,Nat.mul_assoc] at bound
 exact Nat.le_of_mul_le_mul_left bound hk
end fAU.mHq
end
end Merged_R6960HelperPrefix
end
section
section Merged_R6966ProofPadeFiltered
namespace lBH.mHs
open Polynomial Finset Module
open a6C (Jet Shape Seeds FX L)
open lER (SeedField lE9 lFs Parent hEX)
open dZW (dZ0 dZR l5f)
open l2E (lDU l6r l37 substitute)
open lBG (positions)
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 900000
set_option maxSynthPendingDepth 20
set_option backward.isDefEq.respectTransparency false
def mHB(B J step W:ℕ):Finset (ℕ×ℕ):=
 (positions (B+1) (J+1)).filter (fun t=>step*t.2+(step-1)*t.1≤W)
end
end lBH.mHs
end Merged_R6966ProofPadeFiltered
end
