import ProximityPrize.SubmissionLower.LegacyPart175
import ProximityPrize.SubmissionLower.Scalar7101
import ProximityPrize.SubmissionLower.Arc005
import ProximityPrize.SubmissionLower.Sky005
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace Koala7054.Contact
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 510000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 nam8 seedCoeff_coeff_eq naE7 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
variable{h g n:ℕ}{D:PoleData h}{Crt:CRTLift D}{i:Fin 2}{P:Source2}
lemma step_seed(i:Fin 2)(a:ℕ)(P:Source2):
  src i (sourceHasse2 i a P)=(a+1)•sourceHasse2 i (a+1) P:=by
 rw[←hasse_seed]
 apply MvPolynomial.ext;intro e
 apply Polynomial.ext;intro b
 apply MvPolynomial.ext;intro s
 change coeffAt2 (sourceHasse2 i 1 (sourceHasse2 i a P)) e b s =
  coeffAt2 ((a+1)•sourceHasse2 i (a+1) P) e b s
 rw[←Nat.cast_smul_eq_nsmul L,Koala6971.Order2.coeffAt2_smul,
  nam8,seedCoeff_coeff_eq,Nat.choose_one_right]
 change _*coeffAt2 (sourceHasse2 i a P) e b (s+Finsupp.single i 1)=_
 rw[nam8,seedCoeff_coeff_eq,nam8,seedCoeff_coeff_eq,
  Finsupp.add_apply,Finsupp.single_eq_same,add_assoc s,←Finsupp.single_add,
  add_comm 1 a,←add_assoc,←mul_assoc,←mul_assoc,←Nat.cast_mul,←Nat.cast_mul]
 have hk:=Nat.choose_mul_succ_eq (s i+a) a
 rw[show s i+a+1-a=s i+1 by omega,mul_comm _ (s i+a+1),
  Nat.add_one_mul_choose_eq] at hk
 rw[show s i+1+a=s i+a+1 by omega,mul_comm (s i+1),←hk,mul_comm _ (a+1)]
lemma nsmul_src(i:Fin 2)(a:ℕ)(P:Source2):
  src i (a•P)=a•src i P:=by
 induction a with
 | zero=>simp
 | succ a ih=>rw[succ_nsmul,(src i).map_add,ih,succ_nsmul]
lemma iter_seed(i:Fin 2)(a:ℕ)(P:Source2):
  (src i)^[a] P=a.factorial•sourceHasse2 i a P:=by
 induction a with
 | zero=>simp[hasse_id]
 | succ a ih=>
  rw[Function.iterate_succ_apply',ih,nsmul_src,step_seed,smul_smul,
   Nat.factorial_succ,mul_comm]
lemma validAt.of_high(hv:P∈singleBlockPoleSliceSpace Crt i n g)
  {a:ℕ}(ha:a≤g):
  validAt (D.block i) (singleLift i Crt) n ((src i)^[a] P):=by
 have hq:=mem_singleBlockPoleSpace_of_sliceSpace Crt i n g hv
 have h0:MvPolynomial.C ((block (D.block i))^n)∣shift (D.block i)
   (singleLift i Crt) (sourceHasse2 i a P):=hq a ha
 rw[map_pow] at h0
 rw[validAt,iter_seed,map_nsmul,nsmul_eq_mul]
 exact dvd_mul_of_dvd_right h0 _
lemma first_high(hv:P∈singleBlockPoleSliceSpace Crt 0 n g)
  {a:ℕ}(ha:a≤g)(b l j:ℕ):
  validAt (D.block 0) (singleLift 0 Crt) (n-3*l) (mixed l j (mixed a b P)):=by
 rw[mixed,(seed_comm 1 0).iterate_iterate j l,mixed,←Function.iterate_add_apply,
  (seed_comm 1 0).iterate_iterate (j+b) a P]
 exact(validAt.of_high (keep_slice hv (j+b)) ha).seed_pow (D.monic 0).ne_zero 0 l
lemma second_high(hv:P∈singleBlockPoleSliceSpace Crt 1 n g)
  {b:ℕ}(hb:b≤g)(a l j:ℕ):
  validAt (D.block 1) (singleLift 1 Crt) (n-3*j) (mixed l j (mixed a b P)):=by
 rw[mixed,mixed,(seed_comm 0 1).iterate_iterate l b,←Function.iterate_add_apply (src 0) l a P]
 exact(validAt.of_high (keep_slice hv (l+a)) hb).seed_pow (D.monic 1).ne_zero 1 j
end
end
section
set_option maxHeartbeats 1380000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 nam8 seedCoeff_coeff_eq naE7 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open Koala6971.Order2 (cubic_remainder_dvd)
abbrev atL(P:Source2) (z:K) (sℓ:Polynomial L):Polynomial L:=
 MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z)) ![sℓ,sℓ.derivative,hasse2 sℓ] P
theorem contact_lift{word:I→ L}{m:ℕ}{P:Source2}(hP:P∈physical2 word m)
  (z:K)(S:Polynomial L)(k:I)(hhit:(S).eval (nodeL k)=word k):
  (Polynomial.X-Polynomial.C (nodeL k))^m∣atL P z S:=by
 let x:=nodeL k
 let r:=word k
 let sL:=S
 let t:Polynomial L:=Polynomial.X-Polynomial.C x
 let η:Polynomial L:=sL-Polynomial.C r-t*sL.derivative+t^2*hasse2 sL
 have hη:t^3∣η:=cubic_remainder_dvd sL x r hhit
 let baseEv:Polynomial SeedPoly →+* Polynomial L:=
  Polynomial.eval₂RingHom (Polynomial.C.comp (evalSeedAt z)) t
 let evPhys:Source2 →+* Polynomial L:=
  MvPolynomial.eval₂Hom baseEv ![η,sL.derivative,hasse2 sL]
 have hcomp:evPhys (atPhysical2 x r P)=atL P z S:=by
  have hbase_comp:∀q:Polynomial SeedPoly,
    baseEv (Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
     (Polynomial.X (R:=SeedPoly)+Polynomial.C (MvPolynomial.C x))
     (fun _=>Commute.all _ _) q)=q.map (evalSeedAt z):=by
   intro q
   induction q using Polynomial.induction_on' with
   | add p₁ p₂ hp₁ hp₂=>simp only[map_add,Polynomial.map_add,hp₁,hp₂]
   | monomial n c=>
    rw[Polynomial.eval₂AlgHom_apply,Polynomial.eval₂_monomial]
    change baseEv (Polynomial.C c*(Polynomial.X+Polynomial.C (MvPolynomial.C x))^n) =
     (Polynomial.monomial n c).map (evalSeedAt z)
    simp only[map_mul,map_pow,map_add,baseEv,Polynomial.coe_eval₂RingHom,
     Polynomial.eval₂_C,Polynomial.eval₂_X,RingHom.comp_apply,Polynomial.map_monomial,t]
    have hce:evalSeedAt z (MvPolynomial.C x)=x:=by simp[evalSeedAt]
    rw[hce,sub_add_cancel,Polynomial.C_mul_X_pow_eq_monomial]
  have hhom:evPhys.comp (atPhysical2 x r).toRingHom =
    MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
     ![sL,sL.derivative,hasse2 sL]:=by
   apply MvPolynomial.ringHom_ext
   · intro q
     have h1:atPhysical2 x r (MvPolynomial.C q) =
       MvPolynomial.C (Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L SeedPoly (Polynomial SeedPoly))
        (Polynomial.X (R:=SeedPoly)+Polynomial.C (MvPolynomial.C x))
        (fun _=>Commute.all _ _) q):=by
      simp only[atPhysical2,AlgHom.coe_comp,Function.comp_apply,MvPolynomial.mapAlgHom_apply,
       MvPolynomial.map_C,AlgHom.coe_restrictScalars',MvPolynomial.aeval_C,
       Algebra.algebraMap_eq_smul_one,MvPolynomial.smul_eq_C_mul,mul_one]
      rfl
     change evPhys (atPhysical2 x r (MvPolynomial.C q))=_
     rw[h1]
     simp only[evPhys,MvPolynomial.eval₂Hom_C,Polynomial.coe_mapRingHom]
     exact hbase_comp q
   · intro j
     fin_cases j
     · have h1:atPhysical2 x r (MvPolynomial.X 0) =
         MvPolynomial.C (Polynomial.C (MvPolynomial.C r))+MvPolynomial.X 0 +
          MvPolynomial.C (Polynomial.X (R:=SeedPoly))*MvPolynomial.X 1 -
          MvPolynomial.C ((Polynomial.X (R:=SeedPoly))^2)*MvPolynomial.X 2:=by
        simp[atPhysical2]
       simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero]
       change evPhys (atPhysical2 x r (MvPolynomial.X 0))=sL
       rw[h1]
       simp only[evPhys,map_sub,map_add,map_mul,map_pow,MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X',Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
        Matrix.cons_val_two,Matrix.tail_cons,baseEv,Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C,Polynomial.eval₂_X,RingHom.comp_apply,η]
       have hcr:evalSeedAt z (MvPolynomial.C r)=r:=by simp[evalSeedAt]
       rw[hcr];ring
     · simp[atPhysical2,evPhys]
     · simp[atPhysical2,evPhys]
  exact RingHom.congr_fun hhom P
 rw[←hcomp]
 let Q:=atPhysical2 x r P
 change t^m∣evPhys Q
 rw[Q.as_sum,map_sum]
 apply Finset.dvd_sum
 intro e _
 change t^m∣MvPolynomial.eval₂Hom baseEv ![η,sL.derivative,hasse2 sL] (MvPolynomial.monomial e (Q.coeff e))
 rw[MvPolynomial.eval₂Hom_monomial]
 have he:baseEv (Q.coeff e)= ∑a∈(Q.coeff e).support,
   Polynomial.C (evalSeedAt z ((Q.coeff e).coeff a))*t^a:=by
  dsimp only[baseEv]
  rw[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_eq_sum]
  rfl
 rw[he,Finset.sum_mul]
 apply Finset.dvd_sum
 intro a _
 by_cases hlt:a+3*e 0< m
 · have hzero:(Q.coeff e).coeff a=0:=by
    apply MvPolynomial.ext
    intro u
    simpa[coeffAt2,Q] using hP k e a u hlt
   simp[hzero]
 · have hge:m≤a+3*e 0:=by omega
   have hprod:t^(3*e 0)∣e.prod (fun j n=>(![η,sL.derivative,hasse2 sL] j)^n):=by
    rw[Finsupp.prod_fintype _ _ (by intro j;simp),Fin.prod_univ_three]
    simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
     Matrix.cons_val_two,Matrix.tail_cons]
    rw[pow_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hη (e 0)) _) _
   have hmul:t^(a+3*e 0) ∣
     Polynomial.C (evalSeedAt z ((Q.coeff e).coeff a))*t^a *
      e.prod (fun j n=>(![η,sL.derivative,hasse2 sL] j)^n):=by
    rw[pow_add,mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left (t^a) hprod) _
   exact(pow_dvd_pow t hge).trans hmul
end
end
section
set_option maxHeartbeats 590000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 nam8 seedCoeff_coeff_eq naE7 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
variable{τ:ℕ}
private def LineBound(τ:ℕ)(F:Polynomial (Polynomial Geom))(b:ℕ):Prop:=
 ∀j,(F.coeff j).natDegree≤b+τ*j
private theorem lineBound_mul{F G:Polynomial (Polynomial Geom)}{a b:ℕ}
  (hF:LineBound τ F a)(hG:LineBound τ G b):LineBound τ (F*G) (a+b):=by
 intro j
 rw[Polynomial.coeff_mul]
 apply natDegree_sum_le_of_forall_le
 intro ij hij
 have hsum:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
 refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
 rw[←hsum,Nat.mul_add]
 omega
private theorem lineBound_C(f:Polynomial Geom){a:ℕ}(hf:f.natDegree≤a):
  LineBound τ (Polynomial.C f) a:=by
 intro j
 by_cases h:j=0
 · simpa[h] using hf
 · simp[Polynomial.coeff_C,h]
private theorem lineBound_prod{ι:Type*}(A:Finset ι)
  (f:ι→ Polynomial (Polynomial Geom))(b:ι→ℕ)(hf:∀i∈A,LineBound τ (f i) (b i)):
  LineBound τ (∏i∈A,f i) (∑i∈A,b i):=by
 classical
 induction A using Finset.induction_on with
 | empty=>simpa using lineBound_C (τ:=τ) (1:Polynomial Geom) (a:=0) (by simp)
 | insert i A hi ih=>
  rw[Finset.prod_insert hi,Finset.sum_insert hi]
  exact lineBound_mul (hf i (Finset.mem_insert_self _ _))
   (ih fun k hk=>hf k (Finset.mem_insert_of_mem hk))
private theorem lineBound_pow{f:Polynomial (Polynomial Geom)}{b:ℕ}
  (hf:LineBound τ f b)(n:ℕ):LineBound τ (f^n) (b*n):=by
 induction n with
 | zero=>simpa using lineBound_C (τ:=τ) (1:Polynomial Geom) (a:=0) (by simp)
 | succ n ih=>
  rw[pow_succ,Nat.mul_succ]
  exact lineBound_mul ih hf
theorem line_degree{k:ℕ}(hk:2≤k)(Q:Row 3)(T U:Polynomial Geom)(t:ℕ)
  (hQ:∀a∈Q.support,(Q.coeff a).natDegree + ∑i∈a.support,(k-i.val)*a i≤t)(hT:T.natDegree≤k)(hU:U.natDegree≤k+τ)
  (j:ℕ): ((line Q T U).coeff j).natDegree≤t+τ*j:=by
 let b (i:Fin 3):ℕ:=k-i.val
 let F (i:Fin 3):Polynomial (Polynomial Geom):=
  Polynomial.C (K1_13.jet T i)+Polynomial.C (K1_13.jet U i)*Polynomial.X
 have hF (i:Fin 3):LineBound τ (F i) (b i):=by
  intro j0
  have ht: (K1_13.jet T i).natDegree≤b i:=
   (natDegree_hasseDeriv_le T i.val).trans (Nat.sub_le_sub_right hT _)
  have hu: (K1_13.jet U i).natDegree≤b i+τ:=by
   refine(natDegree_hasseDeriv_le U i.val).trans ((Nat.sub_le_sub_right hU _).trans ?_)
   have hi:=i.isLt
   change k+τ-i.val≤(k-i.val)+τ
   omega
  change ((F i).coeff j0).natDegree≤b i+τ*j0
  rw[show F i=_ from rfl,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul_X]
  by_cases h0:j0=0
  · simpa[h0] using ht
  · by_cases h1:j0=1
    · simpa[h1] using hu
    · simp[h0,h1]
 unfold line
 rw[MvPolynomial.eval₂_eq,Polynomial.finsetSum_coeff]
 apply natDegree_sum_le_of_forall_le
 intro a ha
 have hterm:=lineBound_mul (lineBound_C (Q.coeff a) le_rfl)
  (lineBound_prod a.support (fun i=>F i^a i) (fun i=>b i*a i)
   (fun i _=>lineBound_pow (hF i) (a i))) j
 exact hterm.trans (Nat.add_le_add_right (hQ a ha) _)
end
end
section
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 nam8 seedCoeff_coeff_eq naE7 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
lemma coeff_dvd(F:Polynomial (Polynomial L)){q:Polynomial L}(hq:q≠0)
  (h:∀c:L,q∣F.eval (Polynomial.C c))(j:ℕ):q∣F.coeff j:=by
 by_cases h0:F.coeff j=0
 · rw[h0];exact dvd_zero _
 rw[IsAlgClosed.dvd_iff_roots_le_roots hq h0,Multiset.le_iff_count]
 intro x
 rw[Polynomial.count_roots,Polynomial.count_roots,Polynomial.le_rootMultiplicity_iff h0]
 exact coeff_contact F x _ (fun c=>(Polynomial.pow_rootMultiplicity_dvd q x).trans (h c)) j
abbrev specialize(P:Source2) (z:K):Row 3:=
 MvPolynomial.map (Polynomial.mapRingHom (evalSeedAt z)) P
lemma atJet_eq(P:Source2)(z:K)(T:Polynomial L):
  atJet (specialize P z) T=atL P z T:=by
 change MvPolynomial.eval (jet T) (MvPolynomial.map _ P)=_
 rw[MvPolynomial.eval_map]
 have jets:jet T (n:=3)= ![T,T.derivative,hasse2 T]:=by
  funext i
  fin_cases i<;>simp[jet,hasse2,Polynomial.hasseDeriv_one]
 rw[jets]
 rfl
lemma spread(k:ℕ)(hk:2≤k)(e:Fin 3 →₀ ℕ):
  (∑i∈e.support,(k-i.val)*e i)+jetOrder2 e=grade2 e*k:=by
 change e.sum (fun i a=>(k-i.val)*a)+_=_
 rw[Finsupp.sum_fintype _ _ (by intro i;simp),Fin.sum_univ_three]
 simp only[Fin.val_zero,Fin.val_one,Fin.val_two,Nat.sub_zero,jetOrder2,grade2]
 have h1:=Nat.sub_add_cancel (show 1≤k by omega)
 have h2:=Nat.sub_add_cancel hk
 nlinarith [congrArg (fun x=>x*e 1) h1,congrArg (fun x=>x*e 2) h2]
end
end
section
set_option maxHeartbeats 530000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 nam8 seedCoeff_coeff_eq naE7 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
variable{D w t u A₀ A₁ k W m τ:ℕ}{P:Source2}
lemma degree_row(hP:P∈TriWeightedAmbient D w t u A₀ A₁ k W)(hk:2≤k)
  (z:K)(e:Fin 3 →₀ ℕ)(he:e∈(specialize P z).support):
  ((specialize P z).coeff e).natDegree + ∑i∈e.support,(k-i.val)*e i≤W-1:=by
 rw[MvPolynomial.mem_support_iff,specialize,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom] at he
 rw[specialize,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom]
 set d0:=((P.coeff e).map (evalSeedAt z)).natDegree
 have hnz:((P.coeff e).map (evalSeedAt z)).coeff d0≠0:=
  Polynomial.leadingCoeff_ne_zero.mpr he
 rw[Polynomial.coeff_map] at hnz
 have hne:(P.coeff e).coeff d0≠0:=fun h=>hnz (by rw[h,map_zero])
 have hmem_s:((P.coeff e).coeff d0).support.Nonempty:=MvPolynomial.support_nonempty.mpr hne
 obtain⟨s,hs⟩:=hmem_s
 have hel:triWeightedEligible D w t u A₀ A₁ k W e d0 s:=by
  by_contra hnot;exact MvPolynomial.mem_support_iff.mp hs (hP e d0 s hnot)
 have hb:=hel.2.2
 have hs:=spread k hk e
 omega
lemma loss_degree(hP:P∈TriWeightedAmbient D w t u A₀ A₁ k W)(hk:2≤k)
  (hW:0<W)(z:K){T U:Polynomial L}(hT:T.natDegree≤k)
  (hU:U.natDegree≤k+τ)(j:ℕ):
  ((line (specialize P z) T U).coeff j).natDegree<W+τ*j:=by
 have hq:=line_degree hk _ T U (W-1) (degree_row hP hk z) hT hU j
 omega
lemma mixed_amb(hP:P∈TriWeightedAmbient D w t u A₀ A₁ k W)(a b:ℕ):
  mixed a b P∈TriWeightedAmbient D w t u A₀ A₁ k W:=by
 have each (i:Fin 2) (m:ℕ) (Q:Source2)
   (hq:Q∈TriWeightedAmbient D w t u A₀ A₁ k W):
   (src i)^[m] Q∈TriWeightedAmbient D w t u A₀ A₁ k W:=by
  induction m with
  | zero=>exact hq
  | succ m ih=>
   rw[Function.iterate_succ_apply', ←hasse_seed]
   exact sourceHasse2_mem_triWeightedAmbient _ _ ih
 exact each 1 b _ (each 0 a _ hP)
lemma mixed_phys{word:I→ L}(hP:P∈physical2 word m)(a b:ℕ):
  mixed a b P∈physical2 word m:=by
 have each (i:Fin 2) (r:ℕ) (Q:Source2) (hq:Q∈physical2 word m):
   (src i)^[r] Q∈physical2 word m:=by
  induction r with
  | zero=>exact hq
  | succ m ih=>
   rw[Function.iterate_succ_apply', ←hasse_seed]
   exact np6L _ _ _ _ ih
 exact each 1 b _ (each 0 a _ hP)
end
end
section
set_option maxHeartbeats 650000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 nam8 seedCoeff_coeff_eq naE7 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
variable{D w t u A₀ A₁ k W m τ:ℕ}{P:Source2}
open FrobeniusLocator (locator locator_natDegree locator_monic locator_eval_zero)
variable{word:I→ L}{S T:ℕ}{z:K}{f:Polynomial K}
theorem along(hP:P∈TriWeightedAmbient D w t u A₀ A₁ k W)(hk:2≤k)
  (hW:0<W)(hp:P∈physical2 word S)(hdeg:(liftPoly f).natDegree≤k)
  (hits:Finset I)(hcard:T≤hits.card)
  (hhits:∀j∈hits,(liftPoly f).eval (nodeL j)=word j)
  {H B:Polynomial L}(hH:H≠0)(hB:B≠0)(hnode:∀j,B.eval (nodeL j)≠0)
  (hPole:∀F,H∣F-liftPoly f→B∣atL P z F)
  (hsize:T+H.natDegree+2≤k+τ)
  (hcost:W+τ*m≤S*T+B.natDegree):
  OrderAt (specialize P z) (liftPoly f) (m+1):=by
 obtain⟨A,hsub,hcardA⟩:=Finset.exists_subset_card_eq hcard
 let R:=locator nodeL A
 have hR:R≠0:=(locator_monic nodeL A).ne_zero
 apply order_of_locator_lines _ _ (R*H) (mul_ne_zero hR hH)
 intro V hV j hj
 let U:=R*H*V
 let F:=line (specialize P z) (liftPoly f) U
 have hU:U.natDegree≤k+τ:=by
  have hlen:R.natDegree=T:=(locator_natDegree _ _).trans hcardA
  exact Polynomial.natDegree_mul_le.trans (by
   rw[Polynomial.natDegree_mul hR hH,hlen]
   omega)
 have hA (i:I) (hi:i∈A):
   (Polynomial.X-Polynomial.C (nodeL i))^S∣F.coeff j:=by
  apply coeff_contact F _ _
  intro c
  rw[show F=_ from rfl,eval_line,atJet_eq]
  apply contact_lift hp
  have hzero:R.eval (nodeL i)=0:=locator_eval_zero nodeL A i hi
  simp only[Polynomial.eval_add,Polynomial.eval_smul,U,Polynomial.eval_mul,hzero,zero_mul,
   smul_zero,add_zero]
  exact hhits i (hsub hi)
 have hpole:B∣F.coeff j:=by
  apply coeff_dvd F hB
  intro c
  rw[show F=_ from rfl,eval_line,atJet_eq]
  apply hPole
  rw[add_sub_cancel_left,Algebra.smul_def]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
 change F.coeff j=0
 by_contra hne
 have hjm:j≤ m:=Nat.le_of_lt_succ hj
 have hlt:(F.coeff j).natDegree<S*T+B.natDegree:=
  (loss_degree hP hk hW z hdeg hU j).trans_le
   ((Nat.add_le_add_left (Nat.mul_le_mul_left τ hjm) W).trans hcost)
 obtain⟨q,hq⟩:=hpole
 have hnq:q≠0:=fun e=>hne (by rw[hq,e,mul_zero])
 rw[hq,Polynomial.natDegree_mul hB hnq] at hlt
 have hinj:Function.Injective nodeL:=(algebraMap K L).injective.comp node.injective
 apply hnq
 apply K1_11.eq_zero_of_many_contacts A nodeL hinj S
 · intro i hi
   have cop:IsCoprime (Polynomial.X-Polynomial.C (nodeL i)) B:=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
     rw[Polynomial.dvd_iff_isRoot];exact hnode i)
   exact cop.pow_left.dvd_of_dvd_mul_left (hq ▸ hA i hi)
 · rw[hcardA];omega
end
end
end Koala7054.Contact
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace Koala7054.Contact
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 nam8 seedCoeff_coeff_eq naE7 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
theorem shifted_pole{h Lpole:ℕ}{D:PoleData h}(Crt:CRTLift D)
  (i:Fin 2){P0:Source2}(hP:validAt (D.block i) (singleLift i Crt) Lpole P0)
  {z:K}{S:Polynomial K}(hres:MarkResidues D z S)(F:Polynomial L)
  (hF:D.block i∣F-liftPoly S):
  (D.block i)^Lpole∣atL P0 z F:=by
 have hP0:(MvPolynomial.C (((D.block i).map (algebraMap L SeedField))^Lpole):RawSource2) ∣
   forward2Gen (D.block i) (singleLift i Crt) P0:=by rw[map_pow];exact hP
 have hdvd:(Crt.denominator i).eval (seedPair z i)≠0:=
  Crt.regular i (seedPair z i) (hres i).1
 let evSingle:Polynomial L:=
  ((Crt.denominator i).eval (seedPair z i))⁻¹ •
   (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))
 have hcong:D.block i∣liftPoly S-evSingle:=by
  have hi:=(hres i).2
  have hcop:=(hres i).1
  have hcr:D.block i∣residueAt D i (seedPair z i) *
    (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i)) +
    Polynomial.C ((Crt.denominator i).eval (seedPair z i)*seedPair z i)*D.offset i:=by
   obtain⟨q,hq⟩:=Crt.congruence i
   refine⟨q.map (Polynomial.evalRingHom (seedPair z i)), ?_⟩
   have h1:=congrArg (Polynomial.map (Polynomial.evalRingHom (seedPair z i))) hq
   simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map,Polynomial.map_C] at h1
   have hfix:(Polynomial.evalRingHom (seedPair z i)).comp Polynomial.C=RingHom.id L:=by
    ext a;simp
   simpa[residueAt,hfix] using h1
  have hscaled:D.block i∣residueAt D i (seedPair z i) *
    (Polynomial.C ((Crt.denominator i).eval (seedPair z i))*liftPoly S -
     (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))):=by
   have hmul:=dvd_mul_of_dvd_right hi (Polynomial.C ((Crt.denominator i).eval (seedPair z i)))
   have hsub:=dvd_sub hmul hcr
   have hring:residueAt D i (seedPair z i) *
     (Polynomial.C ((Crt.denominator i).eval (seedPair z i))*liftPoly S -
      (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))) =
     Polynomial.C ((Crt.denominator i).eval (seedPair z i)) *
      (residueAt D i (seedPair z i)*liftPoly S+Polynomial.C (seedPair z i)*D.offset i) -
     (residueAt D i (seedPair z i)*(Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i)) +
      Polynomial.C ((Crt.denominator i).eval (seedPair z i)*seedPair z i)*D.offset i):=by
    rw[map_mul];ring
   rw[hring];exact hsub
  have hmuli:=hcop.symm.dvd_of_dvd_mul_left hscaled
  have hinv:=dvd_mul_of_dvd_right hmuli (Polynomial.C ((Crt.denominator i).eval (seedPair z i))⁻¹)
  have heq:liftPoly S-evSingle =
    Polynomial.C ((Crt.denominator i).eval (seedPair z i))⁻¹ *
     (Polynomial.C ((Crt.denominator i).eval (seedPair z i))*liftPoly S -
      (Crt.numerator i).map (Polynomial.evalRingHom (seedPair z i))):=by
   dsimp only[evSingle]
   rw[Polynomial.smul_eq_C_mul,mul_sub, ←mul_assoc, ←map_mul,inv_mul_cancel₀ hdvd,
    map_one,one_mul]
  rw[heq];exact hinv
 have hcong':D.block i∣F-evSingle:=by
  simpa only[sub_add_sub_cancel] using dvd_add hF hcong
 obtain⟨Q,hQ⟩:=hcong'
 have hsL:F=D.block i*Q+evSingle:=by rw[←hQ,sub_add_cancel]
 let Rz:Subring SeedField:=
  { carrier:={x | ∃a b:SeedPoly,evalSeedAt z b≠0 ∧
     x=algebraMap SeedPoly SeedField a/algebraMap SeedPoly SeedField b}
    mul_mem':=by
     rintro _ _ ⟨a₁,b₁,hb₁,rfl⟩ ⟨a₂,b₂,hb₂,rfl⟩
     exact⟨a₁*a₂,b₁*b₂,by rw[map_mul];exact mul_ne_zero hb₁ hb₂,
      by rw[map_mul,map_mul];ring⟩
    one_mem':=⟨1,1,by simp,by simp⟩
    add_mem':=by
     rintro _ _ ⟨a₁,b₁,hb₁,rfl⟩ ⟨a₂,b₂,hb₂,rfl⟩
     have hb₁':algebraMap SeedPoly SeedField b₁≠0:=fun h=>
      hb₁ (by have:=IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm);simp[this])
     have hb₂':algebraMap SeedPoly SeedField b₂≠0:=fun h=>
      hb₂ (by have:=IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm);simp[this])
     refine⟨a₁*b₂+a₂*b₁,b₁*b₂,by rw[map_mul];exact mul_ne_zero hb₁ hb₂, ?_⟩
     rw[map_add,map_mul,map_mul,map_mul];field_simp [hb₁',hb₂']
    zero_mem':=⟨0,1,by simp,by simp⟩
    neg_mem':=by
     rintro _ ⟨a,b,hb,rfl⟩
     exact⟨-a,b,hb,by rw[map_neg,neg_div]⟩ }
 have hspec_wd (a₁ b₁ a₂ b₂:SeedPoly) (hb₁:evalSeedAt z b₁≠0) (hb₂:evalSeedAt z b₂≠0)
   (heq:algebraMap SeedPoly SeedField a₁/algebraMap SeedPoly SeedField b₁ =
    algebraMap SeedPoly SeedField a₂/algebraMap SeedPoly SeedField b₂):
   evalSeedAt z a₁/evalSeedAt z b₁=evalSeedAt z a₂/evalSeedAt z b₂:=by
  have hb₁':algebraMap SeedPoly SeedField b₁≠0:=fun h=>
   hb₁ (by have:=IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm);simp[this])
  have hb₂':algebraMap SeedPoly SeedField b₂≠0:=fun h=>
   hb₂ (by have:=IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm);simp[this])
  have hmul:algebraMap SeedPoly SeedField (a₁*b₂)=algebraMap SeedPoly SeedField (a₂*b₁):=by
   rw[map_mul,map_mul];exact(div_eq_div_iff hb₁' hb₂').mp heq
  have hpoly:a₁*b₂=a₂*b₁:=IsFractionRing.injective SeedPoly SeedField hmul
  have hev:evalSeedAt z a₁*evalSeedAt z b₂=evalSeedAt z a₂*evalSeedAt z b₁:=by
   simpa[map_mul] using congrArg (evalSeedAt z) hpoly
  exact(div_eq_div_iff hb₁ hb₂).mpr hev
 let specZ:Rz →+* L:=
  { toFun:=fun x=>evalSeedAt z x.2.choose/evalSeedAt z x.2.choose_spec.choose
    map_one':=by
     have h:=hspec_wd _ _ 1 1 (one_mem Rz).choose_spec.choose_spec.1 (by simp)
      ((one_mem Rz).choose_spec.choose_spec.2.symm.trans (by simp))
     simpa using h
    map_mul':=fun x y=>by
     have h:=hspec_wd _ _ (x.2.choose*y.2.choose)
      (x.2.choose_spec.choose*y.2.choose_spec.choose)
      (mul_mem x.2 y.2).choose_spec.choose_spec.1
      (by rw[map_mul];exact mul_ne_zero x.2.choose_spec.choose_spec.1 y.2.choose_spec.choose_spec.1)
      ((mul_mem x.2 y.2).choose_spec.choose_spec.2.symm.trans (by
       have hx:=x.2.choose_spec.choose_spec.2
       have hy:=y.2.choose_spec.choose_spec.2
       calc (x:SeedField)*(y:SeedField)
         = (algebraMap SeedPoly SeedField x.2.choose/algebraMap SeedPoly SeedField x.2.choose_spec.choose) *
          (algebraMap SeedPoly SeedField y.2.choose/algebraMap SeedPoly SeedField y.2.choose_spec.choose):=
           congrArg₂ (· * ·) hx hy
        _=_:=by rw[map_mul,map_mul];ring))
     simpa[map_mul,div_mul_div_comm] using h
    map_zero':=by
     have h:=hspec_wd _ _ 0 1 (zero_mem Rz).choose_spec.choose_spec.1 (by simp)
      ((zero_mem Rz).choose_spec.choose_spec.2.symm.trans (by simp))
     simpa using h
    map_add':=fun x y=>by
     have hb₁:=x.2.choose_spec.choose_spec.1
     have hb₂:=y.2.choose_spec.choose_spec.1
     have hb₁':algebraMap SeedPoly SeedField x.2.choose_spec.choose≠0:=fun h=>
      hb₁ (by have:=IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm);simp[this])
     have hb₂':algebraMap SeedPoly SeedField y.2.choose_spec.choose≠0:=fun h=>
      hb₂ (by have:=IsFractionRing.injective SeedPoly SeedField (h.trans (map_zero _).symm);simp[this])
     have h:=hspec_wd _ _
      (x.2.choose*y.2.choose_spec.choose+y.2.choose*x.2.choose_spec.choose)
      (x.2.choose_spec.choose*y.2.choose_spec.choose)
      (add_mem x.2 y.2).choose_spec.choose_spec.1
      (by rw[map_mul];exact mul_ne_zero hb₁ hb₂)
      ((add_mem x.2 y.2).choose_spec.choose_spec.2.symm.trans (by
       have hx:=x.2.choose_spec.choose_spec.2
       have hy:=y.2.choose_spec.choose_spec.2
       calc (x:SeedField)+(y:SeedField)
         = (algebraMap SeedPoly SeedField x.2.choose/algebraMap SeedPoly SeedField x.2.choose_spec.choose) +
          (algebraMap SeedPoly SeedField y.2.choose/algebraMap SeedPoly SeedField y.2.choose_spec.choose):=
           congrArg₂ (· + ·) hx hy
        _=_:=by rw[map_add,map_mul,map_mul,map_mul];field_simp [hb₁',hb₂']))
     rw[h,map_add,map_mul,map_mul,map_mul];field_simp [hb₁,hb₂] }
 let toRzSeed:SeedPoly →+* Rz:=
  { toFun:=fun a=>⟨algebraMap SeedPoly SeedField a,⟨a,1,by simp,by simp⟩⟩
    map_one':=by apply Subtype.ext;simp
    map_mul':=fun _ _=>by apply Subtype.ext;simp
    map_zero':=by apply Subtype.ext;simp
    map_add':=fun _ _=>by apply Subtype.ext;simp }
 let toRzL:L →+* Rz:=toRzSeed.comp MvPolynomial.C
 have hspec_alg (a:SeedPoly):specZ (toRzSeed a)=evalSeedAt z a:=by
  have h:=hspec_wd _ _ a 1 (toRzSeed a).2.choose_spec.choose_spec.1 (by simp)
   ((toRzSeed a).2.choose_spec.choose_spec.2.symm.trans (by simp[toRzSeed]))
  change evalSeedAt z _/evalSeedAt z _=evalSeedAt z a
  simpa using h
 have hspec_L (c:L):specZ (toRzL c)=c:=by
  simpa[toRzL,evalSeedAt] using hspec_alg (MvPolynomial.C c)
 have hden_mem:(seedInField i (Crt.denominator i))⁻¹∈Rz:=by
  refine⟨1,(Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i), ?_, ?_⟩
  · rw[evalSeedAt,Polynomial.hom_eval₂]
    have h1:(MvPolynomial.aeval (seedPair z)).toRingHom.comp MvPolynomial.C=RingHom.id L:=by
     ext c;simp
    have h2:(MvPolynomial.aeval (seedPair z)).toRingHom (MvPolynomial.X i:SeedPoly)=seedPair z i:=by
     simp
    rw[h1,h2];exact hdvd
  · rw[map_one,one_div];congr 1
    rw[seedInField,Polynomial.aeval_def,Polynomial.hom_eval₂]
    have hcomp:(algebraMap SeedPoly SeedField).comp MvPolynomial.C=algebraMap L SeedField:=by
     ext c;exact(IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
    rw[hcomp]
 let HRz:Polynomial Rz:=(D.block i).map toRzL
 let liftRz:Polynomial Rz:=
  (⟨(seedInField i (Crt.denominator i))⁻¹,hden_mem⟩:Rz) •
   (Crt.numerator i).map (Polynomial.eval₂RingHom toRzL (toRzSeed (MvPolynomial.X i)))
 have hHRz_map:HRz.map Rz.subtype=(D.block i).map (algebraMap L SeedField):=by
  rw[Polynomial.map_map]
  apply congrArg (fun φ:L →+* SeedField=>(D.block i).map φ)
  ext c;exact(IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
 have hHRz_spec:HRz.map specZ=D.block i:=by
  rw[Polynomial.map_map,show specZ.comp toRzL=RingHom.id L from RingHom.ext hspec_L,Polynomial.map_id]
 have hliftRz_map:liftRz.map Rz.subtype=singleLift i Crt:=by
  simp only[liftRz,singleLift,Polynomial.map_smul,Polynomial.map_map]
  congr 1
  exact congrArg (fun φ:Polynomial L →+* SeedField=>(Crt.numerator i).map φ) (RingHom.ext fun f=>by
   change Rz.subtype (f.eval₂ toRzL (toRzSeed (MvPolynomial.X i)))=seedInField i f
   rw[Polynomial.hom_eval₂,seedInField,Polynomial.aeval_def];rfl)
 have hliftRz_spec:liftRz.map specZ=evSingle:=by
  simp only[liftRz,evSingle,Polynomial.map_smul,Polynomial.map_map]
  congr 1
  · have hsf:seedInField i (Crt.denominator i) =
      algebraMap SeedPoly SeedField ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i)):=by
     rw[seedInField,Polynomial.aeval_def,Polynomial.hom_eval₂]
     have hcomp:(algebraMap SeedPoly SeedField).comp MvPolynomial.C=algebraMap L SeedField:=by
      ext c;exact(IsScalarTower.algebraMap_apply L SeedPoly SeedField c).symm
     rw[hcomp]
    have hev:evalSeedAt z ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i)) =
      (Crt.denominator i).eval (seedPair z i):=by
     rw[evalSeedAt,Polynomial.hom_eval₂]
     have h1:(MvPolynomial.aeval (seedPair z)).toRingHom.comp MvPolynomial.C=RingHom.id L:=by
      ext c;simp
     have h2:(MvPolynomial.aeval (seedPair z)).toRingHom (MvPolynomial.X i:SeedPoly)=seedPair z i:=by
      simp
     rw[h1,h2];rfl
    have h1:=hspec_wd _ _ 1 ((Crt.denominator i).eval₂ MvPolynomial.C (MvPolynomial.X i))
     hden_mem.choose_spec.choose_spec.1 (by rw[hev];exact hdvd)
     (hden_mem.choose_spec.choose_spec.2.symm.trans (by rw[hsf,map_one,one_div]))
    change evalSeedAt z _/evalSeedAt z _=_
    simpa[hev] using h1
  · exact congrArg (fun φ:Polynomial L →+* L=>(Crt.numerator i).map φ) (RingHom.ext fun f=>by
     change specZ (f.eval₂ toRzL (toRzSeed (MvPolynomial.X i)))=f.eval (seedPair z i)
     rw[Polynomial.hom_eval₂]
     have h1:specZ.comp toRzL=RingHom.id L:=RingHom.ext hspec_L
     have h2:specZ (toRzSeed (MvPolynomial.X i))=seedPair z i:=by
      simpa[toRzSeed,evalSeedAt] using hspec_alg (MvPolynomial.X i)
     rw[h1,h2];rfl)
 let PRz:MvPolynomial (Fin 3) (Polynomial Rz):=
  forward2Raw HRz liftRz (MvPolynomial.map (Polynomial.mapRingHom toRzSeed) P0)
 have hPRz_map:MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) PRz =
   forward2Gen (D.block i) (singleLift i Crt) P0:=by
  have hhom:((MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)).comp
     ((forward2Raw HRz liftRz).toRingHom.comp (MvPolynomial.map (Polynomial.mapRingHom toRzSeed)))) =
    (forward2Gen (D.block i) (singleLift i Crt)).toRingHom:=by
   apply MvPolynomial.ringHom_ext
   · intro p
     rw[RingHom.comp_apply,RingHom.comp_apply,MvPolynomial.map_C]
     change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)
       (forward2Raw HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) p))) =
      forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.C p)
     have h1:forward2Raw HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) p)) =
       MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) p):=by
      unfold forward2Raw;rw[MvPolynomial.aeval_C];rfl
     have h2:forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.C p) =
       MvPolynomial.C (p.map (algebraMap SeedPoly SeedField)):=by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p)=_;rw[MvPolynomial.eval₂Hom_C];rfl
     rw[h1,h2,MvPolynomial.map_C]
        -- Compare just the coefficient maps before applying the constant embedding.
     refine congrArg (MvPolynomial.C (σ:=Fin 3) (R:=Polynomial SeedField)) ?_
     rw[Polynomial.coe_mapRingHom,Polynomial.coe_mapRingHom,Polynomial.map_map]
     rfl
   · intro j
     rw[RingHom.comp_apply,RingHom.comp_apply,MvPolynomial.map_X]
     change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype)
       (forward2Raw HRz liftRz (MvPolynomial.X j)) =
      forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X j)
     fin_cases j
     · change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) (forward2Raw HRz liftRz (MvPolynomial.X 0)) =
        forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 0)
       have h1:forward2Raw HRz liftRz (MvPolynomial.X 0) =
         MvPolynomial.C HRz*MvPolynomial.X 0+MvPolynomial.C liftRz:=by
        unfold forward2Raw;rw[MvPolynomial.aeval_X];rfl
       have h2:forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 0) =
         MvPolynomial.C ((D.block i).map (algebraMap L SeedField))*MvPolynomial.X 0 +
          MvPolynomial.C (singleLift i Crt):=by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
       rw[h1,h2,map_add,map_mul,MvPolynomial.map_C,MvPolynomial.map_C,MvPolynomial.map_X,
        Polynomial.coe_mapRingHom,hHRz_map,hliftRz_map]
     · change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) (forward2Raw HRz liftRz (MvPolynomial.X 1)) =
        forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 1)
       have h1:forward2Raw HRz liftRz (MvPolynomial.X 1) =
         MvPolynomial.C HRz*MvPolynomial.X 1+MvPolynomial.C HRz.derivative*MvPolynomial.X 0 +
          MvPolynomial.C liftRz.derivative:=by
        unfold forward2Raw;rw[MvPolynomial.aeval_X];rfl
       have h2:forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 1) =
         MvPolynomial.C ((D.block i).map (algebraMap L SeedField))*MvPolynomial.X 1 +
          MvPolynomial.C ((D.block i).map (algebraMap L SeedField)).derivative*MvPolynomial.X 0 +
          MvPolynomial.C (singleLift i Crt).derivative:=by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
       rw[h1,h2,map_add,map_add,map_mul,map_mul,MvPolynomial.map_C,MvPolynomial.map_C,
        MvPolynomial.map_C,MvPolynomial.map_X,MvPolynomial.map_X,Polynomial.coe_mapRingHom,
        ←Polynomial.derivative_map, ←Polynomial.derivative_map,hHRz_map,hliftRz_map]
     · change MvPolynomial.map (Polynomial.mapRingHom Rz.subtype) (forward2Raw HRz liftRz (MvPolynomial.X 2)) =
        forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 2)
       have h1:forward2Raw HRz liftRz (MvPolynomial.X 2) =
         MvPolynomial.C HRz*MvPolynomial.X 2+MvPolynomial.C HRz.derivative*MvPolynomial.X 1 +
          MvPolynomial.C (hasse2 HRz)*MvPolynomial.X 0+MvPolynomial.C (hasse2 liftRz):=by
        unfold forward2Raw;rw[MvPolynomial.aeval_X];rfl
       have h2:forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.X 2) =
         MvPolynomial.C ((D.block i).map (algebraMap L SeedField))*MvPolynomial.X 2 +
          MvPolynomial.C ((D.block i).map (algebraMap L SeedField)).derivative*MvPolynomial.X 1 +
          MvPolynomial.C (hasse2 ((D.block i).map (algebraMap L SeedField)))*MvPolynomial.X 0 +
          MvPolynomial.C (hasse2 (singleLift i Crt)):=by
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
       rw[h1,h2,map_add,map_add,map_add,map_mul,map_mul,map_mul,MvPolynomial.map_C,
        MvPolynomial.map_C,MvPolynomial.map_C,MvPolynomial.map_C,MvPolynomial.map_X,
        MvPolynomial.map_X,MvPolynomial.map_X,Polynomial.coe_mapRingHom,
        ←Polynomial.derivative_map, ←hasse2_map, ←hasse2_map,hHRz_map,hliftRz_map]
  exact RingHom.congr_fun hhom P0
 have hHRz_monic:(HRz^Lpole).Monic:=((D.monic i).map toRzL).pow Lpole
 have hdvd_Rz:MvPolynomial.C (HRz^Lpole)∣PRz:=by
  have hcoeff:∀e,HRz^Lpole∣PRz.coeff e:=by
   intro e
   obtain⟨W0,hW0⟩:=hP0
   have hsf:((D.block i).map (algebraMap L SeedField))^Lpole∣(forward2Gen (D.block i) (singleLift i Crt) P0).coeff e:=by
    rw[hW0,MvPolynomial.coeff_C_mul];exact dvd_mul_right _ _
   rw[←hPRz_map,MvPolynomial.coeff_map] at hsf
   have hrem:(PRz.coeff e) %ₘ (HRz^Lpole)=0:=by
    apply Polynomial.map_injective Rz.subtype Subtype.val_injective
    rw[Polynomial.map_zero,Polynomial.map_modByMonic _ hHRz_monic,Polynomial.map_pow,hHRz_map]
    exact(Polynomial.modByMonic_eq_zero_iff_dvd (((D.monic i).map (algebraMap L SeedField)).pow Lpole)).mpr hsf
   exact(Polynomial.modByMonic_eq_zero_iff_dvd hHRz_monic).mp hrem
  refine⟨∑e∈PRz.support,MvPolynomial.monomial e ((PRz.coeff e) /ₘ (HRz^Lpole)), ?_⟩
  apply MvPolynomial.ext;intro e
  rw[MvPolynomial.coeff_C_mul,MvPolynomial.coeff_sum]
  simp only[MvPolynomial.coeff_monomial,Finset.sum_ite_eq',MvPolynomial.mem_support_iff]
  split_ifs with he
  · have hd:=(Polynomial.modByMonic_eq_zero_iff_dvd hHRz_monic).mpr (hcoeff e)
    have hdiv:=Polynomial.modByMonic_add_div (PRz.coeff e) (HRz^Lpole)
    rw[hd,zero_add] at hdiv;exact hdiv.symm
  · simp[show PRz.coeff e=0 by simpa using he]
 let evQ:MvPolynomial (Fin 3) (Polynomial Rz) →+* Polynomial L:=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom specZ) ![Q,Q.derivative,hasse2 Q]
 have hevQ_PRz:evQ PRz=atL P0 z F:=by
  have hhom:evQ.comp ((forward2Raw HRz liftRz).toRingHom.comp
     (MvPolynomial.map (Polynomial.mapRingHom toRzSeed))) =
    MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
     ![F,(F).derivative,hasse2 (F)]:=by
   apply MvPolynomial.ringHom_ext
   · intro f
     rw[RingHom.comp_apply,RingHom.comp_apply,MvPolynomial.map_C]
     have h1:forward2Raw HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f)) =
       MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f):=by
      unfold forward2Raw;rw[MvPolynomial.aeval_C];rfl
     change evQ (forward2Raw HRz liftRz (MvPolynomial.C ((Polynomial.mapRingHom toRzSeed) f))) =
      MvPolynomial.eval₂Hom (Polynomial.mapRingHom (evalSeedAt z))
       ![F,(F).derivative,hasse2 (F)] (MvPolynomial.C f)
     rw[h1,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_C,Polynomial.coe_mapRingHom,
      Polynomial.coe_mapRingHom,Polynomial.coe_mapRingHom,Polynomial.map_map]
     exact congrArg (fun φ:SeedPoly →+* L=>f.map φ) (RingHom.ext fun a=>hspec_alg a)
   · intro j
     fin_cases j
     · simp[forward2Raw,evQ,hHRz_spec,hliftRz_spec,hsL]
     · simp[forward2Raw,evQ, ←Polynomial.derivative_map,hHRz_spec,hliftRz_spec,hsL,
        Polynomial.derivative_add,Polynomial.derivative_mul];ring
     · simp[forward2Raw,evQ, ←Polynomial.derivative_map, ←hasse2_map,hHRz_spec,
        hliftRz_spec,hsL,hasse2_add,hasse2_mul]
  exact RingHom.congr_fun hhom P0
 rw[←hevQ_PRz]
 have hd:=map_dvd evQ hdvd_Rz
 simpa[evQ,Polynomial.map_pow,hHRz_spec] using hd
end
end
section
set_option maxHeartbeats 700000
set_option maxRecDepth 14000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 nam8 seedCoeff_coeff_eq naE7 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open K1_13 (Geom Row jet OrderAt atJet)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
variable{D w t u A₀ A₁ k W m τ:ℕ}{P:Source2}
open FrobeniusLocator (locator locator_natDegree locator_monic locator_eval_zero)
variable{word:I→ L}{S T:ℕ}{z:K}{f:Polynomial K}
variable{h a b g n v:ℕ}{Dpole:PoleData h}{Crt:CRTLift Dpole}
theorem two_cost(n h a b:ℕ):
  2*h*n≤(n-3*a)*h+(n-3*b)*h+3*h*(a+b):=by
 have h₀:=Nat.mul_le_mul_right h (show n≤(n-3*a)+3*a by omega)
 have h₁:=Nat.mul_le_mul_right h (show n≤(n-3*b)+3*b by omega)
 nlinarith
theorem two_order{r l G:ℕ}
  (hP:P∈TriWeightedAmbient D w t u A₀ A₁ k W)(hk:2≤k)
  (hW:0<W)(hp:P∈physical2 word S)(hdeg:(liftPoly f).natDegree≤k)
  (hits:Finset I)(hcard:T≤hits.card)
  (hhits:∀j∈hits,(liftPoly f).eval (nodeL j)=word j)
  (hres:MarkResidues Dpole z f)(hnode:∀i j,(Dpole.block i).eval (nodeL j)≠0)
  (h0:P∈singleBlockPoleSliceSpace Crt 0 n g)
  (h1:P∈singleBlockPoleSliceSpace Crt 1 n G)
  (hr:r≤g)(hl:l≤G)
  (hsize:T+2*h+2≤k+τ)
  (hbase:W+v≤S*T+2*h*n)
  (hcost:τ*m+3*h*(a+b)≤v):
  OrderAt (specialize (mixed a b (mixed r l P)) z) (liftPoly f) (m+1):=by
 let H:=poleProduct Dpole
 let B:=Dpole.block 0^(n-3*a)*Dpole.block 1^(n-3*b)
 have m0:=(Dpole.monic 0).ne_zero
 have m1:=(Dpole.monic 1).ne_zero
 have hH:H≠0:=mul_ne_zero m0 m1
 have hB:B≠0:=mul_ne_zero (pow_ne_zero _ m0) (pow_ne_zero _ m1)
 apply along (τ:=τ) (mixed_amb (mixed_amb hP r l) a b) hk hW (mixed_phys (mixed_phys hp r l) a b) hdeg hits hcard hhits hH hB
 · intro j
   rw[show B=_ from rfl,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_pow]
   exact mul_ne_zero (pow_ne_zero _ (hnode 0 j)) (pow_ne_zero _ (hnode 1 j))
 · intro F hF
   apply(Dpole.coprime.pow (m:=n-3*a) (n:=n-3*b)).mul_dvd
   · exact shifted_pole Crt 0 (first_high h0 hr l a b) hres F ((dvd_mul_right _ _).trans hF)
   · exact shifted_pole Crt 1 (second_high h1 hl r a b) hres F ((dvd_mul_left _ _).trans hF)
 · change T+(Dpole.block 0*Dpole.block 1).natDegree+2≤k+τ
   rw[Polynomial.natDegree_mul m0 m1,
    Dpole.degree 0,Dpole.degree 1];omega
 · rw[show B=_ from rfl,Polynomial.natDegree_mul (pow_ne_zero _ m0) (pow_ne_zero _ m1),
    Polynomial.natDegree_pow,Polynomial.natDegree_pow,Dpole.degree 0,Dpole.degree 1]
   have:=two_cost n h a b
   omega
end
end
end Koala7054.Contact
end
section
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical
variable{R:Type} [CommRing R]
def JetD(x y z:R):RingDeriv (Triple R):=
 plusD (linD (MvPolynomial.C x) (partialD 0))
  (plusD (linD (MvPolynomial.C y) (partialD 1)) (linD (MvPolynomial.C z) (partialD 2)))
lemma jetD_C(x y z c:R):JetD x y z (MvPolynomial.C c)=0:=by
 simp[JetD,plusD_eq,linD_eq,partialD_val]
lemma jetD_X(x y z:R)(i:Fin 3):
  JetD x y z (MvPolynomial.X i)=MvPolynomial.C (![x,y,z] i):=by
 fin_cases i<;>simp[JetD,plusD_eq,linD_eq,partialD_val,MvPolynomial.pderiv_X,Pi.single_apply]
lemma jetD_tri(x y z a b c l m n:R)(i:Fin 3):
  JetD x y z (triMap a b c l m n i)=MvPolynomial.C
   (![a*x,a*y+b*x,a*z+b*y+c*x] i):=by
 fin_cases i<;>simp[triMap,RingDeriv.leibniz,jetD_X,jetD_C]
lemma coeffDeriv_C(D:RingDeriv R)(a:R):
  polyCoeffDeriv D (Polynomial.C a)=Polynomial.C (D a):=by
 ext i
 simp only[polyCoeffDeriv_coeff,Polynomial.coeff_C]
 split_ifs<;>simp
lemma coeffDeriv_hasse(D:RingDeriv R)(i:ℕ)(f:Polynomial R):
  polyCoeffDeriv D (Polynomial.hasseDeriv i f)=Polynomial.hasseDeriv i (polyCoeffDeriv D f):=by
 have hnat (n:ℕ):D (n:R)=0:=by
  induction n with
  | zero=>simp
  | succ n ih=>simp[ih]
 ext j
 simp only[polyCoeffDeriv_coeff,Polynomial.hasseDeriv_coeff,D.leibniz,hnat,mul_zero,add_zero]
abbrev ambient(U:Polynomial L):=U.map (algebraMap L SeedPoly)
abbrev tangent(U:Polynomial L):RingDeriv Source2:=
 JetD (ambient U) (ambient U.derivative) (ambient (hasse2 U))
def seed(a:SeedPoly):Source2:=MvPolynomial.C (Polynomial.C a)
def adjust(i:Fin 2)(a:SeedPoly)(U:Polynomial L):RingDeriv Source2:=
 plusD (tangent U) (linD (seed a) (src i))
abbrev dS(i:Fin 2):RingDeriv (Polynomial SeedField):=
 polyCoeffDeriv (liftDerivFrac (seedD i))
lemma dS_block(i:Fin 2)(H:Polynomial L):dS i (block H)=0:=by
 ext n
 rw[polyCoeffDeriv_coeff,block,Polynomial.coeff_map,Polynomial.coeff_zero,
  IsScalarTower.algebraMap_apply L SeedPoly SeedField,liftDerivFrac_alg,
  MvPolynomial.algebraMap_eq,seedD_const,map_zero]
lemma varyD_X{ι:Type}(D:RingDeriv R)(i:ι):
  varyD D (MvPolynomial.X i)=0:=by
 ext d
 rw[varyD_coeff,MvPolynomial.coeff_X,MvPolynomial.coeff_zero]
 split_ifs<;>simp
abbrev scalar(a:SeedPoly):Polynomial SeedField:=Polynomial.C (algebraMap SeedPoly SeedField a)
lemma shift_ambient(H:Polynomial L)(G:Polynomial SeedField)(U:Polynomial L):
  shift H G (MvPolynomial.C (ambient U))=MvPolynomial.C (block U):=by
 rw[shift_C,ambient,Polynomial.map_map]
 have he:(algebraMap SeedPoly SeedField).comp (algebraMap L SeedPoly)=algebraMap L SeedField:=
  RingHom.ext fun a=>(IsScalarTower.algebraMap_apply L SeedPoly SeedField a).symm
 rw[he]
lemma shift_seed(H:Polynomial L)(G:Polynomial SeedField)(a:SeedPoly):
  shift H G (seed a)=MvPolynomial.C (scalar a):=by
 rw[seed,shift_C,Polynomial.map_C]
lemma outD_tri(i:Fin 2)(H:Polynomial L)(G:Polynomial SeedField)(j:Fin 3):
  outD i (shift H G (MvPolynomial.X j))=MvPolynomial.C
   (![dS i G,(dS i G).derivative,hasse2 (dS i G)] j):=by
 have hd (P:Polynomial SeedField):dS i P.derivative=(dS i P).derivative:=by
  simpa only[Polynomial.hasseDeriv_one] using coeffDeriv_hasse (liftDerivFrac (seedD i)) 1 P
 have hh (P:Polynomial SeedField):dS i (hasse2 P)=hasse2 (dS i P):=
  coeffDeriv_hasse _ 2 P
 have hc (P:Polynomial SeedField):outD i (MvPolynomial.C P)=MvPolynomial.C (dS i P):=
  varyD_C _ _
 have hx (k:Fin 3):outD i (MvPolynomial.X k)=0:=varyD_X _ _
 have hz:hasse2 (0:Polynomial SeedField)=0:=map_zero (Polynomial.hasseDeriv 2)
 rw[shift_X]
 fin_cases j<;>simp[triMap,RingDeriv.leibniz,hc,hx,hd,hh,dS_block,hz]
lemma adjust_transfer(i:Fin 2)(a:SeedPoly)(H U T:Polynomial L)(G:Polynomial SeedField)
  (x y z:Polynomial SeedField)
  (he:block H*x=block T*(block U-scalar a*dS i G))
  (hf:block H*y+(block H).derivative*x =
   block T*(block U.derivative-scalar a*(dS i G).derivative))
  (hg:block H*z+(block H).derivative*y+hasse2 (block H)*x =
   block T*(block (hasse2 U)-scalar a*hasse2 (dS i G))):
  ∃E:RingDeriv RawSource2,
   (∀K:Polynomial L,E (MvPolynomial.C (block K))=0) ∧
   ∀P,MvPolynomial.C (block T)*shift H G (adjust i a U P)=E (shift H G P):=by
 let E:=plusD (JetD x y z) (linD (MvPolynomial.C (block T)*MvPolynomial.C (scalar a)) (outD i))
 refine⟨E,fun K=>by simp[E,plusD_eq,linD_eq,jetD_C,outD_block],?_⟩
 refine transfer (shift H G) (adjust i a U) E (MvPolynomial.C (block T)) ?_ ?_
 · intro c
   have hs:shift H G (src i (MvPolynomial.C c))= outD i (shift H G (MvPolynomial.C c)):=by
    rw[src,varyD_C,shift_C,shift_C,outD,varyD_C,
     varyD_map (seedD i) _ (liftDerivFrac_alg (seedD i))]
   rw[adjust,plusD_eq,linD_eq,tangent,jetD_C,zero_add,map_mul,hs,shift_seed,shift_C]
   simp[E,plusD_eq,linD_eq,jetD_C,mul_assoc]
 · intro j
   have hi:src i (MvPolynomial.X j)=0:=varyD_X _ _
   unfold E
   rw[adjust,plusD_eq,linD_eq,hi,mul_zero,add_zero,tangent,jetD_X,
    plusD_eq,linD_eq,outD_tri,shift_X,jetD_tri]
   have hz {A:Type} (x y z:A): ![x,y,z] ⟨0,by decide⟩=x:=rfl
   have ho {A:Type} (x y z:A): ![x,y,z] ⟨1,by decide⟩=y:=rfl
   have ht {A:Type} (x y z:A): ![x,y,z] ⟨2,by decide⟩=z:=rfl
   fin_cases j<;>simp only[hz,ho,ht] <;>
    rw[shift_ambient]<;>first | rw[he] | rw[hf] | rw[hg]
   all_goals simp only[map_mul,map_sub];ring
def protectedAt(H:Polynomial L)(G:Polynomial SeedField)(n:ℕ)
  (T:Polynomial L)(P:Source2):=
 MvPolynomial.C (block H)^n∣MvPolynomial.C (block T)*shift H G P
lemma protectedAt.start{H:Polynomial L}{G:Polynomial SeedField}{n:ℕ}{P:Source2}
  (h:validAt H G n P):protectedAt H G n 1 P:=by
 unfold protectedAt
 simpa[block,validAt] using h
lemma protectedAt.iter{H T K:Polynomial L}{G:Polynomial SeedField}{n:ℕ}
  {P:Source2}(h:protectedAt H G n K P)
  {D:RingDeriv Source2}{E:RingDeriv RawSource2}
  (hf:∀R:Polynomial L,E (MvPolynomial.C (block R))=0)
  (he:∀P,MvPolynomial.C (block T)*shift H G (D P)=E (shift H G P))(m:ℕ):
  protectedAt H G n (K*T^m) (D^[m] P):=by
 induction m with
 | zero=>simpa using h
 | succ m ih=>
  have hh:=dvd_diff E (hf H) ih
  rw[E.leibniz,hf,←he,mul_zero,add_zero,←mul_assoc] at hh
  rw[Function.iterate_succ_apply',protectedAt]
  simpa only[pow_succ,←mul_assoc,block,Polynomial.map_mul,map_mul] using hh
end
end Atlas71.Lift
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical
variable{H K₀ M U T R D:Polynomial L}{G:Polynomial SeedField}{n:ℕ}
variable{P:Source2}{i:Fin 2}{a:SeedPoly}
/-- Preserve the factor M of H when the seed and the jet agree there. -/
lemma protectedAt.move(h:protectedAt H G n T P)
  (hH:H=M*K₀)(ha:block M∣block U-scalar a*dS i G)(j:ℕ):
  protectedAt H G n (T*(K₀^3)^j) ((adjust i a U)^[j] P):=by
 obtain⟨N,hN⟩:=ha
 have hN₁:block U.derivative-scalar a*(dS i G).derivative =
   block M*N.derivative+(block M).derivative*N:=by
  have he:=congrArg Polynomial.derivative hN
  rw[map_sub,Polynomial.derivative_mul,scalar,Polynomial.derivative_C,
   zero_mul,zero_add,Polynomial.derivative_mul,block,Polynomial.derivative_map] at he
  exact he.trans (add_comm _ _)
 have hN₂:block (hasse2 U)-scalar a*hasse2 (dS i G) =
   block M*hasse2 N+(block M).derivative*N.derivative+hasse2 (block M)*N:=by
  have he:=congrArg hasse2 hN
  rw[show ∀x y:Polynomial SeedField,hasse2 (x-y)=hasse2 x-hasse2 y
   from fun x y=>map_sub (Polynomial.hasseDeriv 2) x y,hasse2_mul,scalar,
   Polynomial.derivative_C,hasse2_C,zero_mul,add_zero,zero_mul,add_zero,hasse2_mul,
   block,hasse2_map] at he
  exact he
 let k:=block K₀
 let x:=k^2*N
 let y:=k^2*N.derivative-k*k.derivative*N
 let z:=k^2*hasse2 N-k*k.derivative*N.derivative+(k.derivative^2-k*hasse2 k)*N
 have hd:block H=block M*k:=by rw[hH];exact Polynomial.map_mul _
 have ht:block (K₀^3)=k^3:=Polynomial.map_pow _ _
 have hh:block H*x=block (K₀^3)*(block U-scalar a*dS i G):=by
  rw[hd,ht,hN]
  unfold x
  ring
 have hh₁:block H*y+(block H).derivative*x =
   block (K₀^3)*(block U.derivative-scalar a*(dS i G).derivative):=by
  rw[hd,ht,hN₁,Polynomial.derivative_mul]
  unfold x y
  ring
 have hh₂:block H*z+(block H).derivative*y+hasse2 (block H)*x =
   block (K₀^3)*(block (hasse2 U)-scalar a*hasse2 (dS i G)):=by
  rw[hd,ht,hN₂,Polynomial.derivative_mul,hasse2_mul]
  unfold x y z
  ring
 obtain⟨_,he,hf⟩:=adjust_transfer i a H U (K₀^3) G x y z hh hh₁ hh₂
 exact h.iter he hf j
/-- R clears the logarithmic derivatives. Its degree controls the seed cost. -/
structure Clears(H R:Polynomial L):Prop where
 regular:H≠0
 first:H∣R*H.derivative
 second:H∣R^2*hasse2 H
lemma protectedAt.seed_step(h:protectedAt H G n T P)
  (hc:Clears H R)(i:Fin 2)(j:ℕ):
  protectedAt H G n (T*(H*R^2)^j) ((src i)^[j] P):=by
 obtain⟨B,hB⟩:=hc.first
 obtain⟨C,hC⟩:=hc.second
 let r:=block R
 let b:=block B
 let c:=block C
 have h₁:r*(block H).derivative=block H*b:=by
  rw[block,Polynomial.derivative_map]
  simpa only[r,b,block,Polynomial.map_mul] using congrArg block hB
 have h₂:r^2*hasse2 (block H)=block H*c:=by
  rw[block,hasse2_map]
  simpa only[r,c,block,Polynomial.map_mul,Polynomial.map_pow] using congrArg block hC
 have ht:block (H*R^2)=block H*r^2:=by simp[block,r,Polynomial.map_mul,Polynomial.map_pow]
 let F:=dS i G
 let x:= -(r^2*F)
 let y:= -(r^2*F.derivative-r*b*F)
 let z:= -(r^2*hasse2 F-r*b*F.derivative+(b^2-c)*F)
 have hs:scalar 1=1:=by simp[scalar]
 have hz:block 0=0:=by simp[block]
 have hz':hasse2 (0:Polynomial L)=0:=map_zero (Polynomial.hasseDeriv 2)
 have ha:block H*x=block (H*R^2)*(block 0-scalar 1*dS i G):=by
  rw[ht,hz,hs]
  unfold x F
  ring
 have hb:block H*y+(block H).derivative*x =
   block (H*R^2)*(block (0:Polynomial L).derivative-scalar 1*(dS i G).derivative):=by
  rw[ht,map_zero,hz,hs]
  unfold x y F
  linear_combination -(r*dS i G)*h₁
 have hd:block H*z+(block H).derivative*y+hasse2 (block H)*x =
   block (H*R^2)*(block (hasse2 0)-scalar 1*hasse2 (dS i G)):=by
  rw[ht,hz',hz,hs]
  unfold x y z F
  linear_combination (b*dS i G-r*(dS i G).derivative)*h₁-dS i G*h₂
 obtain⟨E,he,hf⟩:=adjust_transfer i 1 H 0 (H*R^2) G x y z ha hb hd
 have hsame (Q:Source2):adjust i 1 0 Q=src i Q:=by
  simp[adjust,seed,tangent,ambient,JetD,plusD_eq,linD_eq,hz']
 simp_rw [hsame] at hf
 exact h.iter he hf j
lemma atL.mul_ambient(P:Source2)(z:K)(S U:Polynomial L):
  atL (MvPolynomial.C (ambient U)*P) z S=U*atL P z S:=by
 rw[atL,map_mul,MvPolynomial.eval₂Hom_C,Polynomial.coe_mapRingHom,ambient,
  Polynomial.map_map]
 have he:(evalSeedAt z).comp (algebraMap L SeedPoly)=RingHom.id L:=by
  ext x
  simp[evalSeedAt,MvPolynomial.algebraMap_eq]
 rw[he,Polynomial.map_id]
lemma protectedAt.atValue{h:ℕ}{D:PoleData h}{Crt:CRTLift D}{z:K}
  {f:Polynomial K}(hp:protectedAt (D.block i) (singleLift i Crt) n T P)
  (hr:MarkResidues D z f):
  (D.block i)^n∣T*atL P z (liftPoly f):=by
 have hv:validAt (D.block i) (singleLift i Crt) n (MvPolynomial.C (ambient T)*P):=by
  rw[validAt,map_mul,shift_ambient]
  exact hp
 rw[←atL.mul_ambient]
 exact shifted_pole Crt i hv hr _ (by simp)
def SplitAt(H:Polynomial L)(C b:ℕ):Prop:=
 ∃R K:Polynomial L, ∃S:Finset L,Clears H R∧R≠0 ∧
  H.natDegree+2*R.natDegree≤C∧K.natDegree≤b ∧
  H=K * ∏x∈S,(Polynomial.X-Polynomial.C x)∧ ∀x∈S,K.eval x≠0
end
end Atlas71.Lift
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical
open K1_14_1 (seedInField)
variable{h:ℕ}{D:PoleData h}{z:K}{f:Polynomial K}
lemma seed_ne_zero(i:Fin 2)(Crt:CRTLift D)(hr:MarkResidues D z f):
  seedInField i (Crt.denominator i)≠0:=by
 let e:Polynomial L →+* SeedPoly:=Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i)
 have he:(algebraMap SeedPoly SeedField).comp e=(seedInField i).toRingHom:=by
  apply Polynomial.ringHom_ext<;>simp[e,seedInField,Polynomial.aeval_def,
   RingHom.comp_apply,MvPolynomial.algebraMap_eq,IsScalarTower.algebraMap_apply L SeedPoly SeedField]
 have hev:(MvPolynomial.eval (seedPair z)).comp e=Polynomial.evalRingHom (seedPair z i):=by
  apply Polynomial.ringHom_ext<;>simp[e,RingHom.comp_apply]
 intro hn
 have hz:e (Crt.denominator i)=0:=by
  apply IsFractionRing.injective SeedPoly SeedField
  rw[map_zero,←RingHom.comp_apply,he]
  exact hn
 apply Crt.regular i (seedPair z i) (hr i).1
 change Polynomial.evalRingHom (seedPair z i) (Crt.denominator i)=0
 rw[←hev,RingHom.comp_apply,hz,map_zero]
abbrev vSeed(i:Fin 2):=scalar (MvPolynomial.X i)
lemma seed_relation(i:Fin 2)(Crt:CRTLift D)(hr:MarkResidues D z f):
  block (D.block i) ∣
   (block (D.constant i)+vSeed i*block (D.slope i))*singleLift i Crt+
    vSeed i*block (D.offset i):=by
 let N:=(Crt.numerator i).map (seedInField i).toRingHom
 let d:=seedInField i (Crt.denominator i)
 let B:=block (D.constant i)+vSeed i*block (D.slope i)
 have he:(seedInField i).toRingHom.comp Polynomial.C=algebraMap L SeedField:=
  RingHom.ext fun x=>(seedInField i).commutes x
 have heX:(seedInField i).toRingHom Polynomial.X=algebraMap SeedPoly SeedField (MvPolynomial.X i):=by
  change seedInField i Polynomial.X=_
  simp[seedInField]
 have hc:block (D.block i)∣B*N+Polynomial.C d*vSeed i*block (D.offset i):=by
  obtain⟨q,hq⟩:=Crt.congruence i
  refine⟨q.map (seedInField i).toRingHom,?_⟩
  have hm:=congrArg (Polynomial.map (seedInField i).toRingHom) hq
  simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map,Polynomial.map_C,he,
   map_mul,heX] at hm
  exact hm
 have hd:d≠0:=seed_ne_zero i Crt hr
 rw[singleLift,Polynomial.smul_eq_C_mul]
 have hm:B*(Polynomial.C d⁻¹*N)+vSeed i*block (D.offset i) =
   Polynomial.C d⁻¹*(B*N+Polynomial.C d*vSeed i*block (D.offset i)):=by
  rw[mul_add,←mul_assoc,←mul_assoc (Polynomial.C d⁻¹) _ (block (D.offset i)),
   ←mul_assoc (Polynomial.C d⁻¹) _ (vSeed i),←map_mul,inv_mul_cancel₀ hd,map_one]
  ring
 change block (D.block i)∣B*(Polynomial.C d⁻¹*N)+vSeed i*block (D.offset i)
 rw[hm]
 exact hc.mul_left _
lemma seed_diff(i:Fin 2)(Crt:CRTLift D)(hr:MarkResidues D z f):
  block (D.block i) ∣
   (block (D.constant i)+vSeed i*block (D.slope i))^2*dS i (singleLift i Crt)+
    block (D.offset i)*block (D.constant i):=by
 have hc:=seed_relation i Crt hr
 have hd:block (D.block i)∣dS i
   ((block (D.constant i)+vSeed i*block (D.slope i))*singleLift i Crt+
    vSeed i*block (D.offset i)):=by
  obtain⟨q,hq⟩:=hc
  rw[hq,RingDeriv.leibniz,dS_block,mul_zero,add_zero]
  exact dvd_mul_right _ _
 have hv:dS i (vSeed i)=1:=by
  rw[vSeed,scalar,dS,coeffDeriv_C,liftDerivFrac_alg]
  simp[seedD,partialD_val,MvPolynomial.pderiv_X]
 simp only[RingDeriv.map_add,RingDeriv.leibniz,dS_block,hv,mul_zero,mul_one,zero_add,add_zero] at hd
 let B:=block (D.constant i)+vSeed i*block (D.slope i)
 convert dvd_sub (hd.mul_left B) (hc.mul_left (block (D.slope i))) using 1
 unfold B
 ring
lemma simple_match(i:Fin 2)(Crt:CRTLift D)(hr:MarkResidues D z f)
  (x:L)(hx:(D.block i).eval x=0)(U:Polynomial L):
  ∃a:SeedPoly,block (Polynomial.X-Polynomial.C x) ∣
    block U-scalar a*dS i (singleLift i Crt):=by
 let J:=algebraMap L SeedField
 let C:=(D.constant i).eval x
 let O:=(D.offset i).eval x
 let d:=(D.slope i).eval x
 let B:SeedPoly:=MvPolynomial.C C+MvPolynomial.X i*MvPolynomial.C d
 have hn:O*C≠0:=by
  intro hn
  obtain⟨q,r,hq⟩:=D.determinant i
  have he:=congrArg (Polynomial.eval x) hq
  simp only[Polynomial.eval_add,Polynomial.eval_mul,hx,Polynomial.eval_one] at he
  change q.eval x*(O*C)+r.eval x*0=1 at he
  simp[hn] at he
 have hd:=Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (seed_diff i Crt hr)
  (show(block (D.block i)).eval (J x)=0 by
   rw[block,Polynomial.eval_map_apply,hx,map_zero])
 let g:=(dS i (singleLift i Crt)).eval (J x)
 have hb:(algebraMap SeedPoly SeedField B)^2*g= -(J (O*C)):=by
  apply eq_neg_of_add_eq_zero_left
  have hj (y:L):algebraMap SeedPoly SeedField (MvPolynomial.C y)=J y:=by
   rw[show J y=algebraMap L SeedField y by rfl,
    IsScalarTower.algebraMap_apply L SeedPoly SeedField,MvPolynomial.algebraMap_eq]
  simp only[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,vSeed,scalar,
   Polynomial.eval_C,block,J,Polynomial.eval_map_apply] at hd
  simp only[B,map_add,map_mul,hj]
  exact hd
 refine⟨MvPolynomial.C (-(U.eval x)/(O*C))*B^2,?_⟩
 rw[block,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Polynomial.dvd_iff_isRoot,
  Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_mul,scalar,Polynomial.eval_C,
  block,Polynomial.eval_map_apply,map_mul,map_pow]
 have hj (y:L):algebraMap SeedPoly SeedField (MvPolynomial.C y)=J y:=by
  rw[show J y=algebraMap L SeedField y by rfl,
   IsScalarTower.algebraMap_apply L SeedPoly SeedField,MvPolynomial.algebraMap_eq]
 rw[hj,mul_assoc,hb,←map_neg,←map_mul,div_mul_eq_mul_div,neg_mul_neg,
  mul_div_cancel_right₀ _ hn,sub_self]
end
end Atlas71.Lift
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical
variable{i:Fin 2}{U:Polynomial L}{a:SeedPoly}
lemma src_ambient(i:Fin 2)(U:Polynomial L):src i (MvPolynomial.C (ambient U))=0:=by
 rw[src,varyD_C]
 have h:polyCoeffDeriv (seedD i) (ambient U)=0:=by
  ext n
  rw[polyCoeffDeriv_coeff,ambient,Polynomial.coeff_map,MvPolynomial.algebraMap_eq,
   seedD_const,Polynomial.coeff_zero]
 rw[h,map_zero]
lemma src_comm(i:Fin 2)(U:Polynomial L):Function.Commute (src i) (tangent U):=by
 intro Q
 induction Q using MvPolynomial.induction_on with
 | C c=>
  rw[tangent,jetD_C,RingDeriv.map_zero,src,varyD_C,jetD_C]
 | add A B ha hb=>
  simp only[RingDeriv.map_add,ha,hb]
 | mul_X A j ha=>
  have hc:src i (tangent U (MvPolynomial.X j))=0:=by
   rw[tangent,jetD_X]
   fin_cases j<;>exact src_ambient i _
  have hx:src i (MvPolynomial.X j)=0:=varyD_X _ _
  simp only[RingDeriv.leibniz,RingDeriv.map_add,hc,hx,mul_zero,zero_mul,zero_add,
   add_zero,ha]
  ring
lemma iter_add(D:RingDeriv Source2)(n:ℕ)(A B:Source2):
  D^[n] (A+B)=D^[n] A+D^[n] B:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only[Function.iterate_succ_apply',ih,RingDeriv.map_add]
lemma adjust_seed(i:Fin 2)(a b:SeedPoly)(U:Polynomial L)(Q:Source2):
  adjust i a U (seed b*Q) =
   seed b*tangent U Q+seed (a*seedD i b)*Q+seed (a*b)*src i Q:=by
 have ht:tangent U (seed b)=0:=jetD_C _ _ _ _
 have hs:src i (seed b)=seed (seedD i b):=by
  rw[seed,src,varyD_C,coeffDeriv_C]
  rfl
 have hm (u v:SeedPoly):seed (u*v)=seed u*seed v:=by simp[seed]
 rw[adjust,plusD_eq,linD_eq,RingDeriv.leibniz,RingDeriv.leibniz,ht,hs,hm,hm]
 ring
def Lower(z:K)(F U:Polynomial L)(i:Fin 2)(j:ℕ)(Q:Source2):=
 ∀u v:ℕ,u<j→u+v≤j→atL ((tangent U)^[u] ((src i)^[v] Q)) z F=0
lemma adjusted_eval{z:K}{F:Polynomial L}{j:ℕ}{Q:Source2}
  (hl:Lower z F U i j Q)(a b:SeedPoly):
  atL ((adjust i a U)^[j] (seed b*Q)) z F=atL (seed b) z F*atL ((tangent U)^[j] Q) z F:=by
 induction j generalizing Q b with
 | zero=>exact map_mul (MvPolynomial.eval₂Hom _ _) _ _
 | succ j ih=>
  have hq:Lower z F U i j Q:=fun u v hu hv=>hl u v (by omega) (by omega)
  have ht:Lower z F U i j (tangent U Q):=by
   intro u v hu hv
   rw[(src_comm i U).iterate_left v,←Function.iterate_succ_apply]
   exact hl _ _ (by omega) (by omega)
  have hs:Lower z F U i j (src i Q):=by
   intro u v hu hv
   rw[←Function.iterate_succ_apply]
   exact hl _ _ (by omega) (by omega)
  have hz:atL ((tangent U)^[j] Q) z F=0:=hl j 0 (by omega) (by omega)
  have hs':atL ((tangent U)^[j] (src i Q)) z F=0:=hl j 1 (by omega) (by omega)
  have ha (A B:Source2):atL (A+B) z F=atL A z F+atL B z F:=by
   rw[atL,map_add]
  rw[Function.iterate_succ_apply,adjust_seed,iter_add,iter_add,ha,ha,
   ih ht,ih hq,ih hs,hz,hs',mul_zero,mul_zero,add_zero,add_zero,Function.iterate_succ_apply]
lemma Lower.eq{z:K}{F:Polynomial L}{j:ℕ}{Q:Source2}
  (hl:Lower z F U i j Q)(a:SeedPoly):
  atL ((adjust i a U)^[j] Q) z F=atL ((tangent U)^[j] Q) z F:=by
 simpa only[seed,map_one,one_mul,atL] using adjusted_eval hl a 1
end
end Atlas71.Lift
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical
variable{h n C b:ℕ}{D:PoleData h}{Crt:CRTLift D}{i:Fin 2}
variable{z:K}{f:Polynomial K}{P:Source2}{T U:Polynomial L}{j:ℕ}
lemma protectedAt.atMovingFactor
  (hp:protectedAt (D.block i) (singleLift i Crt) n T P)
  (hr:MarkResidues D z f)(hl:Lower z (liftPoly f) U i j P)
  {M N:Polynomial L}(he:D.block i=M*N)(hc:IsCoprime M N)
  {a:SeedPoly}(ha:block M∣block U-scalar a*dS i (singleLift i Crt)):
  M^n∣T*atL ((tangent U)^[j] P) z (liftPoly f):=by
 have hv:=(hp.move he ha j).atValue hr
 rw[hl.eq,he,mul_pow,mul_right_comm T] at hv
 exact(hc.pow_right.pow).dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans hv)
abbrev pt(x:L):=Polynomial.X-Polynomial.C x
lemma protectedAt.atMoving
  (hp:protectedAt (D.block i) (singleLift i Crt) n T P)
  (hr:MarkResidues D z f)(hl:Lower z (liftPoly f) U i j P)
  {M:Polynomial L}{S:Finset L}(he:D.block i=M*∏x∈S,pt x)
  (hc:∀x∈S,M.eval x≠0)(hu:M∣U):
  (D.block i)^n∣T*atL ((tangent U)^[j] P) z (liftPoly f):=by
 have hcop (x:L) (hx:x∈S):IsCoprime (pt x) M:=
  (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
   rw[Polynomial.dvd_iff_isRoot];exact hc x hx)
 have hcop' (x y:L) (hne:x≠y):IsCoprime (pt x) (pt y):=
  Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=L)) hne
 rw[he,mul_pow]
 apply(IsCoprime.prod_left hcop).symm.pow.mul_dvd
 · apply hp.atMovingFactor hr hl he (IsCoprime.prod_left hcop).symm (a:=0)
   simpa[scalar,block] using map_dvd (Polynomial.mapRingHom (algebraMap L SeedField)) hu
 rw[←Finset.prod_pow]
 apply Finset.prod_dvd_of_coprime (fun x _ y _ hxy=>(hcop' x y hxy).pow)
 intro x hx
 have hx':D.block i=pt x*(M * ∏y∈S.erase x,pt y):=by
  rw[he,←Finset.mul_prod_erase _ _ hx,mul_left_comm]
 have hxx:(D.block i).eval x=0:=by rw[hx',Polynomial.eval_mul];simp[pt]
 obtain⟨a,ha⟩:=simple_match i Crt hr x hxx U
 apply hp.atMovingFactor hr hl hx' _ ha
 exact(hcop x hx).mul_right (IsCoprime.prod_right
  (fun y hy=>hcop' x y (Finset.mem_erase.mp hy).1.symm))
structure Motion(H:Polynomial L) (C b:ℕ) where
 R:Polynomial L
 M:Polynomial L
 S:Finset L
 clear:Clears H R
 rne:R≠0
 cost:H.natDegree+2*R.natDegree≤C
 size:M.natDegree≤b
 split:H=M * ∏x∈S,pt x
 regular:∀x∈S,M.eval x≠0
lemma SplitAt.motion{H:Polynomial L}(hs:SplitAt H C b):Nonempty (Motion H C b):=by
 obtain⟨R,M,S,hc,hr,hd,hm,he,hx⟩:=hs
 exact⟨⟨R,M,S,hc,hr,hd,hm,he,hx⟩⟩
variable{H:Polynomial L}
lemma Motion.ne(m:Motion H C b):m.M≠0:=
 fun e=>m.clear.regular (by rw[m.split,e,zero_mul])
def Motion.weight(m:Motion H C b)(a:ℕ):=(H*m.R^2)^a
lemma Motion.weight_ne(m:Motion H C b)(a:ℕ):m.weight a≠0:=
 pow_ne_zero _ (mul_ne_zero m.clear.regular (pow_ne_zero _ m.rne))
lemma Motion.weight_cost(m:Motion H C b)(a:ℕ):(m.weight a).natDegree≤C*a:=by
 rw[weight,Polynomial.natDegree_pow,Polynomial.natDegree_mul m.clear.regular (pow_ne_zero _ m.rne),
  Polynomial.natDegree_pow,mul_comm C]
 exact Nat.mul_le_mul_left _ m.cost
lemma Motion.controls(m:Motion (D.block i) C b)
  (hv:validAt (D.block i) (singleLift i Crt) n P)
  (a:ℕ)(hr:MarkResidues D z f)(hu:m.M∣U)
  (hl:Lower z (liftPoly f) U i j ((src i)^[a] P)):
  (D.block i)^n∣m.weight a*atL ((tangent U)^[j] ((src i)^[a] P)) z (liftPoly f):=by
 have hp:=(protectedAt.start hv).seed_step m.clear i a
 rw[one_mul] at hp
 exact hp.atMoving hr hl m.split m.regular hu
end
end Atlas71.Lift
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical

open K1_13 (jet)
open P0_9_4 (line eval_line)

abbrev traceAt (z : K) (F U : Polynomial L) :
    Source2 →+* Polynomial (Polynomial L) :=
  (MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 3 =>
    Polynomial.C (jet F i)+Polynomial.C (jet U i)*Polynomial.X)).comp
      (MvPolynomial.map (Polynomial.mapRingHom (evalSeedAt z)))

lemma traceAt_C (z : K) (F U : Polynomial L) (A : Polynomial SeedPoly) :
    traceAt z F U (MvPolynomial.C A) = Polynomial.C (A.map (evalSeedAt z)) := by
  rw [traceAt,RingHom.comp_apply,MvPolynomial.map_C,MvPolynomial.eval₂Hom_C]
  rfl

lemma traceAt_ambient (z : K) (F U V : Polynomial L) :
    traceAt z F U (MvPolynomial.C (ambient V)) = Polynomial.C V := by
  rw [traceAt_C,ambient,Polynomial.map_map]
  have he : (evalSeedAt z).comp (algebraMap L SeedPoly) = RingHom.id L := by
    ext x
    simp [evalSeedAt,MvPolynomial.algebraMap_eq]
  rw [he,Polynomial.map_id]

lemma traceAt_X (z : K) (F U : Polynomial L) (j : Fin 3) :
    traceAt z F U (MvPolynomial.X j) =
      Polynomial.C (jet F j)+Polynomial.C (jet U j)*Polynomial.X := by
  rw [traceAt,RingHom.comp_apply,MvPolynomial.map_X,MvPolynomial.eval₂Hom_X']

def derivD : RingDeriv (Polynomial (Polynomial L)) where
  toFun := Polynomial.derivative
  map_add' := fun _ _ => map_add _ _ _
  map_mul' A B := by rw [Polynomial.derivative_mul]; ring

lemma tangent_line (z : K) (F U : Polynomial L) (P : Source2) :
    P0_9_4.line (specialize (tangent U P) z) F U = (P0_9_4.line (specialize P z) F U).derivative := by
  have hc (A : Polynomial SeedPoly) :
      1 * traceAt z F U (tangent U (MvPolynomial.C A)) =
        derivD (traceAt z F U (MvPolynomial.C A)) := by
    rw [tangent,jetD_C,map_zero,mul_zero,traceAt_C]
    exact (Polynomial.derivative_C).symm
  have hx (j : Fin 3) :
      1 * traceAt z F U (tangent U (MvPolynomial.X j)) =
        derivD (traceAt z F U (MvPolynomial.X j)) := by
    rw [tangent,jetD_X,one_mul,traceAt_X]
    have he (A : Polynomial (Polynomial L)) : derivD A = A.derivative := rfl
    rw [he,map_add,Polynomial.derivative_C,Polynomial.derivative_mul,Polynomial.derivative_C,
      zero_mul,zero_add,zero_add,Polynomial.derivative_X,mul_one]
    have hs : ![ambient U,ambient U.derivative,ambient (hasse2 U)] j =
        ambient (jet U j) := by fin_cases j <;> simp [jet,hasse2,Polynomial.hasseDeriv_one]
    rw [hs,traceAt_ambient]
  have h := transfer (traceAt z F U) (tangent U) derivD 1 hc hx P
  rw [one_mul] at h
  exact h

lemma tangent_value (z : K) (F U : Polynomial L) (P : Source2) (j : ℕ) :
    atL ((tangent U)^[j] P) z F =
      Polynomial.C (j.factorial:L) * (P0_9_4.line (specialize P z) F U).coeff j := by
  have ht (n : ℕ) : P0_9_4.line (specialize ((tangent U)^[n] P) z) F U =
      Polynomial.derivative^[n] (P0_9_4.line (specialize P z) F U) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',tangent_line,ih,Function.iterate_succ_apply']
  have h0 := eval_line (specialize ((tangent U)^[j] P) z) F U 0
  rw [zero_smul,add_zero,atJet_eq,ht,map_zero,← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_iterate_derivative,Nat.zero_add,Nat.descFactorial_self,nsmul_eq_mul] at h0
  rw [← h0,map_natCast]

lemma factorial_regular {j : ℕ} (hj : j < p) : IsUnit (Polynomial.C (j.factorial:L)) := by
  let : CharP L p := charP_of_injective_ringHom (algebraMap K L).injective p
  have hp := CharP.char_is_prime_of_two_le K p (by decide)
  have hn : (j.factorial:L) ≠ 0 := fun hz => (not_le_of_gt hj)
    (hp.dvd_factorial.mp ((CharP.cast_eq_zero_iff L p _).mp hz))
  exact (isUnit_iff_ne_zero.mpr hn).map Polynomial.C

end
end Atlas71.Lift
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 620000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical

open Koala6971.Order2 (physical2)
open K1 (node)
open K1_13 (OrderAt)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
open FrobeniusLocator (locator locator_natDegree locator_monic locator_eval_zero)
variable {D w t u A₀ A₁ k W m τ C q : ℕ} {P : Source2}
variable {word : I → L} {S T : ℕ} {z : K} {f : Polynomial K}
variable {h a b n v j : ℕ} {Dpole : PoleData h} {Crt : CRTLift Dpole}
variable {U : Polynomial L}

lemma lower_price {r l : ℕ} (hc : C ≤ τ) (he : r+l ≤ j)
    (hcost : τ*j+C*(a+b) ≤ v) :
    τ*r+C*(l+a+b) ≤ v ∧ τ*r+C*(a+(l+b)) ≤ v := by
  have hu := Nat.mul_le_mul_left τ he
  have ht := Nat.mul_le_mul_right l hc
  simp only [Nat.mul_add] at *
  omega

lemma pole_order (m₀ : Motion (Dpole.block 0) C q) (m₁ : Motion (Dpole.block 1) C q)
    (hres : MarkResidues Dpole z f)
    (h0 : P ∈ singleBlockPoleSliceSpace Crt 0 n 0)
    (h1 : P ∈ singleBlockPoleSliceSpace Crt 1 n 0)
    (hu : m₀.M*m₁.M ∣ U) (hc : C ≤ τ) (hcost : τ*j+C*(a+b) ≤ v)
    (ih : ∀ r < j, ∀ l d, τ*r+C*(l+d) ≤ v →
      atL ((tangent U)^[r] (mixed l d P)) z (liftPoly f) = 0) :
    ((Dpole.block 0)^n * (Dpole.block 1)^n) ∣
      (m₀.weight a*m₁.weight b)*atL ((tangent U)^[j] (mixed a b P)) z (liftPoly f) := by
  apply Dpole.coprime.pow.mul_dvd
  · have hkeep := keep_slice h0 b
    rw [show K1_14_1.otherBlock 0 = 1 by decide] at hkeep
    have he := validAt.of_high hkeep (a:=0) le_rfl
    rw [Function.iterate_zero_apply] at he
    rw [mixed,(seed_comm 1 0).iterate_iterate b a,mul_comm (m₀.weight a),mul_assoc]
    apply dvd_mul_of_dvd_right _ _
    apply m₀.controls he a hres ((dvd_mul_right _ _).trans hu)
    intro r l hr hl
    rw [← Function.iterate_add_apply,(seed_comm 0 1).iterate_iterate (l+a) b]
    exact ih r hr (l+a) b (lower_price hc hl hcost).1
  · have hkeep := keep_slice h1 a
    rw [show K1_14_1.otherBlock 1 = 0 by decide] at hkeep
    have he := validAt.of_high hkeep (a:=0) le_rfl
    rw [Function.iterate_zero_apply] at he
    rw [mul_assoc]
    apply dvd_mul_of_dvd_right _ _
    apply m₁.controls he b hres ((dvd_mul_left _ _).trans hu)
    intro r l hr hl
    rw [← Function.iterate_add_apply]
    exact ih r hr a (l+b) (lower_price hc hl hcost).2

lemma zero_order (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (hk : 2 ≤ k)
    (hW : 0 < W) (hp : P ∈ physical2 word S) (hdeg : (liftPoly f).natDegree ≤ k)
    (A : Finset I) (hA : A.card = T)
    (hhits : ∀ j ∈ A, (liftPoly f).eval (nodeL j) = word j)
    {B R : Polynomial L} (hB : B ≠ 0) (hR : R ≠ 0) (hnode : ∀ j, B.eval (nodeL j) ≠ 0)
    (hu : locator nodeL A ∣ U) (hsize : U.natDegree ≤ k+τ)
    (hpole : B ∣ R*atL ((tangent U)^[j] P) z (liftPoly f))
    (hcost : W+τ*j+R.natDegree ≤ S*T + B.natDegree) :
    atL ((tangent U)^[j] P) z (liftPoly f) = 0 := by
  let F := P0_9_4.line (specialize P z) (liftPoly f) U
  let Q := atL ((tangent U)^[j] P) z (liftPoly f)
  have he : Q = Polynomial.C (j.factorial:L)*F.coeff j := tangent_value _ _ _ _ _
  have hc (i : I) (hi : i ∈ A) :
      (Polynomial.X - Polynomial.C (nodeL i))^S ∣ R*Q := by
    rw [he]
    apply dvd_mul_of_dvd_right _ _
    apply dvd_mul_of_dvd_right _ _
    apply coeff_contact F _ _
    intro c
    rw [show F = _ from rfl,eval_line,atJet_eq]
    apply contact_lift hp
    have hz : U.eval (nodeL i) = 0 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hu
      (locator_eval_zero nodeL A i hi)
    simp only [Polynomial.eval_add,Polynomial.eval_smul,hz,smul_zero,add_zero]
    exact hhits i hi
  change Q = 0
  by_contra hne
  have hlt : (R*Q).natDegree < S*T + B.natDegree := by
    have hf : (F.coeff j).natDegree < W+τ*j := loss_degree hP hk hW z hdeg hsize j
    have hq : Q.natDegree ≤ (F.coeff j).natDegree := by
      rw [he]
      apply Polynomial.natDegree_mul_le.trans
      rw [Polynomial.natDegree_C,zero_add]
    apply Polynomial.natDegree_mul_le.trans_lt
    omega
  obtain ⟨Q₁,hY⟩ := hpole
  change R*Q = B*Q₁ at hY
  have hn : Q₁ ≠ 0 := fun e => mul_ne_zero hR hne (by rw [hY,e,mul_zero])
  rw [hY,Polynomial.natDegree_mul hB hn] at hlt
  have hinj : Function.Injective nodeL := (algebraMap K L).injective.comp node.injective
  apply hn
  apply K1_11.eq_zero_of_many_contacts A nodeL hinj S
  · intro i hi
    have cop : IsCoprime (Polynomial.X - Polynomial.C (nodeL i)) B :=
      (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
        rw [Polynomial.dvd_iff_isRoot]; exact hnode i)
    exact cop.pow_left.dvd_of_dvd_mul_left (hY ▸ hc i hi)
  · rw [hA];omega

theorem order_motion (m₀ : Motion (Dpole.block 0) C q) (m₁ : Motion (Dpole.block 1) C q)
    (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (hk : 2 ≤ k)
    (hW : 0 < W) (hp : P ∈ physical2 word S) (hdeg : (liftPoly f).natDegree ≤ k)
    (hits : Finset I) (hcard : T ≤ hits.card)
    (hhits : ∀ j ∈ hits, (liftPoly f).eval (nodeL j) = word j)
    (hres : MarkResidues Dpole z f) (hnode : ∀ i j, (Dpole.block i).eval (nodeL j) ≠ 0)
    (h0 : P ∈ singleBlockPoleSliceSpace Crt 0 n 0)
    (h1 : P ∈ singleBlockPoleSliceSpace Crt 1 n 0)
    (hsize : T+2*q+2 ≤ k+τ) (hl : 6 ≤ C) (hc : C ≤ τ) (hv : v < 6*p)
    (hbase : W+v ≤ S*T + 2*h*n)
    (hcost : τ*m + C*(a+b) ≤ v) :
    OrderAt (specialize (mixed a b P) z) (liftPoly f) (m+1) := by
  let H := m₀.M*m₁.M
  let B := Dpole.block 0^n*Dpole.block 1^n
  have hn₀ := (Dpole.monic 0).ne_zero
  have hn₁ := (Dpole.monic 1).ne_zero
  have hH : H ≠ 0 := mul_ne_zero m₀.ne m₁.ne
  have hB : B ≠ 0 := mul_ne_zero (pow_ne_zero _ hn₀) (pow_ne_zero _ hn₁)
  have hd : B.natDegree = 2*h*n := by
    rw [show B = _ from rfl,Polynomial.natDegree_mul (pow_ne_zero _ hn₀) (pow_ne_zero _ hn₁),
      Polynomial.natDegree_pow,Polynomial.natDegree_pow,Dpole.degree,Dpole.degree]
    ring
  have hn (i : I) : B.eval (nodeL i) ≠ 0 := by
    rw [show B = _ from rfl,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_pow]
    exact mul_ne_zero (pow_ne_zero _ (hnode 0 i)) (pow_ne_zero _ (hnode 1 i))
  obtain ⟨A,hsub,hcardA⟩ := Finset.exists_subset_card_eq hcard
  let R := locator nodeL A
  have hR : R ≠ 0 := (locator_monic nodeL A).ne_zero
  apply order_of_locator_lines _ _ (R*H) (mul_ne_zero hR hH)
  intro V hV j hj
  let U := R * H * V
  have hU : U.natDegree ≤ k+τ := by
    have hlen : R.natDegree = T := (locator_natDegree _ _).trans hcardA
    have hlen' : H.natDegree ≤ 2*q :=
      Polynomial.natDegree_mul_le.trans (by have := m₀.size; have := m₁.size;omega)
    exact Polynomial.natDegree_mul_le.trans (by
      rw [Polynomial.natDegree_mul hR hH,hlen]
      omega)
  have hr : R ∣ U := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hh : H ∣ U := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hz (s : ℕ) : ∀ l d, τ*s+C*(l+d) ≤ v →
      atL ((tangent U)^[s] (mixed l d P)) z (liftPoly f) = 0 := by
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro l d hs
      apply zero_order (mixed_amb hP l d) hk hW (mixed_phys hp l d) hdeg A hcardA
        (fun i hi => hhits i (hsub hi)) hB (mul_ne_zero (m₀.weight_ne l) (m₁.weight_ne d))
        hn hr hU (pole_order m₀ m₁ hres h0 h1 hh hc hs ih)
      rw [hd,Polynomial.natDegree_mul (m₀.weight_ne l) (m₁.weight_ne d)]
      have := m₀.weight_cost l
      have := m₁.weight_cost d
      rw [Nat.mul_add] at hs
      omega
  have hjm : j ≤ m := Nat.le_of_lt_succ hj
  have hjt := Nat.mul_le_mul_left τ hjm
  have hjp : j < p := by
    have := Nat.mul_le_mul_right j (hl.trans hc)
    omega
  have he := hz j a b (by omega)
  rw [tangent_value] at he
  exact (mul_eq_zero.mp he).resolve_left (factorial_regular hjp).ne_zero

end
end Atlas71.Lift
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Lift
open Polynomial Finset K1_14 K1_14_1
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (hasse2 hasse2_mul)
open scoped Classical
/-- A single copy of a factor clears the first two logarithmic derivatives
    of every positive power, with one copy per order. -/
private theorem clear_pow(P:Polynomial L)(hp:P≠0)(n:ℕ):Clears (P^n) P:=by
 induction n with
 | zero=>rw[pow_zero];exact⟨one_ne_zero,one_dvd _,one_dvd _⟩
 | succ n ih=>
  obtain⟨a,ha⟩:=ih.first
  obtain⟨b,hb⟩:=ih.second
  rw[pow_succ]
  refine⟨mul_ne_zero ih.regular hp,⟨a+P.derivative,?_⟩,⟨b+a*P.derivative+P*hasse2 P,?_⟩⟩
  · rw[derivative_mul]
    linear_combination P*ha
  · rw[hasse2_mul]
    linear_combination P*hb+P*P.derivative*ha
private theorem clear_join{P Q R T:Polynomial L}(p:Clears P R)(q:Clears Q T):
  Clears (P*Q) (R*T):=by
 obtain⟨a,ha⟩:=p.first
 obtain⟨b,hb⟩:=p.second
 obtain⟨c,hc⟩:=q.first
 obtain⟨d,hd⟩:=q.second
 refine⟨mul_ne_zero p.regular q.regular,⟨T*a+R*c,?_⟩,⟨T^2*b+R*T*a*c+R^2*d,?_⟩⟩
 · rw[derivative_mul]
   linear_combination T*Q*ha+R*P*hc
 · rw[hasse2_mul]
   linear_combination T^2*Q*hb+R^2*P*hd+R*T^2*Q.derivative*ha+R*T*P*a*hc
private theorem clear_prod(S:Finset L)(f:L→ L)(e:L→ℕ):
  Clears (∏x∈S,(Polynomial.X-Polynomial.C (f x))^e x) (∏x∈S,(Polynomial.X-Polynomial.C (f x))):=by
 induction S using Finset.induction_on with
 | empty=>simp only[prod_empty];exact⟨one_ne_zero,one_dvd _,one_dvd _⟩
 | @insert a s ha ih=>
  rw[prod_insert ha,prod_insert ha]
  exact clear_join (clear_pow _ (X_sub_C_ne_zero _) _) ih
private theorem split_from_roots(s:Finset L)(e:L→ℕ)(f:L→ L)
  (hf:Function.Injective f){b C₀:ℕ}{H:Polynomial L}
  (hprod:H= ∏x∈s,(Polynomial.X-Polynomial.C (f x))^e x)
  (hc:H.natDegree+2*s.card≤C₀)
  (hb:H.natDegree≤b+(s.filter fun x=>e x=1).card):SplitAt H C₀ b:=by
 let s₁:=s.filter fun x=>e x=1
 let s₂:=s.filter fun x=> ¬e x=1
 let K₀:= ∏x∈s₂,(Polynomial.X-Polynomial.C (f x))^e x
 have hK:H=K₀ * ∏y∈s₁.image f,(Polynomial.X-Polynomial.C y):=by
  rw[prod_image hf.injOn,mul_comm,hprod]
  symm
  refine Eq.trans ?_ (prod_filter_mul_prod_filter_not s (fun x=>e x=1)
   (fun x=>(Polynomial.X-Polynomial.C (f x))^e x))
  apply congrArg (· * K₀)
  refine prod_congr rfl fun x hx=> ?_
  rw[(mem_filter.mp hx).2,pow_one]
 have hclr:Clears H (∏x∈s,(Polynomial.X-Polynomial.C (f x))):=hprod.symm ▸ clear_prod s f e
 refine⟨_,K₀,s₁.image f,hclr,(monic_prod_X_sub_C f s).ne_zero,?_,?_,hK,?_⟩
 · rw[natDegree_prod_of_monic _ _ (fun x _=>monic_X_sub_C (f x))]
   simpa only[natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one] using hc
 · have hne:K₀≠0:=by
    intro h
    exact hclr.regular (by rw[hK,h,zero_mul])
   have ht:=congrArg natDegree hK
   rw[natDegree_mul hne (monic_prod_X_sub_C (fun y:L=>y) (s₁.image f)).ne_zero,
     natDegree_prod_of_monic (s₁.image f) (fun y=>Polynomial.X-Polynomial.C y) (fun y _=>monic_X_sub_C y)] at ht
   simp only[natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one,card_image_of_injective _ hf] at ht
   change H.natDegree≤b+s₁.card at hb
   omega
 · intro y hy
   obtain⟨x,hx,rfl⟩:=mem_image.mp hy
   unfold K₀
   rw[eval_prod]
   refine prod_ne_zero_iff.mpr fun z hz=> ?_
   have hne:x≠z:=fun he=>(mem_filter.mp hz).2 (he ▸ (mem_filter.mp hx).2)
   rw[eval_pow,eval_sub,eval_X,eval_C]
   exact pow_ne_zero _ (sub_ne_zero.mpr (hf.ne hne))
private theorem both_splits(H:Polynomial L)(hm:H.Monic)(m:ℕ):
  (∀φ:L →+* L,SplitAt (H.map φ) (3*H.natDegree) (H.natDegree-m)) ∨
  (∀φ:L →+* L,SplitAt (H.map φ) (2*H.natDegree+m) H.natDegree):=by
 let s:=H.roots.toFinset
 let e:=fun x=>H.roots.count x
 let t:=s.filter fun x=>e x=1
 have hd: ∑x∈s,e x=H.natDegree:=
  (Multiset.toFinset_sum_count_eq H.roots).trans (IsAlgClosed.splits H).natDegree_eq_card_roots.symm
 have hP:∀(φ:L →+* L),H.map φ= ∏x∈s,(Polynomial.X-Polynomial.C (φ x))^e x:=by
  intro φ
  have h:=(IsAlgClosed.splits H).eq_prod_roots
  rw[hm.leadingCoeff,map_one,one_mul,Finset.prod_multiset_map_count] at h
  conv_lhs=>rw[h]
  rw[Polynomial.map_prod]
  simp only[Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  rfl
 have he (x:L) (hx:x∈s):0<e x:=Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
 have hsmall:s.card≤H.natDegree:=by
  rw[←hd]
  simpa only[sum_const,smul_eq_mul,mul_one] using (sum_le_sum (s:=s) (f:=fun _=>(1:ℕ)) he)
 by_cases ht:m≤t.card
 · left
   intro φ
   refine split_from_roots s e φ φ.injective (hP φ) ?_ ?_
   · rw[natDegree_map_eq_of_injective φ.injective];omega
   · rw[natDegree_map_eq_of_injective φ.injective]
     change H.natDegree≤H.natDegree-m+t.card
     omega
 · have hlow:2*s.card≤H.natDegree+t.card:=by
    have he': ∑_x∈s,(2:ℕ)≤ ∑x∈s,(e x+if e x=1 then 1 else 0):=by
     exact sum_le_sum fun x hx=>by have:=he x hx;split<;>omega
    rw[sum_add_distrib,←sum_filter,hd] at he'
    simpa[t,mul_comm] using he'
   right
   intro φ
   refine split_from_roots s e φ φ.injective (hP φ) ?_ ?_ <;>
    rw[natDegree_map_eq_of_injective φ.injective]<;>omega
open Paired7101
open Koala73.Slices.Soft.Twist (σ)
variable{r:I→K}{g F:Decoders}{t:Finset K}{B V:Polynomial K}{a h:ℕ}{w:K}
set_option maxHeartbeats 210000
def splitMap(i:Fin 2):L →+* L:=if i=0 then RingHom.id L else frobenius L K1.p
theorem twist_map_eq:(frobenius L K1.p).comp (algebraMap K L) =
  (algebraMap K L).comp σ:=by
 apply RingHom.ext
 intro z
 change (algebraMap K L z)^K1.p=algebraMap K L (z^K1.p)
 exact(_root_.map_pow _ _ _).symm
theorem extAt_lift(i:Fin 2):(extAt 0 B).map (splitMap i)=extAt i B:=by
 fin_cases i
 · exact Polynomial.map_id
 · change (B.map (algebraMap K L)).map (frobenius L K1.p) =
    (B.map σ).map (algebraMap K L)
   rw[Polynomial.map_map,Polynomial.map_map,twist_map_eq]
/-- Both trims use the same roots transported by the action on coefficients. -/
theorem lift_charts(c:Chord r g t B V F a w)(hc:h≤B.natDegree)(m:ℕ):
  ∃D:PoleData h,Nonempty (CRTLift D)∧(∀j i,(D.block j).eval (nodeL i)≠0) ∧
   (∀z∈t,MarkResidues D (z-w) (g z)) ∧
   ((∀i,SplitAt (D.block i) (3*h) (h-m))∨(∀i,SplitAt (D.block i) (2*h+m) h)):=by
 let D:=poles c
 obtain⟨H,hm,hd,hv⟩:=K1_14.trim (extAt 0 B) h (hc.trans_eq (extdeg 0 B).symm)
 let φ:=splitMap
 let T:Fin 2→ Polynomial L:=fun i=>H.map (φ i)
 have hv' (i):T i∣D.block i:=by
  change H.map (φ i)∣normalize (extAt i B)
  rw[dvd_normalize_iff,←extAt_lift i]
  exact Polynomial.map_dvd (φ i) hv
 let Q:PoleData h:={
  block:=T,offset:=D.offset,constant:=D.constant,slope:=D.slope
  monic:=fun i=>hm.map (φ i)
  degree:=fun i=>(natDegree_map_eq_of_injective (φ i).injective H).trans hd
  coprime:=(D.coprime.of_isCoprime_of_dvd_left (hv' 0)).of_isCoprime_of_dvd_right (hv' 1)
  determinant:=fun i=>(D.determinant i).of_isCoprime_of_dvd_right (hv' i) }
 refine⟨Q,P0_10_1.crt_lift Q,?_,?_,?_⟩
 · exact fun j i ht=>nodes c j i (eval_eq_zero_of_dvd_of_eval_eq_zero (hv' j) ht)
 · intro z hz j
   obtain⟨ha,hb⟩:=pair c hz j
   exact⟨ha.of_isCoprime_of_dvd_right (hv' j),(hv' j).trans hb⟩
 · have hs:=both_splits H hm m
   rw[hd] at hs
   exact hs.imp (fun l i=>l (φ i)) (fun l i=>l (φ i))
end Atlas71.Lift
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Lift
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14_1 (PoleData CRTLift nodeL MarkResidues)
def HasLift(g:Decoders)(w:K)(t:Finset K)(h τ C:ℕ):Prop:=
 6≤C∧C≤τ ∧
  ∃D:PoleData h,Nonempty (CRTLift D)∧(∀j i,(D.block j).eval (nodeL i)≠0) ∧
   (∀z∈t,MarkResidues D (z-w) (g z)) ∧
   ∃b,178363+2*b+2≤131071+h+τ∧ ∀i,SplitAt (D.block i) C b
end Atlas71.Lift
end
end
section
set_option autoImplicit false
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDelta71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
section
abbrev Table:=ℕ→ℕ→ℤ
def row(F:Table):Table:=fun i j=>F (i+1) j-F i j
def col(F:Table):Table:=fun i j=>F i (j+1)-F i j
def delta(u v:ℕ)(F:Table):Table:=row^[u] (col^[v] F)
theorem commute:Function.Commute row col:=by
 intro F
 funext i j
 simp only[row,col]
 omega
theorem delta_row(u v:ℕ)(F:Table):delta (u+1) v F=delta u v (row F):=by
 unfold delta
 rw[Function.iterate_succ_apply,commute.iterate_right v F]
theorem delta_col(u v:ℕ)(F:Table):delta u (v+1) F=delta u v (col F):=rfl
theorem delta_succ(u v:ℕ)(F:Table):delta (u+1) v F=row (delta u v F):=by
 unfold delta
 rw[Function.iterate_succ_apply']
theorem delta_zero_succ(v:ℕ)(F:Table):delta 0 (v+1) F=col (delta 0 v F):=by
 unfold delta
 rw[Function.iterate_succ_apply' col]
 rfl
theorem delta_shift{F G:Table}{a b c d:ℕ}
  (h:∀i j,a≤ i→ b≤j→F i j=G (i+c) (j+d))
  (u v:ℕ)(i j:ℕ)(hi:a≤ i)(hj:b≤j):
  delta u v F i j=delta u v G (i+c) (j+d):=by
 induction u generalizing i j with
 | zero=>
  induction v generalizing j with
  | zero=>exact h i j hi hj
  | succ v ih=>
   rw[delta_zero_succ,delta_zero_succ,col,col,ih (j+1) (by omega),ih j hj,
    show j+1+d=j+d+1 by omega]
 | succ u ih=>
  rw[delta_succ,delta_succ,row,row,ih (i+1) j (by omega) hj,ih i j hi hj,
   show i+1+c=i+c+1 by omega]
def Degree(F:Table)(u v r:ℕ):Prop:=
 ∃k, ∀i j:ℕ,k≤ i+j→(0<u→k≤ i)→(0<v→k≤j)→delta u v F i j=r
variable{F G:Table}{u v r s:ℕ}
theorem Degree.unique(h:Degree F u v r)(h':Degree F u v s):r=s:=by
 obtain⟨k,h⟩:=h
 obtain⟨l,h'⟩:=h'
 have h1:=h (k+l) (k+l) (by omega) (by omega) (by omega)
 have h2:=h' (k+l) (k+l) (by omega) (by omega) (by omega)
 omega
theorem Degree.up_left{t:ℕ}(h:Degree G u v r)
  (step:∀i j,t≤ i→ row F i j=G (i+1) j):
  Degree F (u+1) v r:=by
 obtain⟨k,h⟩:=h
 refine⟨k+t,?_⟩
 intro i j _ hi hj
 specialize hi (Nat.succ_pos u)
 rw[delta_row]
 exact(delta_shift (a:=t) (b:=0) (c:=1) (d:=0)
  (fun i j h _=>step i j h) u v i j (by omega) (Nat.zero_le _)).trans
  (h _ _ (by omega) (by omega) (by omega))
theorem Degree.up_right{t:ℕ}(h:Degree G u v r)
  (step:∀i j,t≤j→col F i j=G i (j+1)):
  Degree F u (v+1) r:=by
 obtain⟨k,h⟩:=h
 refine⟨k+t,?_⟩
 intro i j _ hi hj
 specialize hj (Nat.succ_pos v)
 rw[delta_col]
 exact(delta_shift (a:=0) (b:=t) (c:=0) (d:=1)
  (fun i j _ h=>step i j h) u v i j (Nat.zero_le _) (by omega)).trans
  (h _ _ (by omega) (by omega) (by omega))
universe uK
variable{K L:Type uK} [Field K][Field L][Algebra K L]
def H(A B:Submodule K L):Table:=fun i j=>Hilb A B i j
variable{A B:Submodule K L} [Module.Finite K A][Module.Finite K B]
variable{z:L}{t:ℕ}
theorem SectionAt.left(sec:SectionAt B A z t)(ha:(1:L)∈A)
  (h : Degree (H («over» (IntermediateField.adjoin K {z}) A)
   («over» (IntermediateField.adjoin K {z}) B)) u v r) :
  Degree (H A B) (u+1) v r:=by
 apply h.up_left (t:=t)
 intro i j hi
 have h':=sec.step ha j i hi
 rw[hilb_swap,hilb_swap B A j i,hilb_swap B A j (i+1)] at h'
 simp only[row,H]
 omega
theorem SectionAt.right(sec:SectionAt A B z t)(hb:(1:L)∈B)
  (h : Degree (H («over» (IntermediateField.adjoin K {z}) A)
   («over» (IntermediateField.adjoin K {z}) B)) u v r) :
  Degree (H A B) u (v+1) r:=by
 apply h.up_right (t:=t)
 intro i j hj
 have h':=sec.step hb i j hj
 simp only[col,H]
 omega
theorem degree_exists[Infinite K](ha:(1:L)∈A)(hb:(1:L)∈B)
  (ca:Cover A)(cb:Cover B)(u v:ℕ)
  (h:Growth (Rk A) (u+v)):∃r,0<r∧Degree (H A B) u v r:=by
 induction u generalizing K with
 | zero=>
  induction v generalizing K with
  | zero=>
   obtain⟨r,k,hr,hs⟩:=constant_cells ha hb ca cb h
   refine⟨r,hr,k,fun i j hij _ _=> ?_⟩
   change (Hilb A B i j:ℤ)=_
   rw[hs i j hij]
  | succ v ih=>
   rw[zero_add] at h
   have hB:=h.transport ha hb ca cb
   obtain⟨g,_,t,sec⟩:=has_section A B hB.transcendent
    (fun i:Empty=>nomatch i) (fun i=>nomatch i)
   let E:=IntermediateField.adjoin K {g.val}
   have:Infinite E:=Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
   have h':=(hB.section hb sec).transport (over_mem E hb) (over_mem E ha)
    (cb.extend E) (ca.extend E)
   obtain ⟨r,hr,hd⟩ := ih (K:=↥E) (A:=«over» E A) (B:=«over» E B) (over_mem E ha) (over_mem E hb) (ca.extend E) (cb.extend E)
    (by rw[zero_add];exact h')
   exact⟨r,hr,sec.right hb hd⟩
 | succ u ih=>
  rw[Nat.succ_add] at h
  obtain⟨g,_,t,sec⟩:=has_section B A h.transcendent
   (fun i:Empty=>nomatch i) (fun i=>nomatch i)
  let E:=IntermediateField.adjoin K {g.val}
  have:Infinite E:=Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
  obtain ⟨r,hr,hd⟩ := ih (K:=↥E) (A:=«over» E A) (B:=«over» E B) (over_mem E ha) (over_mem E hb) (ca.extend E) (cb.extend E)
   (h.section ha sec)
  exact⟨r,hr,sec.left ha hd⟩
end
/- AtlasDegrees71 -/
section
open Module
universe uK
variable{K L:Type uK} [Field K][Field L][Algebra K L]
variable{A B:Submodule K L}{r s t:ℕ}
theorem degree_curve(p:Degree (H A B) 1 0 s)
  (q:Degree (H A B) 0 1 t):Curve A B s t:=by
 obtain⟨k,h⟩:=p
 obtain⟨l,u⟩:=q
 refine⟨k+l,?_⟩
 intro a b ha hb m n
 have hp (i:ℕ) (hi:k≤ i):Hilb A B (i+1) b=Hilb A B i b+s:=by
  have he:=h i b (by omega) (by omega) (by omega)
  change (Hilb A B (i+1) b:ℤ)-Hilb A B i b=_ at he
  omega
 have hq (j:ℕ) (hj:l≤j):Hilb A B a (j+1)=Hilb A B a j+t:=by
  have he:=u a j (by omega) (by omega) (by omega)
  change (Hilb A B a (j+1):ℤ)-Hilb A B a j=_ at he
  omega
 have hm:Hilb A B (m+a) b=Hilb A B a b+m*s:=by
  induction m with
  | zero=>simp
  | succ m ih=>
   rw[Nat.succ_add,Nat.succ_mul,hp _ (by omega),ih]
   omega
 have hn:Hilb A B a (b+n)=Hilb A B a b+n*t:=by
  induction n with
  | zero=>simp
  | succ n ih=>
   rw[←Nat.add_assoc,Nat.succ_mul,hq _ (by omega),ih]
   omega
 omega
theorem quadratic_sum(f:ℕ→ℕ)(k r:ℕ)(h0:f k≤f (k+1))
  (hr:∀i≥k,(f (i+1+1):ℤ)-f (i+1)-(f (i+1)-f i)=r):
  ∀m≥k,r*m^2≤2*f m+((2*k+1)*r)*(m+1):=by
 have step (x:ℕ):r*x+f (k+x)≤f (k+x+1):=by
  induction x with
  | zero=>simpa using h0
  | succ x ih=>
   have:=hr (k+x) (by omega)
   rw[←Nat.add_assoc k,Nat.mul_succ]
   omega
 have sq (x:ℕ):r*x^2≤2*f (k+x)+r*x:=by
  induction x with
  | zero=>simp
  | succ x ih=>
   rw[←Nat.add_assoc k]
   nlinarith only[ih,step x]
 intro m hm
 obtain⟨x,rfl⟩:=Nat.exists_eq_add_of_le hm
 nlinarith [sq x,Nat.zero_le (k*k*r),Nat.zero_le (k*r)]
theorem degree_quad[Module.Finite K A](ha:(1:L)∈A)(p:Degree (H A B) 2 0 r):
  Quadratic A B r:=by
 obtain⟨k,h⟩:=p
 refine⟨(2*k+1)*r,k,quadratic_sum _ k r ?_ ?_⟩
 · rw[hilb_zero_right,hilb_zero_right]
   exact rk_inc ha (Nat.le_succ _)
 · intro i hi
   exact h i 0 (by omega) (by omega) (by omega)
variable[Infinite K][Module.Finite K A][Module.Finite K B]{z:L}{k u v:ℕ}
theorem SectionAt.restrict_left(sec:SectionAt B A z k)
  (ha:(1:L)∈A)(hb:(1:L)∈B)(ca:Cover A)(cb:Cover B)
  (h:Growth (Rk A) (u+v+1))(p:Degree (H A B) (u+1) v r):
  Degree (H («over» (IntermediateField.adjoin K {z}) A)
   («over» (IntermediateField.adjoin K {z}) B)) u v r := by
 let E:=IntermediateField.adjoin K {z}
 have:Infinite E:=Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
 obtain⟨m,_,d⟩:=degree_exists (over_mem E ha) (over_mem E hb)
  (ca.extend E) (cb.extend E) u v (h.section ha sec)
 rw[p.unique (sec.left ha d)]
 exact d
omit [Infinite K] in
theorem SectionAt.right_growth(sec:SectionAt A B z k)
  (ha:(1:L)∈A)(hb:(1:L)∈B)(ca:Cover A)(cb:Cover B)
  {n:ℕ}(h:Growth (Rk A) (n+1)):
  Growth (Rk («over» (IntermediateField.adjoin K {z}) A)) n := by
 let E:=IntermediateField.adjoin K {z}
 exact((h.transport ha hb ca cb).section hb sec).transport (over_mem E hb) (over_mem E ha)
  (cb.extend E) (ca.extend E)
theorem SectionAt.restrict_right(sec:SectionAt A B z k)
  (ha:(1:L)∈A)(hb:(1:L)∈B)(ca:Cover A)(cb:Cover B)
  (h:Growth (Rk A) (u+v+1))(p:Degree (H A B) u (v+1) r):
  Degree (H («over» (IntermediateField.adjoin K {z}) A)
   («over» (IntermediateField.adjoin K {z}) B)) u v r := by
 let E:=IntermediateField.adjoin K {z}
 have:Infinite E:=Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
 obtain⟨m,_,d⟩:=degree_exists (over_mem E ha) (over_mem E hb)
  (ca.extend E) (cb.extend E) u v (sec.right_growth ha hb ca cb h)
 rw[p.unique (sec.right hb d)]
 exact d
theorem index_two(ha:(1:L)∈A)(hb:(1:L)∈B)(ca:Cover A)(cb:Cover B)
  (h:Growth (Rk A) 2)(p:Degree (H A B) 2 0 r)
  (q:Degree (H A B) 1 1 s)(w:Degree (H A B) 0 2 t):
  r*t≤ s^2:=by
 obtain⟨g,_,k,sec⟩:=has_section A B (h.transport ha hb ca cb).transcendent
  (fun i:Empty=>nomatch i) (fun i=>nomatch i)
 let E:=IntermediateField.adjoin K {g.val}
 have h':=sec.right_growth ha hb ca cb h
 obtain⟨e,he⟩:=h'.constants (over_mem E ha) (ca.extend E)
 exact affine_index ha hb sec he (degree_quad ha p)
  (degree_curve (sec.restrict_right ha hb ca cb h q) (sec.restrict_right ha hb ca cb h w))
theorem mixed_index(ha:(1:L)∈A)(hb:(1:L)∈B)(ca:Cover A)(cb:Cover B)
  (u v:ℕ)(h:Growth (Rk A) (u+v+2))(p:Degree (H A B) (u+2) v r)
  (q:Degree (H A B) (u+1) (v+1) s)(w:Degree (H A B) u (v+2) t):
  r*t≤ s^2:=by
 induction u generalizing K with
 | zero=>
  induction v generalizing K with
  | zero=>exact index_two ha hb ca cb h p q w
  | succ v ih=>
   obtain⟨g,_,k,sec⟩:=has_section A B (h.transport ha hb ca cb).transcendent
    (fun i:Empty=>nomatch i) (fun i=>nomatch i)
   let E:=IntermediateField.adjoin K {g.val}
   have:Infinite E:=Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
   apply ih (K:=↥E) (A:=«over» E A) (B:=«over» E B) (over_mem E ha) (over_mem E hb)
    (ca.extend E) (cb.extend E) (sec.right_growth ha hb ca cb h)
   · exact sec.restrict_right ha hb ca cb (by convert h using 1;omega) p
   · exact sec.restrict_right ha hb ca cb (by convert h using 1;omega) q
   · exact sec.restrict_right ha hb ca cb h w
 | succ u ih=>
  obtain⟨g,_,k,sec⟩:=has_section B A h.transcendent
   (fun i:Empty=>nomatch i) (fun i=>nomatch i)
  let E:=IntermediateField.adjoin K {g.val}
  have:Infinite E:=Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
  apply ih (K:=↥E) (A:=«over» E A) (B:=«over» E B) (over_mem E ha) (over_mem E hb)
   (ca.extend E) (cb.extend E) (by simpa only[Nat.succ_add] using h.section ha sec)
  · exact sec.restrict_left ha hb ca cb (by convert h using 1;omega) p
  · exact sec.restrict_left ha hb ca cb h q
  · exact sec.restrict_left ha hb ca cb (by convert h using 1;omega) w
end
/- AtlasContain71 -/
section
universe uK
variable{K L:Type uK} [Field K][Field L][Algebra K L]
def Dominates(A B:Submodule K L):Prop:= ∃c:L,c≠0∧ ∀b∈B,c*b∈A
variable{A B:Submodule K L}
theorem Dominates.extend(h:Dominates A B)(E:Type uK)[Field E][Algebra E L]:
  Dominates («over» E A) («over» E B) := by
 obtain⟨c,hc,hs⟩:=h
 refine⟨c,hc,?_⟩
 have le : «over» E B ≤ («over» E A).comap (LinearMap.mulLeft E c) := by
  apply Submodule.span_le.mpr
  exact fun x hx=>over_mem E (hs x hx)
 exact fun x hx=>le hx
theorem Dominates.rk_le[Module.Finite K A](h:Dominates A B)(n:ℕ):
  Rk B n≤Rk A n:=by
 obtain⟨c,hc,hs⟩:=h
 have le:(B^n:Submodule K L).map (LinearMap.mulLeft K (c^n))≤A^n:=by
  rintro _ ⟨x,hx,rfl⟩
  change c^n*x∈A^n
  refine Submodule.pow_induction_on_left' B
   (C:=fun j y _=>c^j*y∈A^j) ?_ ?_ ?_ hx
  · intro r
    simp
  · intro x y i _ _ h1 h2
    rw[mul_add]
    exact Submodule.add_mem _ h1 h2
  · intro x h1 i y _ h2
    rw[pow_succ' c i,pow_succ' A i,mul_mul_mul_comm]
    exact Submodule.mul_mem_mul (hs x h1) h2
 have:=finite_pow A n
 have bound:=Submodule.finrank_mono le
 rw[scale_rank _ (pow_ne_zero _ hc)] at bound
 exact bound
def diff(f:ℕ→ℤ)(m:ℕ):=f (m+1)-f m
def term(A:Submodule K L)(m:ℕ):ℤ:=Rk A m
def Coeff(f:ℕ→ℤ)(d:ℕ)(c:ℤ):Prop:= ∃k:ℕ, ∀m≥k,(diff^[d] f) m=c
theorem Degree.pure_left{d c:ℕ}(h:Degree (H A B) d 0 c):Coeff (term A) d c:=by
 obtain⟨k,h⟩:=h
 have eq (n i:ℕ):diff^[n] (term A) i=delta n 0 (H A B) i 0:=by
  induction n generalizing i with
  | zero=>simp[delta,term,H,hilb_zero_right]
  | succ n ih=>
   rw[delta_succ,Function.iterate_succ_apply' diff]
   simp only[row,diff,ih]
 refine⟨k,?_⟩
 intro m hm
 rw[eq]
 exact h _ _ (by omega) (by omega) (by omega)
theorem Degree.pure_right{d c:ℕ}(h:Degree (H A B) 0 d c):Coeff (term B) d c:=by
 obtain⟨k,h⟩:=h
 have eq (n i:ℕ):diff^[n] (term B) i=delta 0 n (H A B) 0 i:=by
  induction n generalizing i with
  | zero=>simp[delta,term,H,hilb_zero_left]
  | succ n ih=>
   rw[delta_zero_succ,Function.iterate_succ_apply' diff]
   simp only[col,diff,ih]
 refine⟨k,?_⟩
 intro m hm
 rw[eq]
 exact h _ _ (by omega) (by omega) (by omega)
theorem eventually_positive{f:ℕ→ℤ}{d:ℕ}(h:∃k:ℕ, ∀n≥k,0<diff^[d] f n):
  ∃k:ℕ, ∀n≥k,0<f n:=by
 induction d with
 | zero=>exact h
 | succ d ih=>
  apply ih
  obtain⟨k,h⟩:=h
  let g:=diff^[d] f
  have aux (n:ℕ):g k+n≤g (k+n):=by
   induction n with
   | zero=>simp
   | succ n ih=>
    have hn:=h (k+n) (by omega)
    rw[Function.iterate_succ_apply'] at hn
    change 0<g (k+n+1)-g (k+n) at hn
    rw[←Nat.add_assoc]
    omega
  refine⟨k+(g k).natAbs+1,?_⟩
  intro n hn
  change 0<g n
  have h':=aux (n-k)
  rw[Nat.add_sub_of_le (by omega)] at h'
  omega
theorem Coeff.compare{f g:ℕ→ℤ}{d:ℕ}{r s:ℤ}
  (p:Coeff f d r)(q:Coeff g d s)(h:∃k:ℕ, ∀n≥k,f n≤g n):r≤ s:=by
 by_contra! hn
 obtain⟨a,p⟩:=p
 obtain⟨b,q⟩:=q
 obtain⟨c,h⟩:=h
 have he (m n:ℕ):diff^[m] (fun i=>f i-g i) n=diff^[m] f n-diff^[m] g n:=by
  induction m generalizing n with
  | zero=>rfl
  | succ m ih=>
   simp only[Function.iterate_succ_apply',diff,ih]
   omega
 have hp:∃k:ℕ, ∀n≥k,0<diff^[d] (fun i=>f i-g i) n:=by
  refine⟨a+b,?_⟩
  intro n hn'
  rw[he,p _ (by omega),q _ (by omega)]
  omega
 obtain⟨k,hk⟩:=eventually_positive hp
 specialize hk (k+c) (by omega)
 specialize h (k+c) (by omega)
 omega
theorem degree_step_one[Infinite K][Module.Finite K A][Module.Finite K B]
  (ha:(1:L)∈A)(hb:(1:L)∈B)(ca:Cover A)(cb:Cover B)
  (inc:Dominates A B)(n:ℕ)(h:Growth (Rk A) (n+1))
  {r s:ℕ}(p:Degree (H A B) (n+1) 0 r)(q:Degree (H A B) n 1 s):s≤r:=by
 induction n generalizing K with
 | zero=>
  have hn:=q.pure_right.compare p.pure_left
   ⟨0,fun i _=>Int.ofNat_le.mpr (inc.rk_le i)⟩
  exact Int.ofNat_le.mp hn
 | succ n ih=>
  obtain⟨g,_,k,sec⟩:=has_section B A h.transcendent
   (fun i:Empty=>nomatch i) (fun i=>nomatch i)
  let E:=IntermediateField.adjoin K {g.val}
  have:Infinite E:=Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
  exact ih (K:=↥E) (A:=«over» E A) (B:=«over» E B) (over_mem E ha) (over_mem E hb)
   (ca.extend E) (cb.extend E) (inc.extend E) (h.section ha sec)
   (sec.restrict_left ha hb ca cb h p) (sec.restrict_left ha hb ca cb h q)
end
/- AtlasProfile71 -/
section
open Module
universe uK
variable{K L:Type uK} [Field K][Field L][Algebra K L]
structure Systems(A B:Submodule K L) (n:ℕ):Prop where
 oneA:(1:L)∈A
 oneB:(1:L)∈B
 covA:Cover A
 covB:Cover B
 inc:Dominates A B
 growth:Growth (Rk A) n
structure Profile(A B:Submodule K L) (n:ℕ) where
 sys:Systems A B n
 d:ℕ→ℕ
 pos:∀i≤n,0<d i
 degree:∀i j,i+j=n→Degree (H A B) i j (d j)
variable{A B:Submodule K L}{n:ℕ}
def Profile.val(p:Profile A B n)(i:ℕ):ℚ:=(p.d i:ℚ)/(p.d 0:ℚ)
theorem Profile.val_zero(p:Profile A B n):p.val 0=1:=
 div_self (by exact_mod_cast (p.pos 0 (Nat.zero_le _)).ne')
theorem Profile.val_pos(p:Profile A B n){i:ℕ}(hi:i≤n):0<p.val i:=
 div_pos (by exact_mod_cast p.pos i hi) (by exact_mod_cast p.pos 0 (Nat.zero_le _))
theorem Profile.left(p:Profile A B n):Coeff (term A) n (p.d 0):=
 (p.degree n 0 rfl).pure_left
theorem Profile.right(p:Profile A B n):Coeff (term B) n (p.d n):=
 (p.degree 0 n (Nat.zero_add n)).pure_right
variable[Infinite K][Module.Finite K A][Module.Finite K B]
def Systems.profile(sys:Systems A B n):Profile A B n:=by
 classical
 have ex (i:ℕ) (hi:i≤n):∃r,0<r∧Degree (H A B) (n-i) i r:=by
  exact degree_exists sys.oneA sys.oneB sys.covA sys.covB _ _
   (by rw[Nat.sub_add_cancel hi];exact sys.growth)
 choose! d hd he using ex
 refine⟨sys,d,hd,?_⟩
 intro i j hij
 simpa only[show n-j=i by omega] using he j (by omega)
theorem Profile.index(p:Profile A B n)(i:ℕ)(hi:i+2≤n):
  p.d i*p.d (i+2)≤p.d (i+1)^2:=by
 let s:=p.sys
 let j:=n-(i+2)
 exact mixed_index s.oneA s.oneB s.covA s.covB j i
  (by rw[show j+i+2=n by unfold j;omega];exact s.growth)
  (p.degree _ _ (by unfold j;omega)) (p.degree _ _ (by unfold j;omega))
  (p.degree _ _ (by unfold j;omega))
theorem Profile.norm_index(p:Profile A B n)(i:ℕ)(hi:i+2≤n):
  p.val i*p.val (i+2)≤p.val (i+1)^2:=by
 unfold val
 rw[div_mul_div_comm,div_pow,pow_two (p.d 0:ℚ)]
 exact div_le_div_of_nonneg_right (by exact_mod_cast p.index i hi) (by positivity)
theorem Profile.step(p:Profile A B n)(i:ℕ)(hi:i+1≤n):
  p.val (i+1)≤p.val i:=by
 induction i with
 | zero=>
  let s:=p.sys
  have aux:=degree_step_one s.oneA s.oneB s.covA s.covB s.inc (n-1)
   (by rw[Nat.sub_add_cancel hi];exact s.growth)
   (p.degree _ _ (by omega)) (p.degree _ _ (by omega))
  exact div_le_div_of_nonneg_right (by exact_mod_cast aux) (by positivity)
 | succ i ih=>
  have hx:=p.norm_index i hi
  have hy:=ih (by omega)
  apply le_of_mul_le_mul_left _ (p.val_pos (i:=i) (by omega))
  exact hx.trans (by rw[pow_two];exact mul_le_mul_of_nonneg_right hy (p.val_pos (by omega)).le)
def Profile.three(p:Profile A B n)(hn:3≤n){R:ℚ}
  (hR:R≤p.val 3):Iris71.Residual3 R where
 r₁:=p.val 1
 r₂:=p.val 2
 r₃:=p.val 3
 bound:=(p.step 0 (by omega)).trans_eq p.val_zero
 step₂:=p.step 1 (by omega)
 step₃:=p.step 2 hn
 rank:=hR
 hodge₁:=by simpa[p.val_zero] using p.norm_index 0 (by omega)
 hodge₂:=p.norm_index 1 hn
def Profile.four(p:Profile A B 4){R:ℚ}(hR:R≤p.val 4):Iris71.Residual4 R where
 toResidual3:=p.three (by decide) (hR.trans (p.step 3 le_rfl))
 r₄:=p.val 4
 step₄:=p.step 3 le_rfl
 rank₄:=hR
 hodge₃:=p.norm_index 2 le_rfl
omit [Infinite K] [Module.Finite K A] [Module.Finite K B] in
theorem Profile.rank_bound(p:Profile A B n){N:ℕ}{f:ℕ→ℤ}
  (hf:Coeff f n N)(le:∀m:ℕ,f m≤term B m):
  (N:ℚ)/(p.d 0:ℚ)≤p.val n:=by
 apply div_le_div_of_nonneg_right _ (by positivity)
 exact_mod_cast (Int.ofNat_le.mp (hf.compare p.right ⟨0,fun i _=>le i⟩))
theorem cubic_monomial(a:ℕ):
  Coeff (fun m=>(a:ℤ)*m^3) 3 (6*(a:ℤ)):=by
 refine⟨0,fun m _=> ?_⟩
 simp only[Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
 ring
theorem quartic_monomial(a:ℕ):
  Coeff (fun m=>(a:ℤ)*m^4) 4 (24*(a:ℤ)):=by
 refine⟨0,fun m _=> ?_⟩
 simp only[Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
 ring
omit [Infinite K] [Module.Finite K A] [Module.Finite K B] in
theorem Profile.rank_three(p:Profile A B 3){a:ℕ}(h:∀m:ℕ,a*m^3≤Rk B m):
  6*(a:ℚ)/p.d 0≤p.val 3:=by
 have hc:Coeff (fun m=>(a:ℤ)*m^3) 3 ((6*a:ℕ):ℤ):=by
  push_cast
  exact cubic_monomial a
 simpa using p.rank_bound hc (fun m=>by unfold term;exact_mod_cast h m)
omit [Infinite K] [Module.Finite K A] [Module.Finite K B] in
theorem Profile.rank_four(p:Profile A B 4){a:ℕ}(h:∀m:ℕ,a*m^4≤Rk B m):
  24*(a:ℚ)/p.d 0≤p.val 4:=by
 have hc:Coeff (fun m=>(a:ℤ)*m^4) 4 ((24*a:ℕ):ℤ):=by
  push_cast
  exact quartic_monomial a
 simpa using p.rank_bound hc (fun m=>by unfold term;exact_mod_cast h m)
end
/- AtlasPolynomial71 -/
section
open Module MvPolynomial
universe uK
variable{σ K L:Type uK} [Field K][Field L][Algebra K L]
variable{A B:Submodule K L}{φ:MvPolynomial σ K →ₐ[K] L}
structure RationalModel(φ:MvPolynomial σ K →ₐ[K] L):Prop where
 injective:Function.Injective φ
 generate:∀x:L, ∃p q,φ q≠0∧φ p/φ q=x
theorem fraction_model(K σ:Type uK)[Field K]:
  RationalModel (IsScalarTower.toAlgHom K (MvPolynomial σ K)
   (FractionRing (MvPolynomial σ K))):=by
 let R:=MvPolynomial σ K
 constructor
 · exact IsFractionRing.injective R _
 · intro x
   obtain⟨p,q,hq,he⟩:=IsFractionRing.div_surjective R x
   exact⟨p,q,(map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hq),he⟩
theorem RationalModel.cover(h:RationalModel φ)
  (hA : (1:L) ∈ A) (vars : ∀ i, φ («X» i) ∈ A) : Cover A := by
 have hp (f:MvPolynomial σ K):∃m:ℕ,φ f∈A^m:=by
  induction f using MvPolynomial.induction_on with
  | C a=>
   refine⟨0,?_⟩
   rw[show C a=algebraMap K (MvPolynomial σ K) a from rfl,φ.commutes]
   simp
  | add p q h1 h2=>
   obtain⟨m,hm⟩:=h1
   obtain⟨n,hn⟩:=h2
   refine⟨max m n,?_⟩
   rw[map_add]
   exact Submodule.add_mem _ (pow_inc hA (le_max_left _ _) hm) (pow_inc hA (le_max_right _ _) hn)
  | mul_X p i h1=>
   obtain⟨m,hm⟩:=h1
   refine⟨m+1,?_⟩
   rw[map_mul,pow_succ]
   exact Submodule.mul_mem_mul hm (vars i)
 apply cover_from_ratios
 intro x
 obtain⟨p,q,hq,rfl⟩:=h.generate x
 obtain⟨m,hm⟩:=hp p
 obtain⟨n,hn⟩:=hp q
 refine⟨max m n,φ q,hq,pow_inc hA (le_max_right _ _) hn,?_⟩
 rw[mul_div_cancel₀ _ hq]
 exact pow_inc hA (le_max_left _ _) hm
def scaled(φ:MvPolynomial σ K →ₐ[K] L)(V:Submodule K (MvPolynomial σ K))
  (c:L):Submodule K L:=
 (V.map φ.toLinearMap).map (LinearMap.mulLeft K c)
theorem scaled_rank(hφ:Function.Injective φ)(V:Submodule K (MvPolynomial σ K))
  {c:L}(hc:c≠0):
  finrank K (scaled φ V c)=finrank K V:=by
 unfold scaled
 rw[scale_rank _ hc]
 exact(Submodule.equivMapOfInjective φ.toLinearMap hφ V).symm.finrank_eq
theorem scaled_mem{V:Submodule K (MvPolynomial σ K)}{f:MvPolynomial σ K}
  (hf:f∈V)(c:L):c*φ f∈scaled φ V c:=⟨_,⟨_,hf,rfl⟩,rfl⟩
theorem scaled_dominates{M V:Submodule K (MvPolynomial σ K)}{c:L}
  (hc:c≠0)(h:V≤M):Dominates (M.map φ.toLinearMap) (scaled φ V c):=by
 refine⟨c⁻¹,inv_ne_zero hc,?_⟩
 rintro _ ⟨_,⟨f,hf,rfl⟩,rfl⟩
 change c⁻¹*(c*φ f)∈_
 rw[inv_mul_cancel_left₀ hc]
 exact Submodule.mem_map_of_mem (h hf)
theorem map_rank(hφ:Function.Injective φ)(V:Submodule K (MvPolynomial σ K))(m:ℕ):
  Rk (V.map φ.toLinearMap) m=finrank K (V^m:Submodule K (MvPolynomial σ K)):=by
 unfold Rk
 rw[←Submodule.map_pow]
 exact(Submodule.equivMapOfInjective φ.toLinearMap hφ _).symm.finrank_eq
def enlarge(V:Submodule K (MvPolynomial σ K)):Submodule K (MvPolynomial σ K):=
 Submodule.span K {p | ∃f∈V, ∃e:σ →₀ ℕ,(∀i,e i≤1)∧p=f*monomial e 1}
theorem enlarged{V:Submodule K (MvPolynomial σ K)}{f:MvPolynomial σ K}
  (hf:f∈V){e:σ →₀ ℕ}(he:∀i,e i≤1):
  f*monomial e 1∈enlarge V:=Submodule.subset_span ⟨f,hf,e,he,rfl⟩
theorem enlarge_le{V M:Submodule K (MvPolynomial σ K)}
  (h:∀f∈V, ∀e:σ →₀ ℕ,(∀i,e i≤1)→f*monomial e 1∈M):
  enlarge V≤M:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨f,hf,e,he,rfl⟩
 exact h f hf e he
theorem normalized{V:Submodule K (MvPolynomial σ K)}
  (mod:RationalModel φ){f:MvPolynomial σ K}(hf:f∈V)(hn:f≠0):
  1∈scaled φ (enlarge V) (φ f)⁻¹∧Cover (scaled φ (enlarge V) (φ f)⁻¹):=by
 classical
 have hφ:=(map_ne_zero_iff _ mod.injective).mpr hn
 have padded (e:σ →₀ ℕ) (he:∀i,e i≤1):
   φ (monomial e 1)∈scaled φ (enlarge V) (φ f)⁻¹:=by
  have hh:=scaled_mem (φ:=φ) (enlarged hf he) (φ f)⁻¹
  rwa[map_mul,inv_mul_cancel_left₀ hφ] at hh
 have h0:=padded 0 (by simp)
 rw[monomial_zero',map_one,map_one] at h0
 refine⟨h0,mod.cover h0 ?_⟩
 intro i
 apply padded (Finsupp.single i 1)
 intro j
 by_cases h:i=j<;>simp[h]
variable[Infinite K][Fintype σ]
theorem polynomial_profile(ord:MonomialOrder σ)(mod:RationalModel φ)
  (M V:Submodule K (MvPolynomial σ K))[Module.Finite K M][Module.Finite K V]
  (one : (1:MvPolynomial σ K) ∈ M) (vars : ∀ i, «X» i ∈ M)
  (hv:V≠ ⊥)(en:enlarge V≤M)
  (growth:Growth (Rk (M.map φ.toLinearMap)) (Fintype.card σ)):
  ∃(c:L) (p:Profile (M.map φ.toLinearMap) (scaled φ (enlarge V) c) (Fintype.card σ)),
   c≠0∧(∀q:ℕ,finrank K V*q^Fintype.card σ≤Rk (scaled φ (enlarge V) c) q) ∧
   (∀q:ℕ,Rk (M.map φ.toLinearMap) q=finrank K (M^q:Submodule K (MvPolynomial σ K))) ∧
   (∀i≤Fintype.card σ,0<p.val i):=by
 obtain⟨f,hf,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hv
 let c:=(φ f)⁻¹
 have hc:c≠0:=inv_ne_zero ((map_ne_zero_iff _ mod.injective).mpr hn)
 have h1:(1:L)∈M.map φ.toLinearMap:=⟨1,one,map_one φ⟩
 have cv:=mod.cover h1 (fun i=>Submodule.mem_map_of_mem (vars i))
 obtain⟨h2,hc2⟩:=normalized mod hf hn
 have:Module.Finite K (enlarge V):=
  Submodule.finiteDimensional_of_le (K:=K) (V:=MvPolynomial σ K) en
 have:Module.Finite K (scaled φ (enlarge V) c):=by unfold scaled;infer_instance
 let s:Systems (M.map φ.toLinearMap) (scaled φ (enlarge V) c) (Fintype.card σ):=
  ⟨h1,h2,cv,hc2,scaled_dominates hc en,growth⟩
 refine⟨c,s.profile,hc,?_,map_rank mod.injective M,fun _ hi=>s.profile.val_pos hi⟩
 exact rank_padding ord mod.injective hc V
  (fun _ h e he=>scaled_mem (enlarged h he) _)
end
/- AtlasBox71 -/
section
open Finset MvPolynomial
open scoped Pointwise
def Triangle(D m:ℕ):=
 Σ z:Fin (m+1),Σ y:Fin (2*(m-z.val)+1),Fin (D-z.val-y.val+1)
instance (D m:ℕ):Fintype (Triangle D m):=by unfold Triangle;infer_instance
theorem triangle_row{D m z:ℕ}(hd:2*m≤D)(hz:z≤ m):
  ∑y∈range (2*(m-z)+1),(D-z-y+1)=(2*(m-z)+1)*(D-m+1):=by
 let n:=2*(m-z)+1
 have hsum: ∑y∈range n,(D-z-y+1) + ∑y∈range n,y=n*(D-z+1):=by
  rw[←sum_add_distrib]
  calc
   _= ∑_∈range n,(D-z+1):=by
    apply sum_congr rfl
    intro y hy
    have hy':=mem_range.mp hy
    unfold n at hy'
    omega
   _=_:=by simp
 have hlast: ∑y∈range n,y=n*(m-z):=by
  apply Nat.eq_of_mul_eq_mul_right (by decide:0<2)
  rw[sum_range_id_mul_two,mul_assoc]
  congr 1
  unfold n
  omega
 rw[hlast,show D-z+1=D-m+1+(m-z) by omega,mul_add] at hsum
 exact Nat.add_right_cancel hsum
theorem triangle_sum(m:ℕ):
  ∑z∈range (m+1),(2*(m-z)+1)=(m+1)^2:=by
 induction m with
 | zero=>simp
 | succ m ih=>
  rw[sum_range_succ']
  simp only[Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
  ring
theorem triangle_card{D m:ℕ}(hd:2*m≤D):
  Fintype.card (Triangle D m)=(m+1)^2*(D-m+1):=by
 unfold Triangle
 simp only[Fintype.card_sigma,Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun z=> ∑y:Fin (2*(m-z)+1),(D-z-y.val+1))]
 calc
  _= ∑z∈range (m+1),(2*(m-z)+1)*(D-m+1):=by
   apply sum_congr rfl
   intro z hz
   rw[Fin.sum_univ_eq_sum_range (fun y=>D-z-y+1)]
   exact triangle_row hd (by simpa using hz)
  _=_:=by rw[←sum_mul,triangle_sum]
variable{σ ι:Type*} [Fintype σ](E:(Fin 3 ⊕ ι) ≃ σ)
def xSlot(i:Fin 3):=E (.inl i)
def seedSlot(i:ι):=E (.inr i)
def packExp(x y z:ℕ)(a:ι→ℕ):σ →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm fun i=>Sum.elim ![x,y,z] a (E.symm i)
@[simp] theorem pack_jet (x y z:ℕ) (a:ι→ℕ) (i:Fin 3):
  packExp E x y z a (xSlot E i)= ![x,y,z] i:=by
 change Sum.elim ![x,y,z] a (E.symm (E _))=_
 simp
@[simp] theorem pack_seed (x y z:ℕ) (a:ι→ℕ) (i:ι):
  packExp E x y z a (seedSlot E i)=a i:=by
 change Sum.elim ![x,y,z] a (E.symm (E _))=_
 simp
omit [Fintype σ] in
theorem exp_ext{p q:σ →₀ ℕ}(h:∀i,p (xSlot E i)=q (xSlot E i))
  (k:∀i,p (seedSlot E i)=q (seedSlot E i)):p=q:=by
 ext j
 obtain⟨i,rfl⟩:=E.surjective j
 cases i with
 | inl i=>exact h i
 | inr i=>exact k i
def box(D w:ℕ)(A:ι→ℕ):Set (σ →₀ ℕ):=
 {e | e (xSlot E 0)+e (xSlot E 1)+e (xSlot E 2)≤D ∧
  e (xSlot E 1)+2*e (xSlot E 2)≤w∧ ∀i,e (seedSlot E i)≤A i}
def depack{D m:ℕ}{A:ι→ℕ}(e:box E D (2*m) A):
  Triangle D m×(∀i,Fin (A i+1)):=by
 let a:=e.val (xSlot E 0)
 let b:=e.val (xSlot E 1)
 let c:=e.val (xSlot E 2)
 have h:a+b+c≤D∧b+2*c≤2*m:=⟨e.property.1,e.property.2.1⟩
 exact⟨⟨⟨c,by omega⟩,⟨b,by dsimp;omega⟩,⟨a,by dsimp;omega⟩⟩,
  fun i=>⟨_,Nat.lt_succ_of_le (e.property.2.2 i)⟩⟩
theorem tri_ext{D m:ℕ}{a b:Triangle D m}(hz:a.fst.val=b.fst.val)
  (hy:a.snd.fst.val=b.snd.fst.val)(hx:a.snd.snd.val=b.snd.snd.val):a=b:=by
 rcases a with ⟨⟨z,_⟩,⟨y,_⟩,⟨x,_⟩⟩
 rcases b with ⟨⟨z',_⟩,⟨y',_⟩,⟨x',_⟩⟩
 dsimp only at hz hy hx
 subst z' y' x'
 rfl
def boxEquiv{D m:ℕ}(hd:2*m≤D)(A:ι→ℕ):
  ↥(box E D (2*m) A) ≃ (Triangle D m×(∀i,Fin (A i+1))) where
 toFun:=depack E
 invFun:=by
  rintro ⟨⟨z,y,x⟩,a⟩
  refine⟨packExp E x.val y.val z.val (fun i=>(a i).val),?_⟩
  have hz:=z.isLt
  have hy:=y.isLt
  have hx:=x.isLt
  simp only[box,Set.mem_ofPred_eq,pack_jet,pack_seed,Matrix.cons_val_zero,Matrix.cons_val_one]
  change x.val+y.val+z.val≤D∧y.val+2*z.val≤2*m∧ ∀i,(a i).val≤A i
  exact⟨by omega,by omega,fun i=>Nat.le_of_lt_succ (a i).isLt⟩
 left_inv:=by
  intro e
  apply Subtype.ext
  apply exp_ext E
  · intro i
    fin_cases i<;>simp[depack]
  · intro i
    simp[depack]
 right_inv:=by
  rintro ⟨⟨⟨z,hz⟩,⟨y,hy⟩,⟨x,hx⟩⟩,a⟩
  apply Prod.ext
  · apply tri_ext<;>simp[depack]
  · funext i
    simp[depack]
section
variable[Fintype ι][DecidableEq ι]
theorem box_card{D m:ℕ}(hd:2*m≤D)(A:ι→ℕ)
  [Fintype (box E D (2*m) A)]:
  Fintype.card (box E D (2*m) A)=(m+1)^2*(D-m+1) * ∏i,(A i+1):=by
 rw[Fintype.card_congr (boxEquiv E hd A),Fintype.card_prod,triangle_card hd,Fintype.card_pi]
 simp
end
omit [Fintype σ] in
theorem box_zero:
  box E 0 0 (fun _=>0)=0:=by
 ext p
 rw[Set.mem_zero]
 constructor
 · rintro ⟨h,_,k⟩
   apply exp_ext E
   · intro i
     fin_cases i<;>simp<;>omega
   · intro i
     simpa using k i
 · rintro rfl
   simp[box]
theorem split_cap{q x y z m D:ℕ}(hd:2*m≤D)
  (ht:x+y+z≤q*D+D)(hw:y+2*z≤2*(q*m+m)):
  ∃x' y' z':ℕ,x'≤x∧y'≤y∧z'≤z ∧
   x'+y'+z'≤D∧y'+2*z'≤2*m ∧
   (x-x')+(y-y')+(z-z')≤q*D∧y-y'+2*(z-z')≤2*(q*m):=by
 have hD:=Nat.mul_le_mul_left q hd
 rw[←mul_assoc,mul_comm q 2,mul_assoc] at hD
 let a:=min z m
 let b:=min y (2*(m-a))
 have ha:a≤z∧a≤ m∧z-a≤q*m:=by unfold a;omega
 have hb:b≤y∧b+2*a≤2*m∧y-b+2*(z-a)≤2*(q*m):=by
  unfold b a;omega
 refine⟨min x (D-b-a),b,a,?_⟩
 omega
theorem box_powers{D m:ℕ}(hd:2*m≤D)(A:ι→ℕ)(q:ℕ):
  q•box E D (2*m) A=box E (q*D) (2*(q*m)) (fun i=>q*A i):=by
 induction q with
 | zero=>simp[box_zero]
 | succ q ih=>
  rw[succ_nsmul,ih]
  simp only[Nat.succ_mul q]
  ext e
  rw[Set.mem_add]
  constructor
  · rintro ⟨a,⟨ha,hb,hc⟩,b,⟨hd,he,hf⟩,rfl⟩
    simp only[box,Set.mem_ofPred_eq,Finsupp.add_apply]
    exact⟨by omega,by omega,fun i=>Nat.add_le_add (hc i) (hf i)⟩
  · rintro ⟨ht,hw,hseed⟩
    obtain⟨x,y,z,hx,hy,hz,hm,hn,hu,hv⟩:=split_cap hd ht hw
    let b:=packExp E x y z (fun i=>min (e (seedSlot E i)) (A i))
    have hb:b≤e:=by
     intro j
     obtain⟨i,rfl⟩:=E.surjective j
     cases i with
     | inl i=>
      change b (xSlot E i)≤e (xSlot E i)
      fin_cases i<;>simp[b]<;>assumption
     | inr i=>
      change b (seedSlot E i)≤e (seedSlot E i)
      simp[b]
    refine⟨e-b,?_,b,?_,tsub_add_cancel_of_le hb⟩
    · simp only[b,box,Set.mem_ofPred_eq,Finsupp.tsub_apply,pack_jet,pack_seed]
      refine⟨hu,hv,?_⟩
      intro i
      have:e (seedSlot E i)≤q*A i+A i:=hseed i
      omega
    · simp only[b,box,Set.mem_ofPred_eq,pack_jet,pack_seed]
      exact⟨hm,hn,fun i=>min_le_right _ _⟩
def boxSpace(K:Type*)[Field K](D w:ℕ)(A:ι→ℕ):=
 restrictSupport K (box E D w A)
variable(K:Type*)[Field K][Fintype ι]
theorem finite_boxSpace{D m:ℕ}(hd:2*m≤D)(A:ι→ℕ):
  Module.Finite K (boxSpace E K D (2*m) A):=by
 classical
 letI:=Fintype.ofEquiv _ (boxEquiv E hd A).symm
 exact Module.Finite.of_basis (basisRestrictSupport K _)
theorem boxSpace_rank{D m:ℕ}(hd:2*m≤D)(A:ι→ℕ)(q:ℕ):
  Module.finrank K ((boxSpace E K D (2*m) A)^q:Submodule K (MvPolynomial σ K)) =
   (q*m+1)^2*(q*(D-m)+1) * ∏i,(q*A i+1):=by
 classical
 unfold boxSpace
 rw[←restrictSupport_nsmul,box_powers E hd]
 have hD:=Nat.mul_le_mul_left q hd
 rw[←mul_assoc,mul_comm q 2,mul_assoc] at hD
 letI:=Fintype.ofEquiv _ (boxEquiv E hD (fun i=>q*A i)).symm
 rw[Module.finrank_eq_card_basis (basisRestrictSupport K _),box_card E hD,Nat.mul_sub]
end
/- AtlasVolume71 -/
section
open Finset MvPolynomial Module
theorem diff_mul_linear(f:ℕ→ℤ)(a:ℤ)(d m:ℕ):
  (diff^[d+1] fun i:ℕ=>((i:ℤ)*a+1)*f i) m =
   ((m:ℤ)*a+1)*(diff^[d+1] f m)+(d+1:ℤ)*a*(diff^[d] f (m+1)):=by
 induction d generalizing m with
 | zero=>
  simp only[Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
  ring
 | succ d ih=>
  rw[Function.iterate_succ_apply',diff,ih,ih]
  simp only[Function.iterate_succ_apply',diff,Nat.cast_succ]
  ring
structure VolumeLaw(f:ℕ→ℕ) (d c:ℕ):Prop where
 lower:∀q,q^d≤f q
 upper:Upper f d
 lead:Coeff (fun q=>(f q:ℤ)) d ((d.factorial*c:ℕ):ℤ)
variable{f:ℕ→ℕ}{d c:ℕ}
theorem VolumeLaw.growth(h:VolumeLaw f d c):Growth f d:=by
 refine⟨h.upper,?_⟩
 rintro j rfl ⟨k,b,hb⟩
 let n:=k+b+1
 have hn:b<n:=by unfold n;omega
 have hp:0<n:=by omega
 have h1:=(h.lower n).trans (hb n (by unfold n;omega))
 rw[pow_succ,mul_comm (n^j)] at h1
 exact(Nat.not_le_of_gt hn) (Nat.le_of_mul_le_mul_right h1 (pow_pos hp j))
theorem VolumeLaw.one:VolumeLaw (fun _=>1) 0 1:=by
 exact⟨by simp,⟨0,1,by simp⟩,⟨0,by simp⟩⟩
theorem VolumeLaw.mul(h:VolumeLaw f d c){a:ℕ}(ha:0<a):
  VolumeLaw (fun q=>(q*a+1)*f q) (d+1) (a*c):=by
 constructor
 · intro q
   rw[pow_succ',←one_mul q]
   apply Nat.mul_le_mul _ (by simpa using h.lower q)
   simp only[one_mul]
   exact le_trans (Nat.le_mul_of_pos_right q ha) (Nat.le_succ _)
 · obtain⟨k,b,hb⟩:=h.upper
   refine⟨k+1,(a+1)*b,?_⟩
   intro q hq
   have h0:q*a+1≤(a+1)*q:=by rw[add_mul,one_mul,mul_comm a q];omega
   exact(Nat.mul_le_mul h0 (hb _ (by omega))).trans (by rw[pow_succ];exact le_of_eq (by ring))
 · obtain⟨k,hk⟩:=h.lead
   refine⟨k,?_⟩
   intro q hq
   simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.factorial_succ]
   rw[diff_mul_linear,Function.iterate_succ_apply',diff,hk _ (by omega),hk q hq]
   push_cast
   ring
theorem VolumeLaw.prod{ι:Type*}(A:ι→ℕ)(ha:∀i,0<A i)(s:Finset ι):
  VolumeLaw (fun q=> ∏i∈s,(q*A i+1)) s.card (∏i∈s,A i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using VolumeLaw.one
 | @insert i s hi ih=>
  simpa only[Finset.prod_insert hi,Finset.card_insert_of_notMem hi] using ih.mul (ha i)
theorem VolumeLaw.box{ι:Type*} [Fintype ι]{D m:ℕ}(A:ι→ℕ)
  (ha:∀i,0<A i)(hd:2*m≤D)(hm:0< m):
  VolumeLaw (fun q=>(q*m+1)^2*(q*(D-m)+1) * ∏i,(q*A i+1))
   (3+Fintype.card ι) (m^2*(D-m)*∏i,A i):=by
 have h:0<D-m:=by omega
 have hh:=(((VolumeLaw.prod A ha univ).mul h).mul hm).mul hm
 rw[add_comm 3]
 simpa only[pow_two,mul_assoc,Finset.card_univ,show 3=1+1+1 from rfl,←Nat.add_assoc] using hh
theorem Coeff.unique{f:ℕ→ℤ}{r s:ℤ}(h:Coeff f d r)(h':Coeff f d s):r=s:=by
 obtain⟨k,hk⟩:=h
 obtain⟨l,hl⟩:=h'
 exact(hk (k+l) (by omega)).symm.trans (hl _ (by omega))
theorem quintic_monomial(a:ℕ):
  Coeff (fun m=>(a:ℤ)*m^5) 5 (120*(a:ℤ)):=by
 refine⟨0,fun m _=> ?_⟩
 simp only[Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
 ring
universe uK
variable{σ ι K L:Type uK} [Field K][Field L][Algebra K L]
variable{A B:Submodule K L}
theorem Profile.rank_five(p:Profile A B 5){a:ℕ}(h:∀m:ℕ,a*m^5≤Rk B m):
  120*(a:ℚ)/p.d 0≤p.val 5:=by
 have hc:Coeff (fun m=>(a:ℤ)*m^5) 5 ((120*a:ℕ):ℤ):=by
  push_cast
  exact quintic_monomial a
 simpa using p.rank_bound hc (fun m=>by unfold term;exact_mod_cast h m)
variable[Fintype σ][Fintype ι]{φ:MvPolynomial σ K →ₐ[K] L}
theorem box_law(E:(Fin 3 ⊕ ι) ≃ σ)
  (hp:Function.Injective φ){D m:ℕ}(A:ι→ℕ)
  (ha:∀i,0<A i)(hd:2*m≤D)(hm:0< m):
  VolumeLaw (Rk ((boxSpace E K D (2*m) A).map φ.toLinearMap))
   (Fintype.card σ) (m^2*(D-m)*∏i,A i):=by
 have he:Fintype.card σ=3+Fintype.card ι:=by
  rw[←Fintype.card_congr E,Fintype.card_sum,Fintype.card_fin]
 rw[he,show Rk ((boxSpace E K D (2*m) A).map φ.toLinearMap)=_ from
  funext fun q=>(map_rank hp _ q).trans (boxSpace_rank E K hd A q)]
 exact VolumeLaw.box A ha hd hm
end
end Atlas71
end
section
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable{K L ι:Type*} [Field K][CommRing L][Algebra K L][Fintype ι]
variable{V:ι→ Submodule K L}{A B:Submodule K L}
open MvPolynomial Koala73.Geometry
variable{σ:Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable{U:ι→ Submodule K (MvPolynomial σ K)}{I J:Ideal (MvPolynomial σ K)}
variable{D E:Submodule K (MvPolynomial σ K)}{l r:List (Submodule K (MvPolynomial σ K))}
variable{n:ℕ}
/- AtlasOrdinary71 -/
section
def standard(σ K:Type*)[Field K]:=restrictTotalDegree σ K 1
theorem standard_good(σ K:Type*)[Field K][Finite σ]:Good (standard σ K):=
 ⟨by simp[standard,mem_restrictTotalDegree],by unfold standard;infer_instance⟩
omit [Finite σ] in
theorem standard_monomial (d : σ →₀ ℕ) (a : K) (h : d.degree ≤ n) :
    monomial d a ∈ (standard σ K)^n := by
  have hu : (1:R) ∈ standard σ K := by simp [standard,mem_restrictTotalDegree]
  induction n generalizing d with
  | zero =>
    have he := (Finsupp.degree_eq_zero_iff d).mp (Nat.eq_zero_of_le_zero h)
    rw [he,monomial_zero',pow_zero]
    exact Submodule.mem_one.mpr ⟨a,rfl⟩
  | succ n ih =>
    by_cases hx : d = 0
    · rw [hx,monomial_zero']
      exact power_inc hu (Nat.zero_le _) (by change C a ∈ standard σ K ^ 0
                                             rw [pow_zero]
                                             exact Submodule.mem_one.mpr ⟨a,rfl⟩)
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hx
    have hl : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hg := congrArg Finsupp.degree (tsub_add_cancel_of_le hl)
    rw [map_add,Finsupp.degree_single] at hg
    have hp := ih (d-Finsupp.single i 1) (by omega)
    have hm := Submodule.mul_mem_mul hp
      (show MvPolynomial.X i ∈ standard σ K by simp [standard,mem_restrictTotalDegree])
    rw [pow_succ]
    simpa only [MvPolynomial.X,monomial_mul_monomial,mul_one,tsub_add_cancel_of_le hl] using hm
omit [Finite σ] in
theorem standard_pow(σ K:Type*)[Field K](n:ℕ):
  (standard σ K)^n=restrictTotalDegree σ K n:=by
 refine le_antisymm ?_ ?_
 · simpa using power_cap (A:=standard σ K) (n:=1) le_rfl n
 · intro p hp
   rw[mem_restrictTotalDegree] at hp
   rw[as_sum p]
   apply Submodule.sum_mem
   intro d hd
   exact standard_monomial _ _ ((le_totalDegree hd).trans hp)
theorem pure_moves(I:Ideal L)(B:Submodule K L)(n m:ℕ):
  moves (List.replicate n B) (col I) (B^m) =
   diff^[n] (fun m:ℕ=>col I (B^m)) m:=by
 induction n generalizing m with
 | zero=>rfl
 | succ n ih=>
  rw[List.replicate_succ,moves_cons,←pow_succ,ih,ih,Function.iterate_succ_apply',diff]
variable[Infinite K]
theorem pure_symbol(I:Ideal R)(hD:Good D)(ha:Ample D)(hd:dim I≤n):
  Coeff (fun m=>col I (D^m)) n (symbol I (List.replicate n D)):=by
 let V:Unit→ Submodule K R:=fun _=>D
 have hv:Valid V:=by
  refine⟨fun _=>hD,?_⟩
  simpa[product,piece,V] using ha
 have he:∀A∈List.replicate n D, ∃i,V i=A:=by
  intro A hA
  exact⟨(),(List.mem_replicate.mp hA).2.symm⟩
 obtain⟨t,ht⟩:=High.uniform (symbol_fixed hv he (I:=I) (by simpa using hd))
 refine⟨t,fun m hm=> ?_⟩
 rw[←pure_moves]
 simpa[piece,V] using ht (fun _=>m) (fun _=>hm)
end
/- AtlasAgreement71 -/
section
open Filter
theorem difference_coeff{P:Polynomial ℚ}(hd:P.natDegree≤n+1):
  (Polynomial.backwardDifference 1 P).coeff n=(n+1:ℚ)*P.coeff (n+1):=by
 rcases hd.lt_or_eq with hl|he
 · rw[Polynomial.coeff_eq_zero_of_natDegree_lt hl,mul_zero]
   by_cases hn:n=0
   · rw[hn] at hl
     rw[Polynomial.eq_C_of_natDegree_eq_zero (show P.natDegree=0 by omega),
      Polynomial.backwardDifference_C,Polynomial.coeff_zero]
   exact Polynomial.coeff_eq_zero_of_natDegree_lt
    ((Polynomial.natDegree_backwardDifference_le _ _).trans_lt (by omega))
 · have h:=Polynomial.coeff_backwardDifference_natDegree_sub_one 1 P
   rwa[Polynomial.leadingCoeff,he,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,one_mul] at h
theorem coeff_agree{f:ℕ→ℤ}{P:Polynomial ℚ}{v:ℤ}(hd:P.natDegree≤n)
  (he:∀ᶠ m:ℕ in atTop,P.eval (m:ℚ)=(f m:ℚ))(hc:Coeff f n v):
  (v:ℚ)=n.factorial*P.coeff n:=by
 induction n generalizing P f with
 | zero=>
  obtain⟨t,ht⟩:=hc
  obtain⟨m,hm,h⟩:=(he.and (eventually_ge_atTop t)).exists
  have hx:f m=v:=ht _ h
  rw[Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd),Polynomial.eval_C,hx] at hm
  simpa using hm.symm
 | succ n ih=>
  let Q:=Polynomial.backwardDifference 1 P
  have hq:Q.natDegree≤n:=
   (Polynomial.natDegree_backwardDifference_le _ _).trans (by omega)
  have hd':(Polynomial.taylor 1 Q).natDegree≤n:=by rwa[Polynomial.natDegree_taylor]
  have he':∀ᶠ m:ℕ in atTop,(Polynomial.taylor 1 Q).eval (m:ℚ)=(diff f m:ℚ):=by
   obtain⟨s,hs⟩:=eventually_atTop.mp he
   filter_upwards [eventually_ge_atTop s] with m hm
   rw[Polynomial.taylor_eval,Polynomial.eval_backwardDifference,add_sub_cancel_right,
    ←Nat.cast_succ,hs _ (by omega),hs m hm,diff,Int.cast_sub]
  have hv:Coeff (diff f) n v:=by
   obtain⟨k,hk⟩:=hc
   refine⟨k,fun m hm=> ?_⟩
   exact(Function.iterate_succ_apply diff n f) ▸ hk m hm
  rw[ih hd' he' hv,Polynomial.coeff_taylor_of_natDegree_le _ hq,
   show Q.coeff n=_ from difference_coeff hd,Nat.factorial_succ]
  push_cast
  ring
theorem standard_ample(σ K:Type*)[Field K][Finite σ]:
  Ample (standard σ K):=ample_coords (standard_good _ _).1
   (fun i=>by simp[standard,mem_restrictTotalDegree])
variable[Infinite K]
theorem ordinary(I:Ideal R)(hd:dim I≤n):
  mixed I (List.replicate n (standard σ K))=cost I n:=by
 have h:=pure_symbol I (standard_good σ K) (standard_ample σ K) hd
 apply coeff_agree hd _ h
 filter_upwards [eventually_eval_affineHilbertPolynomial I] with m hm
 rw[standard_pow,hm]
 unfold col
 rw[Int.cast_natCast]
 rfl
theorem ordinary_deg(I:Ideal R):deg I (standard σ K)=affineDegree I:=
 (ordinary I le_rfl).trans (cost_at_dim I)
theorem replicate_mono(hl:ProperList l)(hd:dim I≤n+l.length)
  (hD:Good D)(hE:Good E)(hle:D≤E):
  mixed I (List.replicate n D ++ l)≤ mixed I (List.replicate n E ++ l):=by
 induction n generalizing l with
 | zero=>simp
 | succ n ih=>
  have hh:ProperList (List.replicate n D ++ l):=by
   intro «X» h
   exact (List.mem_append.mp h).elim (ProperList.replicate hD n «X») (hl «X»)
  simp only[List.replicate_succ,List.cons_append]
  refine(mixed_mono hh (by simp;omega) hD hE hle).trans ?_
  have h':ProperList (List.replicate n E ++ l):=by
   intro «X» h
   exact (List.mem_append.mp h).elim (ProperList.replicate hE n «X») (hl «X»)
  rw[mixed_perm (hh.cons hE) (by simp;omega) List.perm_middle.symm,
   mixed_perm (h'.cons hE) (by simp;omega) List.perm_middle.symm]
  exact ih (hl.cons hE) (by simp;omega)
theorem deg_mono(I:Ideal R)(hD:Good D)(hE:Good E)(hle:D≤E):
  deg I D≤deg I E:=by
 simpa only[deg,List.append_nil] using replicate_mono (l:=[]) (I:=I) (n:=dim I)
  (by simp[ProperList]) (by simp) hD hE hle
theorem deg_positive(hI:I≠ ⊤)(hD:Good D)(ha:Ample D):0<deg I D:=by
 obtain⟨m,hm⟩:=ha _ (standard_good σ K).2
 have h:=deg_mono I (standard_good σ K) (hD.pow m) hm
 rw[ordinary_deg,deg_pow hD] at h
 by_contra! hh
 exact(not_le_of_gt (affineDegree_pos hI))
  (h.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh))
theorem coeff_up{f:ℕ→ℤ}{v:ℤ}{a:ℕ}(h:Coeff f n v)(ha:n<a):
  Coeff f a 0:=by
 obtain⟨r,hr⟩:=Nat.exists_eq_add_of_le ha
 rw[hr]
 clear hr
 obtain⟨k,hk⟩:=h
 refine⟨k,?_⟩
 induction r with
 | zero=>
  intro m hm
  rw[Nat.add_zero,Function.iterate_succ_apply',diff,hk m hm,hk _ (by omega),sub_self]
 | succ r ih=>
  intro m hm
  rw[←Nat.add_assoc,Function.iterate_succ_apply',diff,ih m hm,ih _ (by omega),sub_self]
theorem pure_identify(hI:I≠ ⊤)(hD:Good D)(ha:Ample D)
  {r:ℕ}(hr:0<r)(hc:Coeff (fun m=>col I (D^m)) n r):
  dim I=n∧deg I D=r:=by
 rcases lt_trichotomy (dim I) n with hl|he|hg
 · have h:=hc.unique (pure_symbol I hD ha hl.le)
   rw[symbol_drop (ProperList.replicate hD n) (by simpa using hl)] at h
   omega
 · refine⟨he,?_⟩
   rw[deg,he,mixed,←hc.unique (pure_symbol I hD ha he.le),Int.cast_natCast]
 · have he:=(pure_symbol I hD ha le_rfl).unique (coeff_up hc hg)
   have hp:=deg_positive hI hD ha
   rw[deg,mixed,he,Int.cast_zero] at hp
   exact(lt_irrefl _ hp).elim
end
end Atlas71.Multi
end
/- IrisGeo -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry
open MvPolynomial (rename pderiv aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
abbrev BaseField:=FractionRing (Polynomial L)
abbrev p7000:ℕ:=2130706433
abbrev Ω:=AlgebraicClosure BaseField
abbrev R:=MvPolynomial (Fin 5) Ω
abbrev System:=Submodule Ω R
def physicalPoint(g:Decoders)(w z:K):Fin 5→BaseField:=
 let ι:=algebraMap (Polynomial L) BaseField
 let U:=liftPoly (g z)
 let s:=ι (Polynomial.C (algebraMap K L (z-w)))
 ![ι U,ι U.derivative,ι (Polynomial.hasseDeriv 2 U),s,s^p7000]
def point(g:Decoders)(w z:K):Fin 5→Ω:=
 fun i=>algebraMap BaseField Ω (physicalPoint g w z i)
def On(g:Decoders)(w:K)(P:Ideal R)(U:Finset K):Prop:=
 ∀z∈U, ∀f∈P,aeval (point g w z) f=0
def Packet(g:Decoders)(w:K)(U:Finset K)(h:ℕ):Prop:=
 ∃(r:I→K) (B V:Polynomial K) (F:Decoders) (a:ℕ),
  Chord r g U B V F a w∧(∀z∈U,178363≤(marks r (g z)).card) ∧
  a+h=B.natDegree∧250500000000000000=U.card ∧
  Atlas71.Lift.HasLift g w U h (45478+h) (3*h)
theorem Packet.lift{g:Decoders}{w:K}{U:Finset K}{h:ℕ}
  (p:Packet g w U h):Atlas71.Lift.HasLift g w U h (45478+h) (3*h):=by
 obtain⟨_,_,_,_,_,_,_,_,_,hl⟩:=p
 exact hl
def slots:(Fin 3 ⊕ Fin 2) ≃ Fin 5:=finSumFinEquiv
abbrev Generic(d:ℕ):=FractionRing (MvPolynomial (Fin d) Ω)
def slotsT:(Fin 4 ⊕ Fin 1) ≃ Fin 5:=finSumFinEquiv
def slotsS:(Fin 4 ⊕ Fin 1) ≃ Fin 5:=slotsT.trans (Equiv.swap 3 4)
def «Y» : System := boxSpace slots Ω 88024 28896 ![0,0]
def S:System:=boxSpace slots Ω 0 0 ![1,0]
def T:System:=boxSpace slots Ω 0 0 ![0,1]
def jetIdeal(P:Ideal R):Ideal (MvPolynomial (Fin 3) Ω):=
 P.comap (rename (xSlot slots):MvPolynomial (Fin 3) Ω →ₐ[Ω] R)
def seedIdeal(P:Ideal R):Ideal (MvPolynomial (Fin 2) Ω):=
 P.comap (rename (seedSlot slots):MvPolynomial (Fin 2) Ω →ₐ[Ω] R)
def Nonconstant(P:Ideal R)(i:Fin 5):Prop:= ∀a:Ω,MvPolynomial.X i-MvPolynomial.C a∉P
def OneLight(P:Ideal R):Prop:=
 ∃f∈P,pderiv 3 f∉P∨pderiv 4 f∉P
def TwoLight(P:Ideal R):Prop:=
 ∃f∈P, ∃g∈P,pderiv 3 f*pderiv 4 g-pderiv 4 f*pderiv 3 g∉P
structure Parent(P:Ideal R) (axis:Bool):Prop where
 prime:P.IsPrime
 size:dim P=3
 seeds:seedIdeal P= ⊥
 value:Nonconstant P 0
 jets:dim (jetIdeal P)=if axis then 3 else 2
 light:if axis then TwoLight P else OneLight P
structure Surface(C:Ideal R):Prop where
 prime:C.IsPrime
 size:dim C=2
 seeds:seedIdeal C= ⊥
 value:Nonconstant C 0
 light:TwoLight C
structure Line(L:Ideal R):Prop where
 prime:L.IsPrime
 size:dim L=1
 value:Nonconstant L 0
 seed:Nonconstant L 3
 other:Nonconstant L 4
 light:TwoLight L
def degreeG (P : Ideal R) := mixed P [«Y»,S,T] / 88024
def degreeI (P : Ideal R) := mixed P [«Y»,«Y»,S] / 88024^2
def degreeJ (P : Ideal R) := mixed P [«Y»,«Y»,T] / 88024^2
def surfaceN(C:Ideal R):=mixed C [S,T]
def surfaceH (C : Ideal R) := mixed C [«Y»,S] / 88024
def surfaceJ (C : Ideal R) := mixed C [«Y»,T] / 88024
def lineN(L:Ideal R):=mixed L [S]
def lineR(L:Ideal R):=mixed L [T]
def lineH (L : Ideal R) := mixed L [«Y»] / 88024
end Iris71.Geo
end
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasGeneral71 -/
noncomputable section
namespace Atlas71.Multi
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
open AddMonoidAlgebra Module Finset
open scoped Classical
variable{K L ι:Type*} [Field K][CommRing L][Algebra K L][Fintype ι]
variable{V:ι→ Submodule K L}{A B:Submodule K L}
section
variable{W:Type*} [AddCommGroup W][Module K W]
def General(K:Type*)[Field K]{W:Type*} [AddCommGroup W][Module K W](p:W→ Prop):=
 ∃s:Set (Submodule K W),s.Finite∧(∀t∈s,t≠ ⊤)∧ ∀x,(∀t∈s,x∉t)→p x
variable{p q:W→ Prop}
theorem General.and(hp:General K p)(hq:General K q):General K (fun x=>p x∧q x):=by
 obtain⟨s,hs,hu,h⟩:=hp
 obtain⟨t,ht,hv,g⟩:=hq
 refine⟨s∪t,hs.union ht,fun a ha=>ha.elim (hu _) (hv _),fun x hx=> ?_⟩
 exact⟨h x (fun t ht=>hx t (.inl ht)),g x (fun t ht=>hx t (.inr ht))⟩
theorem General.imp(hp:General K p)(h:∀x,p x→ q x):General K q:=by
 obtain⟨s,hs,hu,g⟩:=hp
 exact⟨s,hs,hu,fun x hx=>h x (g x hx)⟩
theorem General.choose[Infinite K](hp:General K p):∃x,p x:=by
 obtain⟨s,hs,hu,g⟩:=hp
 have:Finite s:=hs.to_subtype
 obtain⟨x,hx⟩:=Submodule.exists_forall_notMem_of_forall_ne_top
  (fun a:s=>a.val) (fun a=>hu _ a.property)
 exact⟨x,g x (fun t ht=>hx ⟨t,ht⟩)⟩
theorem General.avoid(U:Submodule K W)(hu:U≠ ⊤):
  General K (fun x=>x∉U):=
 ⟨{U},Set.finite_singleton _,by simpa,fun x hx=>hx _ rfl⟩
section
variable{R M:Type*} [CommRing R][IsNoetherianRing R][Algebra K R]
  [AddCommGroup M][Module R M][Module.Finite R M]
theorem general_avoid(ρ:W →ₗ[K] R)(h:∀m:M,(∀b,ρ b•m=0)→m=0):
  General K (fun b=> ∀m:M,ρ b•m=0→m=0):=by
 let T:=associatedPrimes R M
 have:Finite T:=(associatedPrimes.finite R M).to_subtype
 let bad:T→ Submodule K W:=fun P=>(P.val.restrictScalars K).comap ρ
 refine⟨Set.range bad,Set.finite_range _,?_,?_⟩
 · rintro _ ⟨P,rfl⟩ hp
   obtain⟨prime,x,hx⟩:=isAssociatedPrime_iff.mp P.property
   have hx0:x=0:=by
    apply h
    intro b
    have h1:ρ b∈P.val:=show b∈bad P by simp[hp]
    simpa[hx,Submodule.mem_colon_singleton] using h1
   exact prime.ne_top (by simp[hx,hx0])
 · intro b hb m hm
   by_contra hne
   have h1:ρ b∈ ⋃ P∈associatedPrimes R M,(P:Set R):=by
    rw[biUnion_associatedPrimes_eq_zero_divisors]
    exact⟨m,hne,hm⟩
   obtain⟨P,hP,h'⟩:=Set.mem_iUnion₂.mp h1
   exact hb _ ⟨⟨P,hP⟩,rfl⟩ h'
theorem general_sub(ρ:W →ₗ[K] R)(S:Submodule R M)
  (h:∀m:M,(∀b,ρ b•m∈S)→m∈S):
  General K (fun b=> ∀m:M,ρ b•m∈S→m∈S):=by
 have ht:∀m:M ⧸ S,(∀b,ρ b•m=0)→m=0:=by
  intro m hm
  obtain⟨f,rfl⟩:=S.mkQ_surjective m
  simp only[Submodule.mkQ_apply,←Submodule.Quotient.mk_smul,
   Submodule.Quotient.mk_eq_zero] at hm ⊢
  exact h f hm
 apply(general_avoid ρ ht).imp
 intro b reg m hm
 have h0:=reg (Submodule.Quotient.mk m)
 simpa only[Submodule.Quotient.mk_eq_zero] using
  h0 (by rw[←Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero];exact hm)
theorem general_inside{K R W M:Type*} [Field K]
  [CommRing R][IsNoetherianRing R][Algebra K R]
  [AddCommGroup W][Module K W][AddCommGroup M][Module R M][IsNoetherian R M]
  (ρ:W →ₗ[K] R)(T S:Submodule R M)
  (h:∀m∈T,(∀b,ρ b•m∈S)→m∈S):
  General K (fun b:W=> ∀m∈T,ρ b•m∈S→m∈S):=by
 let U:=S.submoduleOf T
 have ht:∀m:T,(∀b,ρ b•m∈U)→m∈U:=fun m=>h m.val m.property
 exact(general_sub ρ U ht).imp (fun _ reg m hm=>reg ⟨m,hm⟩)
set_option backward.isDefEq.respectTransparency false in
theorem Family.general(S:Family V B) [∀i,Module.Finite K (V i)][Module.Finite K B](i:ι):
  General K (fun b:V i=> ∃n:ℕ, ∀d:G ι,n≤d i→ ∀x∈sheet V B d,
   b.val*x∈S.sub (d+unitAt i)→x∈S.sub d):=by
 have:=noetherian_rees V
 have:=moduleM_finite V B
 have:=isNoetherian_of_fg_of_noetherian (moduleM V B) (Submodule.FG.of_finite)
 obtain⟨n,hc⟩:=S.saturation i
 let T:=high V B i (n+1)
 have ht:∀m∈T,(∀b,lin V i b•m∈S.lift)→m∈S.lift:=by
  intro f hf h d
  by_cases hd:d i<n+1
  · have hz:f.val.coeff d∈tailSpace K L i (n+1) d:=hf d
    simp[tailSpace,hd] at hz
    rw[hz]
    exact Submodule.zero_mem _
  apply hc d (by omega) _ (sheet_coeff f d)
  intro b hb
  have H:(lin V i ⟨b,hb⟩•f).val.coeff (unitAt i+d)∈S.sub (unitAt i+d):=
   h ⟨b,hb⟩ (unitAt i+d)
  rw[lin_at,mul_comm,add_comm] at H
  exact H
 apply(general_inside (M:=↥(moduleM V B)) (lin V i) T S.lift ht).imp
 intro b reg
 refine⟨n+1,?_⟩
 intro d hd x hx hbx
 let f:moduleM V B:=⟨single d x,sheet_mem hx⟩
 have hf:f∈T:=by
  apply single_system (U:=tailSpace K L i (n+1))
  simp[tailSpace,not_lt_of_ge hd]
 have h0:lin V i b•f∈S.lift:=by
  change ∀u,(single (unitAt i) b.val*single d x:RingM ι L).coeff u∈S.sub u
  rw[single_mul_single]
  apply single_system
  rwa[add_comm]
 have h1:=reg f hf h0
 have h2:(single d x:RingM ι L).coeff d∈S.sub d:=h1 d
 rwa[coeff_single,Finsupp.single_eq_same] at h2
end
end
section
variable{I J H:Ideal L}{x y b:L}{i j m n:ℕ}
/- AtlasPencil71 -/
section
def pencil(A B:Submodule K L)(t:Bool):=if t then B else A
def pair(i j:ℕ)(t:Bool):=if t then j else i
def cell(A B:Submodule K L)(i j:ℕ):=A^i*B^j
instance (A B:Submodule K L) [hA:Module.Finite K A] [hB:Module.Finite K B] (t:Bool):
  Module.Finite K (pencil A B t):=by cases t;exact hA;exact hB
instance (A B:Submodule K L) [hA:Module.Finite K A] [hB:Module.Finite K B] (i j:ℕ):
  Module.Finite K (cell A B i j):=by
 exact Module.Finite.iff_fg.mpr (((Module.Finite.iff_fg.mp hA).pow i).mul
  ((Module.Finite.iff_fg.mp hB).pow j))
theorem piece_pair(A B:Submodule K L)(d:G Bool):
  piece (pencil A B) d=cell A B (d false) (d true):=by
 simp[piece,pencil,cell,mul_comm]
theorem cell_inc(ha:1∈A)(h:i≤n):cell A B i j≤cell A B n j:=by
 apply Submodule.mul_le.mpr
 exact fun _ hx _ hy=>Submodule.mul_mem_mul (power_inc ha h hx) hy
theorem cell_mul_left(hx:x∈A^n)(hy:y∈cell A B i j):
  x*y∈cell A B (n+i) j:=by
 rw[cell,pow_add,mul_assoc]
 exact Submodule.mul_mem_mul hx hy
theorem cell_mul_right(hx:x∈B)(hy:y∈cell A B i j):
  x*y∈cell A B i (j+1):=by
 rw[cell,pow_succ,←mul_assoc,mul_comm x]
 exact Submodule.mul_mem_mul hy hx
theorem sheet_pair(A B:Submodule K L)(d:G Bool):
  sheet (pencil A B) A d=cell A B (d false+1) (d true):=by
 rw[sheet,piece_pair,cell,cell,pow_succ,mul_right_comm]
def hull(B:Submodule K L):=Ideal.span (B:Set L)
theorem hull_prod(A B:Submodule K L):hull (A*B)=hull A*hull B:=by
 apply le_antisymm
 · apply Ideal.span_le.mpr
   change A*B≤(hull A*hull B).restrictScalars K
   exact Submodule.mul_le.mpr fun _ hx _ hy=>
    Ideal.mul_mem_mul (Ideal.subset_span hx) (Ideal.subset_span hy)
 · rw[hull,hull,Ideal.span_mul_span]
   apply Ideal.span_le.mpr
   rintro _ ⟨x,hx,y,hy,rfl⟩
   exact Ideal.subset_span (Submodule.mul_mem_mul hx hy:x*y∈A*B)
theorem hull_pow(B:Submodule K L)(j:ℕ):hull (B^j)=hull B^j:=by
 induction j with
 | zero=>
  rw[pow_zero,pow_zero,Ideal.one_eq_top,Ideal.eq_top_iff_one]
  exact Ideal.subset_span (Submodule.one_le.mp (le_refl (1:Submodule K L)))
 | succ j ih=>rw[pow_succ,pow_succ,hull_prod,ih]
theorem cell_mem(hx:x∈cell A B i j):x∈hull B^j:=by
 have hs:x∈hull (A^i*B^j):=Ideal.subset_span hx
 rw[hull_prod,hull_pow B] at hs
 exact Ideal.mul_le_right hs
theorem Ample.elem(ha:Ample A)(x:L):∃i:ℕ,x∈A^i:=by
 obtain⟨i,hi⟩:=ha (Submodule.span K {x}) (Module.Finite.iff_fg.mpr ⟨{x},by simp⟩)
 exact⟨i,hi (Submodule.subset_span rfl)⟩
theorem cell_all(ha:Ample A)(hu:1∈A)(hx:x∈hull B^j):
  ∃i:ℕ,x∈cell A B i j:=by
 rw[←hull_pow] at hx
 induction hx using Submodule.span_induction with
 | mem x hx=>exact⟨0,by rw[cell,pow_zero,one_mul];exact hx⟩
 | zero=>exact⟨0,Submodule.zero_mem _⟩
 | add x y _ _ h g=>
  obtain⟨i,hi⟩:=h
  obtain⟨k,hk⟩:=g
  exact⟨max i k,Submodule.add_mem _ (cell_inc hu (le_max_left _ _) hi)
   (cell_inc hu (le_max_right _ _) hk)⟩
 | smul a x _ h=>
  obtain⟨i,hi⟩:=h
  obtain⟨k,hk⟩:=ha.elem a
  exact⟨k+i,cell_mul_left hk hi⟩
end
/- AtlasSuperficial71 -/
section
def NZ(I:Ideal L)(b:L):= ∀x,b*x∈I→x∈I
theorem NZ.colon(hb:NZ I b):I.colon {b}=I:=by
 refine le_antisymm (fun x hx=>hb x ?_) Ideal.le_colon
 rw[mul_comm]
 exact Submodule.mem_colon_singleton.mp hx
theorem NZ.pow(hb:NZ I b)(n:ℕ):NZ I (b^n):=by
 induction n with
 | zero=>intro x hx;simpa using hx
 | succ n ih=>
  intro x hx
  rw[pow_succ',mul_assoc] at hx
  exact ih _ (hb _ hx)
theorem general_NZ[IsNoetherianRing L](h:∃b∈B,NZ I b):
  General K (fun b:B=>NZ I b.val):=by
 obtain⟨x,hx,h⟩:=h
 exact general_sub B.subtype I (fun m hm=>h _ (hm ⟨x,hx⟩))
def adic(A B:Submodule K L)(I:Ideal L):Family (pencil A B) 1 where
 sub:=fun d=>sheet (pencil A B) 1 d⊓(I⊔hull B^(d true+1)).restrictScalars K
 le:=fun _=>inf_le_left
 mul:=by
  intro d e x y hx hy
  refine⟨sheet_mul hx hy.1,?_⟩
  have hh:y∈I⊔hull B^(e true+1):=hy.2
  obtain⟨u,hu,v,hv,rfl⟩:=Submodule.mem_sup.mp hh
  rw[mul_add]
  apply Submodule.add_mem_sup (Ideal.mul_mem_left I x hu)
  rw[piece_pair] at hx
  rw[Pi.add_apply,add_assoc,pow_add]
  exact Ideal.mul_mem_mul (cell_mem hx) hv
def border(A B:Submodule K L)(I:Ideal L):Family (pencil A B) A where
 sub:=fun d=>sheet (pencil A B) A d⊓(I.restrictScalars K⊔piece (pencil A B) d)
 le:=fun _=>inf_le_left
 mul:=by
  intro d e x y hx hy
  refine⟨sheet_mul hx hy.1,?_⟩
  obtain⟨u,hu,v,hv,rfl⟩:=Submodule.mem_sup.mp hy.2
  rw[mul_add]
  exact Submodule.add_mem_sup (Ideal.mul_mem_left I x hu) (cell_mul hx hv)
def TailAdic(I H:Ideal L)(b:L):=
 ∃n:ℕ, ∀j≥n, ∀x∈H^j,b*x∈I⊔H^(j+2)→x∈I⊔H^(j+1)
def TailBorder(A B:Submodule K L)(I:Ideal L)(b:L):=
 ∃n:ℕ, ∀j≥n, ∀i:ℕ, ∀x∈cell A B (i+1) j,
  b*x∈I.restrictScalars K⊔cell A B i (j+1)→x∈I.restrictScalars K⊔cell A B i j
theorem pair_succ(i j:ℕ):pair i j+unitAt true=pair i (j+1):=by
 funext t;cases t<;>simp[pair,unitAt]
variable[Module.Finite K A][Module.Finite K B]
theorem general_adic(I:Ideal L)(ha:Ample A)(hu:1∈A):
  General K (fun b:B=>TailAdic I (hull B) b.val):=by
 have:=(Good.one (K:=K) (L:=L)).2
 apply((adic A B I).general true).imp
 rintro b ⟨n,hn⟩
 refine⟨n,?_⟩
 intro j hj x hx hb
 obtain⟨i,hi⟩:=cell_all ha hu hx
 have hm:x∈sheet (pencil A B) 1 (pair i j):=by
  rw[sheet,mul_one,piece_pair];exact hi
 have hc:b.val*x∈(adic A B I).sub (pair i j+unitAt true):=by
  rw[pair_succ]
  constructor
  · rw[sheet,mul_one,piece_pair]
    exact cell_mul_right (A:=A) (B:=B) (i:=i) (j:=j) b.property hi
  · change b.val*x∈I⊔hull B^(j+1+1)
    exact hb
 exact(hn (pair i j) hj x hm hc).2
theorem general_border(I:Ideal L)(A B:Submodule K L)
  [Module.Finite K A][Module.Finite K B]:
  General K (fun b:B=>TailBorder A B I b.val):=by
 apply((border A B I).general true).imp
 rintro b ⟨n,hn⟩
 refine⟨n,?_⟩
 intro j hj i x hx hb
 have hm:x∈sheet (pencil A B) A (pair i j):=by rw[sheet_pair];exact hx
 have hc:b.val*x∈(border A B I).sub (pair i j+unitAt true):=by
  rw[pair_succ]
  constructor
  · rw[sheet_pair]
    exact cell_mul_right (A:=A) (B:=B) (i:=i+1) (j:=j) b.property hx
  · rw[piece_pair]
    exact hb
 have hh:=(hn (pair i j) hj x hm hc).2
 rw[piece_pair] at hh
 exact hh
end
/- AtlasAdic71 -/
section
theorem NZ.artin[IsNoetherianRing L](hb:NZ I b)(H:Ideal L):
  ∃c:ℕ, ∀m≥c, ∀x,b*x∈I⊔H^m→x∈I⊔H^(m-c):=by
 let J:=I⊔Ideal.span {b}
 obtain⟨c,hc⟩:=Ideal.exists_pow_inf_eq_pow_smul H J
 refine⟨c,?_⟩
 intro m hm x hx
 obtain⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp hx
 have h₁:v∈J:=by
  rw[show v=b*x-u by rw[←he,add_sub_cancel_left]]
  exact J.sub_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨x,mul_comm _ _⟩))
   (Ideal.mem_sup_left hu)
 have h₂:v∈H^m⊓J:=⟨hv,h₁⟩
 have hc':=hc m hm
 simp only[Ideal.smul_eq_mul,Ideal.mul_top] at hc'
 rw[hc'] at h₂
 have h₃:v∈H^(m-c)*J:=by
  apply(Ideal.mul_le (I:=H^(m-c)) (J:=H^c⊓J)).mpr
   (fun a ha y hy=>Ideal.mul_mem_mul ha hy.2)
  exact h₂
 rw[show J=I⊔Ideal.span {b} from rfl,Ideal.mul_sup] at h₃
 obtain⟨w,hw,t,ht,rfl⟩:=Submodule.mem_sup.mp h₃
 obtain⟨y,hy,rfl⟩:=Ideal.mem_mul_span_singleton.mp ht
 have h₄:b*(x-y)∈I:=by
  rw[mul_sub,←he,←add_assoc,mul_comm y b,add_sub_cancel_right]
  exact I.add_mem hu (Ideal.mul_le_right hw)
 simpa only[sub_add_cancel] using Submodule.add_mem_sup (hb _ h₄) hy
theorem NZ.lift_adic[IsNoetherianRing L](hb:NZ I b)(h:TailAdic I H b):
  ∃n:ℕ, ∀j≥n, ∀x,b*x∈I⊔H^(j+1)→x∈I⊔H^j:=by
 obtain⟨c,hc⟩:=hb.artin H
 obtain⟨n,hn⟩:=h
 refine⟨n+c,?_⟩
 intro j hj x hx
 have h₀:=hc (j+1) (by omega) x hx
 suffices ∀k,n≤k→k≤j→x∈I⊔H^k→x∈I⊔H^j from
  this n le_rfl (by omega) ((sup_le_sup_left (Ideal.pow_le_pow_right (by omega:n≤j+1-c)) I) h₀)
 intro k hk hkj
 induction hkj using Nat.decreasingInduction with
 | self=>exact id
 | of_succ k hkj ih=>
  intro hh
  apply ih (by omega)
  obtain⟨u,hu,v,hv,rfl⟩:=Submodule.mem_sup.mp hh
  have h₁:b*v∈I⊔H^(k+2):=by
   rw[mul_add] at hx
   rw[show b*v=(b*u+b*v)-b*u by rw[add_sub_cancel_left]]
   exact Submodule.sub_mem _ ((sup_le_sup_left (Ideal.pow_le_pow_right (by omega:k+2≤j+1)) I) hx)
    (Ideal.mem_sup_left (I.mul_mem_left _ hu))
  exact Submodule.add_mem _ (Ideal.mem_sup_left hu) (hn k hk v hv h₁)
def Filtered(A B:Submodule K L)(I:Ideal L)(b:L):=
 ∃n:ℕ, ∀j≥n, ∀i:ℕ, ∀x,b*x∈I.restrictScalars K⊔cell A B i (j+1) →
  x∈I.restrictScalars K⊔cell A B i j
theorem NZ.filtered[IsNoetherianRing L](ha:Ample A)(hu:1∈A)
  (hb:NZ I b)(h:TailAdic I (hull B) b)(ht:TailBorder A B I b):Filtered A B I b:=by
 obtain⟨n,hn⟩:=hb.lift_adic h
 obtain⟨r,hr⟩:=ht
 refine⟨max n r,?_⟩
 intro j hj i x hx
 have h₀:b*x∈I⊔hull B^(j+1):=by
  obtain⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨u,hu,v,cell_mem hv,he⟩
 obtain⟨u,hui,v,hv,rfl⟩:=Submodule.mem_sup.mp (hn j (by omega) x h₀)
 obtain⟨k,hk⟩:=cell_all ha hu hv
 have hh:u+v∈I.restrictScalars K⊔cell A B (max i k) j:=
  Submodule.add_mem_sup hui (cell_inc hu (le_max_right _ _) hk)
 generalize he:max i k=m at hh
 have hle:i≤ m:=by omega
 clear he hk hv
 induction m,hle using Nat.le_induction with
 | base=>exact hh
 | succ k hk ih=>
  apply ih
  obtain⟨z,hz,w,hw,he⟩:=Submodule.mem_sup.mp hh
  rw[←he] at hx ⊢
  rw[mul_add] at hx
  have ht':b*w∈I.restrictScalars K⊔cell A B k (j+1):=by
   rw[show b*w=(b*z+b*w)-b*z by rw[add_sub_cancel_left]]
   exact Submodule.sub_mem _ ((sup_le_sup_left (cell_inc hu hk) (I.restrictScalars K)) hx)
    (Submodule.mem_sup_left (I.mul_mem_left _ hz))
  exact Submodule.add_mem _ (Submodule.mem_sup_left hz) (hr j (by omega) k w hw ht')
theorem general_filtered[IsNoetherianRing L](ha:Ample A)(hA:Good A)
  [Module.Finite K B](h:∃b∈B,NZ I b):
  General K (fun b:B=>NZ I b.val∧Filtered A B I b.val):=by
 have:=hA.2
 apply((general_NZ h).and ((general_adic (B:=B) I ha hA.1).and (general_border I A B))).imp
 exact fun _ hh=>⟨hh.1,hh.1.filtered ha hA.1 hh.2.1 hh.2.2⟩
end
/- AtlasResidualRank71 -/
section
theorem col_inj[Module.Finite K A][Module.Finite K B]
  (hb:NZ I b)(h:∀x∈A,b*x∈B):
  col I A≤col I B:=by
 let C:=B⊓I.restrictScalars K
 let f:=LinearMap.mulLeft K b
 have he:A⊓C.comap f=A⊓I.restrictScalars K:=by
  ext x
  exact⟨fun hh=>⟨hh.1,hb x hh.2.2⟩,fun hh=>⟨hh.1,h _ hh.1,I.mul_mem_left _ hh.2⟩⟩
 have h0:=add_rank A _ C f he
 have h1:C⊔A.map f≤B:=sup_le inf_le_left (by rintro _ ⟨x,hx,rfl⟩;exact h _ hx)
 have h2:=Submodule.finrank_mono h1
 rw[col_eq,col_eq]
 unfold C at *
 omega
theorem col_diff[Module.Finite K A][Module.Finite K B](hb:NZ I b)
  (h:∀x∈A,b*x∈B)(hn:∀x,b*x∈I.restrictScalars K⊔B →
   x∈I.restrictScalars K⊔A):
  col (I⊔Ideal.span {b}) B=col I B-col I A:=by
 let C:=B⊓I.restrictScalars K
 let f:=LinearMap.mulLeft K b
 have he:A⊓C.comap f=A⊓I.restrictScalars K:=by
  ext x
  exact⟨fun hh=>⟨hh.1,hb x hh.2.2⟩,fun hh=>⟨hh.1,h _ hh.1,I.mul_mem_left _ hh.2⟩⟩
 have hq:B⊓(I⊔Ideal.span {b}).restrictScalars K=C⊔A.map f:=by
  refine le_antisymm ?_ (sup_le (fun x hx=>⟨hx.1,Ideal.mem_sup_left hx.2⟩) ?_)
  · intro x hx
    have ht:x∈I⊔Ideal.span {b}:=hx.2
    obtain⟨u,hu,v,hv,eq⟩:=Submodule.mem_sup.mp ht
    obtain⟨y,rfl⟩:=Ideal.mem_span_singleton'.mp hv
    rw[mul_comm] at eq
    have hy:b*y∈I.restrictScalars K⊔B:=
     Submodule.mem_sup.mpr ⟨-u,I.neg_mem hu,x,hx.1,by rw[←eq,neg_add_cancel_left]⟩
    obtain⟨w,hw,z,hz,rfl⟩:=Submodule.mem_sup.mp (hn y hy)
    rw[mul_add,←add_assoc] at eq
    refine Submodule.mem_sup.mpr ⟨u+b*w,⟨?_,I.add_mem hu (I.mul_mem_left _ hw)⟩,b*z,⟨z,hz,rfl⟩,eq⟩
    rw[show u+b*w=x-b*z by rw[←eq,add_sub_cancel_right]]
    exact B.sub_mem hx.1 (h _ hz)
  · rintro _ ⟨x,hx,rfl⟩
    exact⟨h _ hx,Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨x,mul_comm x b⟩)⟩
 have h0:=add_rank A _ C f he
 rw[col_eq,hq,h0,col_eq,col_eq]
 unfold C
 omega
def RankStep(A B:Submodule K L)(I J:Ideal L):=
 ∃n:ℕ, ∀j≥n, ∀i,col J (cell A B i (j+1)) =
  col I (cell A B i (j+1))-col I (cell A B i j)
theorem Filtered.rank[Module.Finite K A][Module.Finite K B]
  (h:Filtered A B I b)(hb:NZ I b)(hm:b∈B):
  RankStep A B I (I⊔Ideal.span {b}):=by
 obtain⟨n,hn⟩:=h
 exact⟨n,fun j hj i=>col_diff hb (fun _ hx=>cell_mul_right hm hx) (hn j hj i)⟩
end
/- AtlasSaturation71 -/
section
def satChain(J:Ideal L)(b:L):ℕ →o Ideal L where
 toFun:=fun n=>J.colon {b^n}
 monotone':=by
  rintro n m h x hx
  obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
  change x∈J.colon {b^(n+k)}
  rw[pow_add]
  apply Submodule.mem_colon_singleton.mpr
  change x*(b^n*b^k)∈J
  rw[←mul_assoc]
  exact J.mul_mem_right _ (Submodule.mem_colon_singleton.mp hx:x*b^n∈J)
theorem sat_nz[IsNoetherianRing L](J:Ideal L)(b:L):
  ∃n:ℕ,NZ (J.colon {b^n}) b:=by
 obtain⟨n,hn⟩:=monotone_stabilizes_iff_noetherian.mpr
  (inferInstance:IsNoetherian L L) (satChain J b)
 refine⟨n,?_⟩
 intro x hx
 change x∈satChain J b n
 rw[hn (n+1) (by omega)]
 change x∈J.colon {b^(n+1)}
 apply Submodule.mem_colon_singleton.mpr
 change x*b^(n+1)∈J
 rw[pow_succ',←mul_assoc,mul_comm x]
 exact Submodule.mem_colon_singleton.mp hx
def HighAgree(A B:Submodule K L)(J I:Ideal L):Prop:=
 ∃n:ℕ, ∀j≥n, ∀i, ∀x∈cell A B i j,x∈I→x∈J
theorem HighAgree.col_eqn(h:HighAgree A B J I)(hj:J≤I)
  [Module.Finite K A][Module.Finite K B]:
  ∃n:ℕ, ∀j≥n, ∀i,col I (cell A B i j)=col J (cell A B i j):=by
 obtain⟨n,hn⟩:=h
 refine⟨n,?_⟩
 intro j h i
 have he:cell A B i j⊓I.restrictScalars K=cell A B i j⊓J.restrictScalars K:=by
  ext x
  exact⟨fun hx=>⟨hx.1,hn j h i _ hx.1 hx.2⟩,fun hx=>⟨hx.1,hj hx.2⟩⟩
 rw[col_eq,col_eq,he]
theorem HighAgree.avoid(h:HighAgree A B J I)(ha:Ample A)
  (hJ:J≤H)(hp:H.IsPrime)(hb:b∈B)(hn:b∉H):I≤H:=by
 obtain⟨n,hr⟩:=h
 intro x hx
 obtain⟨i,hi⟩:=ha.elem x
 have h₀:=hJ (hr n le_rfl i _ (Submodule.mul_mem_mul hi (B.pow_mem_pow hb n))
  (I.mul_mem_right _ hx))
 exact(hp.mem_or_mem h₀).resolve_right (fun h=>hn (hp.mem_of_pow_mem n h))
theorem saturation[Infinite K][IsNoetherianRing L](J:Ideal L)(A B:Submodule K L)
  [Module.Finite K A][Module.Finite K B]:
  ∃b∈B, ∃n:ℕ,NZ (J.colon {b^n}) b∧HighAgree A B J (J.colon {b^n}):=by
 have:=(Good.one (K:=K) (L:=L)).2
 obtain⟨b,hb,r,hr⟩:=(kernel (pencil A B) 1 J).regular true
 have hb':b∈B:=hb
 obtain⟨n,hn⟩:=sat_nz J b
 refine⟨b,hb',n,hn,r,?_⟩
 intro j hj i x hx hh
 have hm:x*b^n∈J:=Submodule.mem_colon_singleton.mp hh
 clear hh hn
 induction n generalizing x j with
 | zero=>simpa using hm
 | succ n ih=>
  have hc:b*x∈cell A B i (j+1):=cell_mul_right hb' hx
  have ht:=ih (j+1) (by omega:r≤j+1) (b*x) hc (by
   rw[pow_succ',←mul_assoc,mul_comm x] at hm
   exact hm)
  have h₁:x∈sheet (pencil A B) 1 (pair i j):=by
   rw[sheet,mul_one,piece_pair];exact hx
  have h₂:b*x∈(kernel (pencil A B) 1 J).sub (pair i j+unitAt true):=by
   rw[pair_succ]
   refine⟨?_,ht⟩
   rw[sheet,mul_one,piece_pair];exact hc
  exact(hr (pair i j) hj x h₁ h₂).2
end
end
section
open MvPolynomial Koala73.Geometry
variable{σ:Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable{U:ι→ Submodule K (MvPolynomial σ K)}{I J:Ideal (MvPolynomial σ K)}
variable{D E:Submodule K (MvPolynomial σ K)}{l r:List (Submodule K (MvPolynomial σ K))}
variable{n:ℕ}
variable[Infinite K]{g:MvPolynomial σ K}
/- AtlasRegularCut71 -/
section
theorem NZ.dim_lt(hg:NZ I g)(hi:I≤J)(h:g∈J)(hp:J≠ ⊤):dim J<dim I:=by
 let A:=standard σ K
 let P:=I⊔Ideal.span {g}
 have hj:P≤J:=sup_le hi (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
 have hd:=dim_anti (show I≤P from le_sup_left)
 suffices dim P<dim I from (dim_anti hj).trans_lt this
 by_contra! hh
 have hD:Good A:=standard_good σ K
 have hs:=symbol_split (ProperList.replicate hD (dim P)) (I:=I) (by simpa using hh) g
 rw[hg.colon] at hs
 have h₀:symbol P (List.replicate (dim P) A)≤0:=by unfold P at *;omega
 have hu:=deg_positive (ne_top_of_le_ne_top hp hj) hD (standard_ample σ K)
 unfold deg mixed at hu
 exact(not_le_of_gt hu) (by exact_mod_cast h₀)
theorem NZ.cut_dim(hg:NZ I g)(hd:dim I≤n+1):dim (I⊔Ideal.span {g})≤n:=by
 by_cases he:I⊔Ideal.span {g}= ⊤
 · rw[he];simp[dim]
 · have h:=hg.dim_lt le_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) he
   omega
theorem NZ.symbol_cut(hl:ProperList l)(hd:dim I≤l.length+1)
  (hD:Good D)(hn:NZ I g)(hg:g∈D):
  symbol (I⊔Ideal.span {g}) l≤ symbol I (D::l):=by
 have hv:=canon_valid (hl.cons hD)
 have he:∀A∈D::l, ∃i,canon (D::l) i=A:=fun _ h=>canon_mem h
 have hf:∀A∈l, ∃i,canon (D::l) i=A:=fun A h=>he A (by simp[h])
 let J:=I⊔Ideal.span {g}
 have hj:I≤J:=le_sup_left
 have h₀:=gap_moves hv hf hD hj (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)) hg
 have hh:dim J≤l.length:=hn.cut_dim hd
 have h₁:=eval_symbol hv hf hh hD
 have h₂:=symbol_fixed hv he (I:=I) hd
 obtain⟨d,ha,hb,hc⟩:=(h₀.both (h₁.both h₂)).use
 rw[hn.colon,hb] at ha
 rw[moves_cons] at hc
 rw[←hc]
 exact le_sub_iff_add_le.mpr ha
theorem NZ.mixed_cut(hn:NZ I g)(hl:ProperList l)(hd:dim I≤l.length+1)
  (hD:Good D)(hg:g∈D):mixed (I⊔Ideal.span {g}) l≤ mixed I (D::l):=by
 simp only[mixed]
 exact_mod_cast hn.symbol_cut hl hd hD hg
theorem NZ.mass_zero(hn:NZ I g)(T:JetTest σ K)(hg:g∈T.center)
  (hi:dim I≤n)(ht:n≤dim T.center):T.mass n I=0:=
 T.away (fun he=>not_le_of_gt (hn.dim_lt he hg T.prime.ne_top) (hi.trans ht))
end
/- AtlasOrbit71 -/
section
structure OrbitStep(A B:Submodule K R) (I J:Ideal R) (n:ℕ) (S:List (Ideal R)):Prop where
 dim_le:dim J≤n
 free:∃z∈B,NZ J z
 mono:I≤J
 rank:RankStep A B I J
 has:∀P∈S,P.IsPrime∧I≤P∧hull B≤P∧dim P=n
 globals:∀l:List (Submodule K R),ProperList l→l.length=n →
  ∀D:Submodule K R,Good D→B≤D →
  (S.map (fun P=>mixed P l)).sum+mixed J l≤ mixed I (D::l)
 germs:∀(T:JetTest σ K) (t:ℕ),(∀b∈B,T.order b t) →
  t*T.mass (n+1) I≤(S.map (T.mass n)).sum+T.mass n J
theorem orbit_step(hD:Good D)(ha:Ample D)[Module.Finite K E]
  (hd:dim I≤n+1)(hf:∃z∈E,NZ I z):
  ∃J S,OrbitStep D E I J n S:=by
 have:=hD.2
 obtain⟨⟨b,hb⟩,hn,ht⟩:=(general_filtered ha hD hf).choose
 let P:=I⊔Ideal.span {b}
 have hp:dim P≤n:=hn.cut_dim hd
 obtain⟨z,hz,m,hnz,hq⟩:=saturation P D E
 let J:=P.colon {z^m}
 have hpj:P≤J:=Ideal.le_colon
 have hj:=(dim_anti hpj).trans hp
 let Q:=P⊔Ideal.span {z^m}
 have hpq:P≤Q:=le_sup_left
 obtain⟨S,hS⟩:=weighted_cycle Q ((dim_anti hpq).trans hp)
 refine⟨J,S,hj,⟨z,hz,hnz⟩,le_trans le_sup_left hpj,?_,?_,?_,?_⟩
 · obtain⟨u,hu⟩:=ht.rank hn hb
   obtain⟨v,hv⟩:=hq.col_eqn hpj
   refine⟨u+v,fun j h i=> ?_⟩
   rw[hv (j+1) (by omega),hu j (by omega)]
 · intro L hL
   obtain⟨prime,hle,he⟩:=hS.has L hL
   have hl:=hpq.trans hle
   refine⟨prime,le_trans le_sup_left hl,Ideal.span_le.mpr ?_,he⟩
   intro x hx
   by_contra h
   have h₁:=hq.avoid ha hl prime hx h
   have h₂:z^m∈L:=hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
   have h₃:=(hnz.pow m).dim_lt h₁ h₂ prime.ne_top
   exact(not_lt.mpr (hj.trans he.ge)) h₃
 · intro l hl he A hA hle
   rw[mixed_list,mixed,mixed,←Int.cast_add]
   apply Int.cast_le.mpr
   exact(add_le_add_left (hS.budget l hl he) _).trans
    ((symbol_split hl (I:=P) (by omega) (z^m)).trans
     (hn.symbol_cut hl (by omega) hA (hle hb)))
 · intro T t ho
   exact(T.cut_mass (ho b hb) hd hp).trans
    ((T.split_mass (z^m) hp).trans (add_le_add_left (hS.germs T) _))
theorem OrbitStep.end_germ{S:List (Ideal R)}(h:OrbitStep D E I J n S)
  (T:JetTest σ K)(he:hull E≤T.center)(ht:n≤dim T.center):
  T.mass n J=0:=by
 obtain⟨b,hb,hn⟩:=h.free
 exact hn.mass_zero T (he (Ideal.subset_span hb)) h.dim_le ht
end
end
/- AtlasMotion71 -/
section
variable{I J H:Ideal L}{x y b:L}{i j m n:ℕ}
def ranks(A B:Submodule K L)(I:Ideal L):Table:=fun i j=>col I (cell A B i j)
def Motion(A B:Submodule K L)(I:Ideal L)(n:ℕ)(d:ℕ→ℕ):Prop:=
 ∀u v:ℕ,u+v=n→ ∃k:ℕ, ∀i j,k≤ i→k≤j→delta u v (ranks A B I) i j=d v
variable{d:ℕ→ℕ}
theorem Motion.step(h:Motion A B I (n+1) d)(s:RankStep A B I J):
  Motion A B J n (fun i=>d (i+1)):=by
 intro u v he
 obtain⟨k,hk⟩:=h u (v+1) (by omega)
 obtain⟨r,hr⟩:=s
 have hm:∀i j,0≤ i→ r≤j→ Atlas71.col (ranks A B I) i j=ranks A B J (i+0) (j+1):=
  fun i j _ h=>(hr j h i).symm
 refine⟨k+r+1,?_⟩
 intro i j hi hj
 obtain⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show 1≤j by omega)
 rw[Nat.add_comm 1 t]
 exact(delta_shift hm u v i t (Nat.zero_le _) (by omega)).symm.trans (hk i t (by omega) (by omega))
theorem Coeff_shift{f:ℕ→ℤ}{c:ℤ}(h:Coeff f n c)(a:ℕ):
  Coeff (fun m=>f (m+a)) n c:=by
 obtain⟨k,hk⟩:=h
 have hh (r m:ℕ):diff^[r] (fun m=>f (m+a)) m=diff^[r] f (m+a):=by
  induction r generalizing m with
  | zero=>rfl
  | succ r ih=>
   rw[Function.iterate_succ_apply',Function.iterate_succ_apply',diff,diff,
    ih,ih,show m+1+a=m+a+1 by omega]
 exact⟨k,fun m hm=>(hh n m).trans (hk _ (by omega))⟩
theorem Motion.pure(h:Motion A B I n d):
  ∃j:ℕ,Coeff (fun m=>col I (cell A B m j)) n (d 0):=by
 obtain⟨k,hk⟩:=h n 0 rfl
 have hh (r m:ℕ):diff^[r] (fun m=>col I (cell A B m k)) m =
   delta r 0 (ranks A B I) m k:=by
  induction r generalizing m with
  | zero=>rfl
  | succ r ih=>
   rw[Function.iterate_succ_apply',diff,delta_succ,row,ih,ih]
 exact⟨k,k,fun m hm=>(hh n m).trans (hk _ _ hm le_rfl)⟩
theorem Motion.coefficient(h:Motion A B I n d)
  (hA:Good A)(ha:Ample A)[Module.Finite K B](hf:∃z∈B,NZ I z)
  {r:ℤ}(hc:Coeff (fun m=>col I (A^m)) n r):r=d 0:=by
 obtain⟨j,hj⟩:=h.pure
 obtain⟨z,hz,hn⟩:=hf
 have:=hA.2
 refine le_antisymm (hc.compare hj ⟨0,?_⟩) ?_
 · intro m _
   have:=(hA.pow m).2
   exact col_inj (hn.pow j) (fun x hx=>by rw[mul_comm];exact Submodule.mul_mem_mul hx (B.pow_mem_pow hz j))
 · obtain⟨a,ha'⟩:=ha (B^j) (Module.Finite.iff_fg.mpr ((Submodule.FG.of_finite (N:=B)).pow _))
   refine hj.compare (Coeff_shift hc a) ⟨0,?_⟩
   intro m _
   have:=(hA.pow (m+a)).2
   have ht:cell A B m j≤A^(m+a):=by
    rw[pow_add]
    exact Submodule.mul_le.mpr fun _ hx _ hy=>Submodule.mul_mem_mul hx (ha' hy)
   unfold col
   exact_mod_cast Submodule.finrank_mono
    (Submodule.map_mono (f:=(Ideal.Quotient.mkₐ K I).toLinearMap) ht)
open MvPolynomial Koala73.Geometry
variable{σ:Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable{U:ι→ Submodule K (MvPolynomial σ K)}{I J:Ideal (MvPolynomial σ K)}
variable{D E:Submodule K (MvPolynomial σ K)}{l r:List (Submodule K (MvPolynomial σ K))}
variable{n:ℕ}
variable[Infinite K]{g:MvPolynomial σ K}
theorem Motion.identity(h:Motion D E I n d)
  (hD:Good D)(ha:Ample D)[Module.Finite K E](hf:∃z∈E,NZ I z)
  (hd:dim I≤n)(hp:0<d 0):dim I=n∧deg I D=d 0:=by
 have hc:=pure_symbol I hD ha hd
 have he:=h.coefficient hD ha hf hc
 rw[he] at hc
 have hi:I≠ ⊤ := by
  rintro rfl
  have he':Coeff (fun m=>col (⊤ : Ideal R) (D^m)) n 0:=by
   have h0 (m:ℕ):col (⊤ : Ideal R) (D^m)=0:=by
    have:=(hD.pow m).2
    rw[col_eq,Submodule.restrictScalars_top,inf_top_eq,sub_self]
   have hh (r m:ℕ):diff^[r] (fun m=>col (⊤ : Ideal R) (D^m)) m=0:=by
    induction r generalizing m with
    | zero=>exact h0 m
    | succ r ih=>rw[Function.iterate_succ_apply',diff,ih,ih,sub_self]
   exact⟨0,fun m _=>hh n m⟩
  have:=hc.unique he'
  omega
 exact pure_identify hi hD ha hp hc
end
end
/- AtlasInitial71 -/
section
open Module MvPolynomial Koala73.Geometry
open scoped Classical
universe uK
variable{σ K L:Type uK} [Field K][Field L][Algebra K L]
local notation "R" => MvPolynomial σ K
variable{A B:Submodule K (MvPolynomial σ K)}{φ:MvPolynomial σ K →ₐ[K] L}{c:L}{n:ℕ}
theorem scaled_prod(A B:Submodule K R)(φ:R →ₐ[K] L)(a b:L):
  scaled φ A a*scaled φ B b=scaled φ (A*B) (a*b):=by
 apply le_antisymm
 · apply Submodule.mul_le.mpr
   rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
   change a*φ x*(b*φ y)∈_
   rw[mul_mul_mul_comm,←map_mul]
   exact scaled_mem (Submodule.mul_mem_mul hx hy) _
 · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
   apply Submodule.mul_induction_on (C:=fun x=>a*b*φ x∈scaled φ A a*scaled φ B b) hx
   · intro x hx y hy
     change a*b*φ (x*y)∈_
     rw[map_mul,mul_mul_mul_comm]
     exact Submodule.mul_mem_mul (scaled_mem hx _) (scaled_mem hy _)
   · intro x y hx hy
     rw[map_add,mul_add];exact Submodule.add_mem _ hx hy
theorem scaled_zero(φ:R →ₐ[K] L):scaled φ 1 1=1:=by
 refine le_antisymm ?_ (Submodule.one_le.mpr ?_)
 · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
   obtain⟨a,rfl⟩:=Submodule.mem_one.mp hx
   change 1*φ (algebraMap K R a)∈_
   rw[one_mul,AlgHom.commutes]
   exact Submodule.mem_one.mpr ⟨_,rfl⟩
 · simpa only[map_one,one_mul] using
    (scaled_mem (φ:=φ) (Submodule.one_le.mp (le_refl (1:Submodule K R))) 1)
theorem scaled_pow(φ:R →ₐ[K] L)(A:Submodule K R)(c:L)(m:ℕ):
  (scaled φ A c)^m=scaled φ (A^m) (c^m):=by
 induction m with
 | zero=>simp only[pow_zero,scaled_zero]
 | succ m ih=>rw[pow_succ,ih,scaled_prod,pow_succ,pow_succ]
theorem scaled_plain(φ:R →ₐ[K] L)(A:Submodule K R):
  scaled φ A 1=A.map φ.toLinearMap:=by simp[scaled]
theorem scaled_table(hm:RationalModel φ)(hc:c≠0)
  (A B:Submodule K R)[Module.Finite K A][Module.Finite K B]:
  H (A.map φ.toLinearMap) (scaled φ B c)=ranks A B ⊥ := by
 funext i j
 have he:Atlas71.cell (A.map φ.toLinearMap) (scaled φ B c) (i,j) =
   scaled φ (cell A B i j) (c^j):=by
  change (A.map φ.toLinearMap)^i*(scaled φ B c)^j=_
  rw[←scaled_plain,scaled_pow,scaled_pow,scaled_prod,one_pow,one_mul,cell]
 rw[H,Hilb,he,scaled_rank hm.injective _ (pow_ne_zero _ hc),ranks,col_eq,
  Submodule.restrictScalars_bot,inf_bot_eq]
 simp
theorem scaled_motion(hm:RationalModel φ)(hc:c≠0)
  [Module.Finite K A][Module.Finite K B]
  (p:Atlas71.Profile (A.map φ.toLinearMap) (scaled φ B c) n):Motion A B ⊥ n p.d:=by
 intro u v h
 obtain⟨k,hk⟩:=p.degree u v h
 rw[scaled_table hm hc A B] at hk
 exact⟨k,fun i j hi hj=>hk i j (by omega) (fun _=>hi) (fun _=>hj)⟩
end
section
open AddMonoidAlgebra Module Finset
open scoped Classical
variable{K L ι:Type*} [Field K][CommRing L][Algebra K L][Fintype ι]
variable{V:ι→ Submodule K L}{A B:Submodule K L}
variable{I J H:Ideal L}{x y b:L}{i j m n:ℕ}
/- AtlasPowerCol71 -/
section
theorem col_div[Module.Finite K A][Module.Finite K B]
  (h:∀x∈A,b*x∈B)(hn:∀x,b*x∈I.restrictScalars K⊔B →
   x∈(I.colon {b}).restrictScalars K⊔A):
  col (I⊔Ideal.span {b}) B=col I B-col (I.colon {b}) A:=by
 let C:=B⊓I.restrictScalars K
 let f:=LinearMap.mulLeft K b
 have hiff (x:L):b*x∈I↔x∈I.colon {b}:=by
  rw[mul_comm,Submodule.mem_colon_singleton];rfl
 have he:A⊓C.comap f=A⊓(I.colon {b}).restrictScalars K:=by
  ext x
  exact⟨fun hh=>⟨hh.1,(hiff x).mp hh.2.2⟩,fun hh=>⟨hh.1,h _ hh.1,(hiff x).mpr hh.2⟩⟩
 have hq:B⊓(I⊔Ideal.span {b}).restrictScalars K=C⊔A.map f:=by
  refine le_antisymm ?_ (sup_le (fun x hx=>⟨hx.1,Ideal.mem_sup_left hx.2⟩) ?_)
  · intro x hx
    have ht:x∈I⊔Ideal.span {b}:=hx.2
    obtain⟨u,hu,v,hv,eq⟩:=Submodule.mem_sup.mp ht
    obtain⟨y,rfl⟩:=Ideal.mem_span_singleton'.mp hv
    rw[mul_comm] at eq
    have hy:b*y∈I.restrictScalars K⊔B:=
     Submodule.mem_sup.mpr ⟨-u,I.neg_mem hu,x,hx.1,by rw[←eq,neg_add_cancel_left]⟩
    obtain⟨w,hw,z,hz,rfl⟩:=Submodule.mem_sup.mp (hn y hy)
    rw[mul_add,←add_assoc] at eq
    refine Submodule.mem_sup.mpr ⟨u+b*w,⟨?_,I.add_mem hu ((hiff w).mpr hw)⟩,b*z,⟨z,hz,rfl⟩,eq⟩
    rw[show u+b*w=x-b*z by rw[←eq,add_sub_cancel_right]]
    exact B.sub_mem hx.1 (h _ hz)
  · rintro _ ⟨x,hx,rfl⟩
    exact⟨h _ hx,Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨x,mul_comm x b⟩)⟩
 have h0:=add_rank A _ C f he
 rw[col_eq,hq,h0,col_eq,col_eq]
 unfold C
 omega
theorem col_mono[Module.Finite K B](I:Ideal L)(h:A≤B):
  col I A≤col I B:=by
 unfold col
 exact_mod_cast Submodule.finrank_mono
  (Submodule.map_mono (f:=(Ideal.Quotient.mkₐ K I).toLinearMap) h)
theorem col_le[Module.Finite K A](h:I≤J):col J A≤col I A:=by
 rw[col_eq,col_eq]
 have hp:A⊓I.restrictScalars K≤A⊓J.restrictScalars K:=
  inf_le_inf_left _ (fun _ hx=>h hx)
 have:=Submodule.finrank_mono hp
 omega
theorem col_power[Module.Finite K A](b:L)(h:∀x,b*x∈A→x∈A)(r:ℕ):
  col (Ideal.span {b^r}) A≤(r:ℤ)*col (Ideal.span {b}) A:=by
 induction r with
 | zero=>
  rw[pow_zero,Ideal.span_singleton_one,col_eq,Submodule.restrictScalars_top,inf_top_eq]
  simp
 | succ r ih=>
  let I:=Ideal.span {b^(r+1)}
  let D:=A.comap (LinearMap.mulLeft K b)
  have hd:D≤A:=fun x hx=>h x hx
  have:Module.Finite K D:=Submodule.finiteDimensional_of_le hd
  have hl:Ideal.span {b^r}≤I.colon {b}:=by
   apply Ideal.span_le.mpr
   apply Set.singleton_subset_iff.mpr
   apply Submodule.mem_colon_singleton.mpr
   change b^r*b∈I
   rw[←pow_succ]
   exact Ideal.mem_span_singleton_self _
  have hi:I≤Ideal.span {b}:=by
   apply Ideal.span_le.mpr
   exact Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton'.mpr ⟨b^r,(pow_succ _ _).symm⟩)
  have hn:∀x,b*x∈I.restrictScalars K⊔A→x∈(I.colon {b}).restrictScalars K⊔D:=by
   intro x hx
   obtain⟨u,hu,v,hv,eq⟩:=Submodule.mem_sup.mp hx
   obtain⟨y,hy⟩:=Ideal.mem_span_singleton'.mp (hi hu)
   refine Submodule.mem_sup.mpr ⟨y,Submodule.mem_colon_singleton.mpr (hy.symm ▸ hu:y*b∈I),
    x-y,?_,add_sub_cancel _ _⟩
   change b*(x-y)∈A
   rw[mul_sub,mul_comm b y,hy,←eq,add_sub_cancel_left]
   exact hv
  have he:=col_div (b:=b) (I:=I) (B:=A) (A:=D) (fun _ hx=>hx) hn
  rw[sup_eq_right.mpr hi] at he
  have hh:=((col_mono (I.colon {b}) hd).trans (col_le hl)).trans ih
  rw[Nat.cast_succ,add_mul,one_mul]
  change col I A≤_
  omega
end
/- AtlasTower71 -/
section
theorem Ample.inc(ha:Ample A)(h:A≤B):Ample B:=by
 intro D hd
 obtain⟨n,hn⟩:=ha D hd
 refine⟨n,hn.trans ?_⟩
 clear hn
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[pow_succ,pow_succ]
  exact Submodule.mul_le.mpr fun _ hx _ hy=>Submodule.mul_mem_mul (ih hx) (h hy)
theorem le_prod(hB:1∈B):A≤A*B:=fun _ hx=>by
 simpa only[mul_one] using Submodule.mul_mem_mul hx hB
theorem pencil_good(ha:Ample A)(hA:Good A)(hB:Good B):Valid (pencil A B):=by
 refine⟨?_,ha.inc ?_⟩
 · intro t;cases t;exact hA;exact hB
 · rw[product,piece_pair,cell,pow_one,pow_one]
   exact le_prod hB.1
theorem cell_moves(A B:Submodule K L)(I:Ideal L)(u v i j:ℕ):
  moves (List.replicate v B ++ List.replicate u A) (col I) (cell A B i j) =
  delta u v (ranks A B I) i j:=by
 induction v generalizing i j with
 | zero=>
  simp only[List.replicate_zero,List.nil_append]
  induction u generalizing i with
  | zero=>rfl
  | succ u ih=>
   rw[List.replicate_succ,moves_cons,show cell A B i j*A=cell A B (i+1) j
    by rw[cell,cell,pow_succ,mul_right_comm],ih,ih,delta_succ,row]
 | succ v ih=>
  rw[List.replicate_succ,List.cons_append,moves_cons,
   show cell A B i j*B=cell A B i (j+1) by rw[cell,cell,pow_succ,mul_assoc],ih,ih]
  unfold delta
  rw[Function.iterate_succ_apply' Atlas71.col,commute.iterate_left u]
  rfl
theorem diff_cell(A B:Submodule K L)(I:Ideal L)(n i j:ℕ):
  moves (List.replicate n A) (col I) (cell A B i j) =
  diff^[n] (fun m=>col I (cell A B m j)) i:=by
 induction n generalizing i with
 | zero=>rfl
 | succ n ih=>
  rw[List.replicate_succ,moves_cons,show cell A B i j*A=cell A B (i+1) j
   by rw[cell,cell,pow_succ,mul_right_comm],ih,ih,Function.iterate_succ_apply',diff]
open MvPolynomial Koala73.Geometry
variable{σ:Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable{U:ι→ Submodule K (MvPolynomial σ K)}{I J:Ideal (MvPolynomial σ K)}
variable{D E:Submodule K (MvPolynomial σ K)}{l r:List (Submodule K (MvPolynomial σ K))}
variable{n:ℕ}
variable[Infinite K]{g:MvPolynomial σ K}
theorem on_pair(ha:Ample D)(hD:Good D)(hE:Good E)
  (hl:∀A∈l,A=D∨A=E)(hd:dim I≤l.length):
  ∃k:ℕ, ∀i j,k≤ i→k≤j→moves l (col I) (cell D E i j)=symbol I l:=by
 have he:∀A∈l, ∃t,pencil D E t=A:=by
  intro A h
  exact(hl _ h).elim (fun h'=>⟨false,h'.symm⟩) (fun h'=>⟨true,h'.symm⟩)
 obtain⟨k,hk⟩:=High.uniform (symbol_fixed (pencil_good ha hD hE) he hd)
 refine⟨k,fun i j hi hj=> ?_⟩
 have hh:=hk (pair i j) (by intro t;cases t;exact hi;exact hj)
 rw[piece_pair] at hh
 exact hh
theorem symbol_pair(ha:Ample D)(hD:Good D)(hE:Good E)
  {u v:ℕ}(hd:dim I≤u+v):
  ∃k:ℕ, ∀i j,k≤ i→k≤j →
   delta u v (ranks D E I) i j =
   symbol I (List.replicate v E ++ List.replicate u D):=by
 simp_rw [←cell_moves]
 apply on_pair ha hD hE _ (by simp;omega)
 intro A h
 rcases List.mem_append.mp h with hl|hr
 · exact .inr (List.mem_replicate.mp hl).2
 · exact .inl (List.mem_replicate.mp hr).2
end
/- AtlasCapSymbol71 -/
section
def Sharp(A B:Submodule K L)(b:L):=
 b∈B∧b≠0∧ ∀i j x,b^j*x∈cell A B i j→x∈A^i
theorem Sharp.trim(hs:Sharp A B b)(hu:1∈B)(i:ℕ)
  (x:L)(hx:b*x∈A^i):x∈A^i:=by
 apply hs.2.2 i 1 x
 rw[pow_one,cell,pow_one]
 exact le_prod hu hx
theorem Sharp.cap(hs:Sharp A B b)[IsDomain L](ha:Ample A)(hA:Good A)
  (hB:Good B)(j:ℕ):
  ∃c:ℕ, ∀i,col (⊥ : Ideal L) (cell A B i j)-col ⊥ (A^i) ≤
   (j:ℤ)*col (Ideal.span {b}) (A^(i+c)):=by
 have:=hA.2
 have:=hB.2
 obtain⟨c,hc⟩:=ha _ (hB.pow j).2
 refine⟨c,fun i=> ?_⟩
 have:=(hA.pow i).2
 have:=(hA.pow (i+c)).2
 have hn:NZ ⊥ (b^j):=fun x h=>(mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hs.2.1)
 have ht:∀x∈A^i,b^j*x∈cell A B i j:=by
  intro x hx;rw[mul_comm]
  exact Submodule.mul_mem_mul hx (B.pow_mem_pow hs.1 j)
 have he:=col_diff hn ht (by
  simp only[Submodule.restrictScalars_bot,bot_sup_eq]
  exact hs.2.2 i j)
 rw[bot_sup_eq] at he
 rw[←he]
 refine(col_mono _ ?_).trans (col_power b (hs.trim hB.1 (i+c)) j)
 rw[pow_add]
 exact Submodule.mul_le.mpr fun _ hx _ hy=>Submodule.mul_mem_mul hx (hc hy)
theorem scale_coeff{f:ℕ→ℤ}{r:ℤ}(h:Coeff f n r)(a:ℤ):
  Coeff (fun m=>a*f m) n (a*r):=by
 obtain⟨k,hk⟩:=h
 have he (u m:ℕ):diff^[u] (fun m=>a*f m) m=a*diff^[u] f m:=by
  induction u generalizing m with
  | zero=>rfl
  | succ u ih=>rw[Function.iterate_succ_apply',diff,ih,ih,
    Function.iterate_succ_apply',diff,mul_sub]
 exact⟨k,fun m hm=>(he _ _).trans (congrArg _ (hk _ hm))⟩
theorem cell_jump(A B:Submodule K L)(I:Ideal L)(n k r:ℕ){s:ℤ}
  (h:∀i j,k≤ i→k≤j→moves (B::List.replicate n A) (col I) (cell A B i j)=s):
  Coeff (fun m=>col I (cell A B m (k+r))-col I (cell A B m k)) n (r*s):=by
 have aux (a u i:ℕ):diff^[u] (fun m=>col I (cell A B m a)-col I (cell A B m k)) i =
   moves (List.replicate u A) (col I) (cell A B i a) -
   moves (List.replicate u A) (col I) (cell A B i k):=by
  rw[diff_cell,diff_cell]
  induction u generalizing i with
  | zero=>rfl
  | succ u ih=>simp only[Function.iterate_succ_apply',diff,ih];omega
 refine⟨k,?_⟩
 intro i hi
 rw[aux]
 induction r with
 | zero=>simp
 | succ r ih=>
  have hr:=h i (k+r) hi (by omega)
  rw[moves_cons,show cell A B i (k+r)*B=cell A B i (k+r+1)
   by rw[cell,cell,pow_succ,mul_assoc]] at hr
  rw[←add_assoc,Nat.cast_succ,add_mul,one_mul]
  omega
theorem NZ.bot[IsDomain L](h:b≠0):NZ ⊥ b:=
 fun _ hx=>(mul_eq_zero.mp hx).resolve_left h
open MvPolynomial Koala73.Geometry
variable{σ:Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable{U:ι→ Submodule K (MvPolynomial σ K)}{I J:Ideal (MvPolynomial σ K)}
variable{D E:Submodule K (MvPolynomial σ K)}{l r:List (Submodule K (MvPolynomial σ K))}
variable{n:ℕ}
variable[Infinite K]{g:MvPolynomial σ K}
theorem Sharp.symbol(hs:Sharp D E g)(ha:Ample D)(hD:Good D)(hE:Good E)
  (hd:dim (⊥ : Ideal R)≤n+1):
  symbol ⊥ (E::List.replicate n D)=symbol (Ideal.span {g}) (List.replicate n D):=by
 have hz:=NZ.bot hs.2.1
 have hp:=hz.cut_dim hd
 rw[bot_sup_eq] at hp
 refine le_antisymm ?_ ?_
 · let s:=Multi.symbol (⊥ : Ideal R) (E::List.replicate n D)
   let t:=Multi.symbol (Ideal.span {g}) (List.replicate n D)
   obtain⟨k,hk⟩:=on_pair (I:=⊥) (l:=E::List.replicate n D) ha hD hE (by
    intro A h;rcases List.mem_cons.mp h with h|h
    · exact .inr h
    · exact .inl (List.mem_replicate.mp h).2) (by simpa using hd)
   have h (r:ℕ):(r:ℤ)*s≤((k+r:ℕ):ℤ)*t:=by
    obtain⟨a,ha'⟩:=hs.cap ha hD hE (k+r)
    have h₀:=cell_jump D E ⊥ n k r hk
    have h₁:=scale_coeff (Coeff_shift (pure_symbol _ hD ha hp) a) ((k+r:ℕ):ℤ)
    refine h₀.compare h₁ ⟨0,fun i _=> ?_⟩
    have:=hD.2
    have:=hE.2
    have hi:D^i≤cell D E i k:=le_prod (hE.pow k).1
    exact(sub_le_sub_left (col_mono ⊥ hi) _).trans (ha' i)
   suffices s≤t from this
   have hq:=h (((k:ℤ)*t).toNat+1)
   rw[Nat.cast_add k,add_mul (k:ℤ)] at hq
   by_contra! ht
   have h₂:=mul_le_mul_of_nonneg_left (show t+1≤ s by omega)
    (Nat.cast_nonneg (α:=ℤ) (((k:ℤ)*t).toNat+1))
   rw[mul_add,mul_one] at h₂
   omega
 · have hc:=hz.symbol_cut (ProperList.replicate hD n) (by simpa using hd) hE hs.1
   simpa only[bot_sup_eq] using hc
end
end
/- AtlasMonge71 -/
section
open Module MvPolynomial Koala73.Geometry
open scoped Classical
universe uK
variable{σ K L:Type uK} [Field K][Field L][Algebra K L]
local notation "R" => MvPolynomial σ K
variable{A B:Submodule K (MvPolynomial σ K)}{φ:MvPolynomial σ K →ₐ[K] L}{c:L}{n:ℕ}
variable[Finite σ][Infinite K]
theorem pair_degree(hm:RationalModel φ)(ha:Ample A)(hA:Good A)
  (hB:Good B)(hx:∀i,MvPolynomial.X i∈A)(hy:∀i,MvPolynomial.X i∈B)
  {u v:ℕ}(hg:Growth (Rk (A.map φ.toLinearMap)) (u+v))
  (hd:dim (⊥ : Ideal R)≤u+v):
  ∃r:ℕ,Degree (H (A.map φ.toLinearMap) (B.map φ.toLinearMap)) u v r ∧
   mixed (⊥ : Ideal R) (List.replicate v B ++ List.replicate u A)=r:=by
 have h₁:(1:L)∈A.map φ.toLinearMap:=⟨1,hA.1,map_one φ⟩
 have h₂:(1:L)∈B.map φ.toLinearMap:=⟨1,hB.1,map_one φ⟩
 have:=hA.2
 have:=hB.2
 obtain⟨r,_,hr⟩:=degree_exists h₁ h₂
  (hm.cover h₁ (fun i=>Submodule.mem_map_of_mem (hx i)))
  (hm.cover h₂ (fun i=>Submodule.mem_map_of_mem (hy i))) u v hg
 refine⟨r,hr,?_⟩
 obtain⟨k,hk⟩:=symbol_pair ha hA hB hd
 obtain⟨t,ht⟩:=hr
 have he:=scaled_table hm one_ne_zero A B
 rw[scaled_plain] at he
 rw[he] at ht
 have h:=(hk (t+k) (t+k) (by omega) (by omega)).symm.trans
  (ht _ _ (by omega) (fun _=>by omega) (fun _=>by omega))
 rw[mixed,h,Int.cast_natCast]
theorem mixed_index_gen(hm:RationalModel φ)(hA:Good A)(hB:Good B)
  (hx:∀i,MvPolynomial.X i∈A)(hy:∀i,MvPolynomial.X i∈B)
  (hg:Growth (Rk (A.map φ.toLinearMap)) (n+2))
  (hd:dim (⊥ : Ideal R)≤n+2):
  mixed (⊥ : Ideal R) (List.replicate (n+2) A) *
   mixed (⊥ : Ideal R) (B::B::List.replicate n A) ≤
   mixed (⊥ : Ideal R) (B::List.replicate (n+1) A)^2:=by
 have h₁:(1:L)∈A.map φ.toLinearMap:=⟨1,hA.1,map_one φ⟩
 have h₂:(1:L)∈B.map φ.toLinearMap:=⟨1,hB.1,map_one φ⟩
 have:=hA.2
 have:=hB.2
 have hf (u v:ℕ):=pair_degree hm (ample_coords hA.1 hx) hA hB hx hy (u:=u) (v:=v)
 obtain⟨r,hr,pr⟩:=hf (u:=n+2) (v:=0) hg hd
 obtain⟨s,hs,ps⟩:=hf (u:=n+1) (v:=1) hg hd
 obtain⟨t,ht,pt⟩:=hf (u:=n) (v:=2) hg hd
 have he:=mixed_index h₁ h₂
  (hm.cover h₁ (fun i=>Submodule.mem_map_of_mem (hx i)))
  (hm.cover h₂ (fun i=>Submodule.mem_map_of_mem (hy i))) n 0 hg hr hs ht
 simp only[List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append] at pr ps pt ⊢
 rw[pr,pt,ps]
 exact_mod_cast he
theorem mixed_index_any(hm:RationalModel φ)(hA:Good A)(hB:Good B)
  (hx:∀i,MvPolynomial.X i∈A)(hg:Growth (Rk (A.map φ.toLinearMap)) (n+2))
  (hd:dim (⊥ : Ideal R)≤n+2):
  mixed (⊥ : Ideal R) (List.replicate (n+2) A) *
   mixed (⊥ : Ideal R) (B::B::List.replicate n A) ≤
   mixed (⊥ : Ideal R) (B::List.replicate (n+1) A)^2:=by
 have hy:∀i,MvPolynomial.X i∈A*B:=fun i=>le_prod hB.1 (hx i)
 have h:=mixed_index_gen hm hA (hA.mul hB) hx hy hg hd
 have hl:=ProperList.replicate hA n
 have hs:dim (⊥ : Ideal R)≤(A::List.replicate n A).length+1:=by simpa using hd
 have hb:dim (⊥ : Ideal R)≤(B::List.replicate n A).length+1:=by simpa using hd
 have ht:dim (⊥ : Ideal R)≤(A*B::List.replicate n A).length+1:=by simpa using hd
 simp only[List.replicate_succ] at h ⊢
 rw[mixed_mul (hl.cons (hA.mul hB)) ht hA hB,
  mixed_perm ((hl.cons (hA.mul hB)).cons hA) (by simpa using hd) (List.Perm.swap _ _ _),
  mixed_perm ((hl.cons (hA.mul hB)).cons hB) (by simpa using hd) (List.Perm.swap _ _ _),
  mixed_mul (hl.cons hA) hs hA hB,mixed_mul (hl.cons hB) hb hA hB,
  mixed_perm ((hl.cons hB).cons hA) (by simpa using hd) (List.Perm.swap _ _ _)] at h
 linarith only[h]
end
/- AtlasBill71 -/
section
open AddMonoidAlgebra Module Finset
open scoped Classical
variable{K L ι:Type*} [Field K][CommRing L][Algebra K L][Fintype ι]
variable{V:ι→ Submodule K L}{A B:Submodule K L}
open MvPolynomial Koala73.Geometry
variable{σ:Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable{U:ι→ Submodule K (MvPolynomial σ K)}{I J:Ideal (MvPolynomial σ K)}
variable{D E:Submodule K (MvPolynomial σ K)}{l r:List (Submodule K (MvPolynomial σ K))}
variable{n:ℕ}
variable[Infinite K]{g:MvPolynomial σ K}
def fee(A:Submodule K R)(S:List (Ideal R)):=(S.map (fun P=>deg P A)).sum
omit [Infinite K] in
theorem fee_eq{S:List (Ideal R)}(h:∀P∈S,dim P=n)(D:Submodule K R):
  fee D S=(S.map (fun P=>mixed P (List.replicate n D))).sum:=by
 unfold fee
 congr 1
 apply List.map_congr_left
 intro P hP
 rw[deg,h P hP]
structure Stage(A B:Submodule K R) (I:Ideal R) (n:ℕ) (d:ℕ→ℕ):Prop where
 good:Good A
 ample:Ample A
 finite:Module.Finite K B
 free:∃z∈B,NZ I z
 dim_le:dim I≤n
 motion:Motion A B I n d
 positive:∀i≤n,0<d i
variable{d:ℕ→ℕ}
theorem Stage.dim_deg(p:Stage D E I n d):dim I=n∧deg I D=d 0:=
 have:=p.finite
 p.motion.identity p.good p.ample p.free p.dim_le (p.positive _ (Nat.zero_le _))
omit [Infinite K] in
theorem Stage.advance(p:Stage D E I (n+1) d)(hf:∃z∈E,NZ J z)
  (hd:dim J≤n)(h:RankStep D E I J):
  Stage D E J n (fun i=>d (i+1)):=
 ⟨p.good,p.ample,p.finite,hf,hd,p.motion.step h,fun i hi=>p.positive _ (by omega)⟩
theorem Stage.next(p:Stage D E I (n+1) d):
  ∃J S,OrbitStep D E I J n S∧Stage D E J n (fun i=>d (i+1)):=by
 have:=p.finite
 obtain⟨J,S,h⟩:=orbit_step p.good p.ample p.dim_le p.free
 exact⟨J,S,h,p.advance h.free h.dim_le h.rank⟩
theorem Stage.bill(p:Stage D E I (n+1) d){S:List (Ideal R)}
  (q:OrbitStep D E I J n S){M:Submodule K R}(hM:Good M)(hE:E≤M):
  fee D S+(d 1:ℚ)≤ mixed I (M::List.replicate n D):=by
 have h:=q.globals _ (ProperList.replicate p.good n) (by simp) _ hM hE
 obtain⟨hd,hj⟩:=(p.advance q.free q.dim_le q.rank).dim_deg
 rw[deg,hd] at hj
 rw[fee_eq (fun P hP=>(q.has P hP).2.2.2) D,←hj]
 exact h
theorem Stage.budget(p:Stage D E I (n+1) d){S:List (Ideal R)}
  (q:OrbitStep D E I J n S)(hE:E≤D):
  fee D S≤(d 0:ℚ)-(d 1:ℚ):=by
 obtain⟨hd,hu⟩:=p.dim_deg
 rw[deg,hd,List.replicate_succ] at hu
 exact le_sub_iff_add_le.mpr ((p.bill q p.good hE).trans_eq hu)
theorem Stage.initial(hD:Good D)(ha:Ample D)(he:E≠ ⊥)[Module.Finite K E]
  (hd:dim (⊥ : Ideal R)≤n)(h:Motion D E ⊥ n d)
  (hp:∀i≤n,0<d i):Stage D E ⊥ n d:=by
 obtain⟨b,hb,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot he
 exact⟨hD,ha,inferInstance,⟨b,hb,NZ.bot hn⟩,hd,h,hp⟩
end
end Atlas71.Multi
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasTwo71 -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable{K L ι:Type*} [Field K][CommRing L][Algebra K L][Fintype ι]
variable{V:ι→ Submodule K L}{A B:Submodule K L}
open MvPolynomial Koala73.Geometry
variable{σ:Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable{U:ι→ Submodule K (MvPolynomial σ K)}{I J:Ideal (MvPolynomial σ K)}
variable{D E:Submodule K (MvPolynomial σ K)}{l r:List (Submodule K (MvPolynomial σ K))}
variable{n:ℕ}
variable[Infinite K]{g:MvPolynomial σ K}
def IndexTwo(A:Submodule K R)(n:ℕ):=
 ∀B:Submodule K R,Good B →
  mixed (⊥ : Ideal R) (List.replicate (n+2) A) *
   mixed (⊥ : Ideal R) (B::B::List.replicate n A) ≤
   mixed (⊥ : Ideal R) (B::List.replicate (n+1) A)^2
structure Removed(E:Submodule K R) (n:ℕ) (S:List (Ideal R)):Prop where
 has:∀P∈S,P.IsPrime∧hull E≤P∧dim P=n
 localTest:∀(T:JetTest σ K),n≤dim T.center→hull E≤T.center →
  ∀t,(∀b∈E,T.order b t)→(t:ℚ)^2*T.mass (n+2) ⊥ ≤ (S.map (T.mass n)).sum
variable{d:ℕ→ℕ}{M:Submodule K (MvPolynomial σ K)}
theorem Stage.second(p:Stage D E ⊥ (n+2) d)(hI:IndexTwo D n)
  (hM:Good M)(hE:E≤M)(h:Sharp D M g)(hg:g∈E)
  (hr:RankStep D E ⊥ (Ideal.span {g}))(hf:∃z∈E,NZ (Ideal.span {g}) z):
  ∃S,Removed E n S∧(d 0:ℚ)*(fee D S+(d 2:ℚ))≤(d 1:ℚ)^2:=by
 have hz:=NZ.bot h.2.1
 have hd:=hz.cut_dim p.dim_le
 rw[bot_sup_eq] at hd
 have q:=p.advance hf hd hr
 obtain⟨J,S,hs,_⟩:=q.next
 refine⟨S,⟨fun P hP=>⟨(hs.has P hP).1,(hs.has P hP).2.2⟩,?_⟩,?_⟩
 · intro T ht he t ho
   have h₁:=T.cut_mass (ho g hg) p.dim_le (by rwa[bot_sup_eq])
   rw[bot_sup_eq] at h₁
   have h₂:=hs.germs T t ho
   rw[hs.end_germ T he ht,add_zero] at h₂
   rw[pow_two,mul_assoc]
   exact(mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans h₂
 · have h₁:=q.bill hs hM hE
   have h₂:=hz.mixed_cut ((ProperList.replicate p.good n).cons hM)
    (by simpa using p.dim_le) hM (hE hg)
   rw[bot_sup_eq] at h₂
   have h₃:=hI M hM
   have h₄:mixed ⊥ (M::List.replicate (n+1) D)=d 1:=by
    obtain⟨hd',hv⟩:=q.dim_deg
    rw[deg,hd',mixed] at hv
    rw[mixed,h.symbol p.ample p.good hM p.dim_le]
    exact hv
   obtain⟨hd',hv⟩:=p.dim_deg
   rw[deg,hd'] at hv
   rw[hv,h₄] at h₃
   exact(mul_le_mul_of_nonneg_left (h₁.trans h₂) (Nat.cast_nonneg _)).trans h₃
theorem Stage.two(p:Stage D E ⊥ (n+2) d)(hI:IndexTwo D n)
  (hM:Good M)(hE:E≤M)(h:General K (fun b:E=>Sharp D M b.val))
  (hf:∀b∈E,b≠0→ ∃z∈E,NZ (Ideal.span {b}) z):
  ∃S,Removed E n S∧(d 0:ℚ)*(fee D S+(d 2:ℚ))≤(d 1:ℚ)^2:=by
 have:=p.finite
 have:=p.good.2
 obtain⟨⟨b,hb⟩,hs,hn,ht⟩:=(h.and (general_filtered p.ample p.good p.free)).choose
 have hr:=ht.rank hn hb
 rw[bot_sup_eq] at hr
 exact p.second hI hM hE hs hb hr (hf b hb hs.2.1)
end Atlas71.Multi
end
end
/- AtlasEnlarged71 -/
section
noncomputable section
namespace Atlas71
open Finset MvPolynomial Module
open scoped Pointwise
universe uK
variable{σ ι K L:Type uK} [Field K][Field L][Algebra K L]
variable(E:(Fin 3 ⊕ ι) ≃ σ)
variable{D w D' w':ℕ}{A A':ι→ℕ}{f g:MvPolynomial σ K}
theorem box_incl(hd:D≤D')(hw:w≤w')(ha:∀i,A i≤A' i):
  boxSpace E K D w A≤boxSpace E K D' w' A':=by
 intro p h e he
 have h₁:=((mem_restrictSupport_iff K).mp h) he
 exact⟨le_trans h₁.1 hd,le_trans h₁.2.1 hw,fun i=>le_trans (h₁.2.2 i) (ha i)⟩
theorem box_mul(hf:f∈boxSpace E K D w A)(hg:g∈boxSpace E K D' w' A'):
  f*g∈boxSpace E K (D+D') (w+w') (fun i=>A i+A' i):=by
 have h:=Submodule.mul_mem_mul hf hg
 unfold boxSpace at *
 rw[←restrictSupport_add] at h
 apply(mem_restrictSupport_iff K).mpr
 intro e he
 obtain⟨a,⟨h₀,h₁,h₂⟩,b,⟨k₀,k₁,k₂⟩,rfl⟩:=Set.mem_add.mp ((mem_restrictSupport_iff K).mp h he)
 simp only[box,Set.mem_ofPred_eq,Finsupp.add_apply]
 exact⟨by omega,by omega,fun i=>add_le_add (h₂ i) (k₂ i)⟩
theorem box_one:(1:MvPolynomial σ K)∈boxSpace E K D w A:=by
 simp[boxSpace,mem_restrictSupport_iff,box]
theorem box_X(ha:∀i,0<A i)(hd:1≤D)(hw:2≤w)(j:σ):
  («X» j : MvPolynomial σ K) ∈ boxSpace E K D w A := by
 classical
 apply(monomial_mem_restrictSupport K).mpr
 left
 obtain⟨i,rfl⟩:=E.surjective j
 cases i with
 | inl i=>
  fin_cases i<;>simp[box,xSlot,seedSlot]<;>omega
 | inr i=>
  simp[box,xSlot,seedSlot,Finsupp.single_apply]
  intro k
  split<;>first | exact ha _ | omega
theorem box_enlarge{V:Submodule K (MvPolynomial σ K)}(hv:V≤boxSpace E K D w A)
  (hd:D+3≤D')(hw:w+3≤w')(ha:∀i,A i+1≤A' i):
  enlarge V≤boxSpace E K D' w' A':=by
 apply enlarge_le
 intro f hf e he
 have hb:(monomial e 1:MvPolynomial σ K)∈boxSpace E K 3 3 (fun _=>1):=by
  have h0:=he (xSlot E 0)
  have h1:=he (xSlot E 1)
  have h2:=he (xSlot E 2)
  exact(monomial_mem_restrictSupport K).mpr (.inl ⟨by omega,by omega,fun _=>he _⟩)
 exact box_incl E hd hw ha (box_mul E (hv hf) hb)
variable[Fintype σ][Fintype ι][Infinite K]{φ:MvPolynomial σ K →ₐ[K] L}
variable{V:Submodule K (MvPolynomial σ K)}
abbrev ambient(φ:MvPolynomial σ K →ₐ[K] L) (A:ι→ℕ):=
 (boxSpace E K 88024 28896 (fun i=>A i+1)).map φ.toLinearMap
structure Geometry(φ:MvPolynomial σ K →ₐ[K] L) (A:ι→ℕ)
  (V:Submodule K (MvPolynomial σ K)) where
 c:L
 nc:c≠0
 p:Profile (ambient E φ A) (scaled φ (enlarge V) c) (Fintype.card σ)
 rank:∀m,finrank K V*m^Fintype.card σ≤Rk (scaled φ (enlarge V) c) m
 volume:p.d 0=(Fintype.card σ).factorial*(14448^2*73576*∏i,(A i+1))
def geometry (ord : MonomialOrder σ) (mod : RationalModel φ) (hv : V ≤ boxSpace E K 88021 28892 A)
    (hn : V ≠ ⊥) : Geometry E φ A V := by
  let M := boxSpace E K 88024 28896 (fun i => A i + 1)
  have hM : Module.Finite K M := finite_boxSpace E K (m:=14448) (by decide : 2*14448 ≤ 88024) _
  have hV : Module.Finite K V := Submodule.finiteDimensional_of_le
    (hv.trans (box_incl E (by decide : 88021 ≤ 88024) (by decide : 28892 ≤ 28896)
      (A':=fun i => A i + 1) (fun i => Nat.le_succ _)))
  have hv' : enlarge V ≤ M := box_enlarge E hv Dp Dp (fun i => le_rfl)
  have law := box_law E mod.injective (fun i => A i+1) (by simp)
    (by decide : 2*14448 ≤ 88024) Dp
  have hp := polynomial_profile ord mod M V (box_one E)
    (box_X E (fun i => Nat.succ_pos (A i)) Dp Dp) hn hv' law.growth
  let c := hp.choose
  let p := hp.choose_spec.choose
  have hd := hp.choose_spec.choose_spec
  refine ⟨c,hd.1,p,hd.2.1,?_⟩
  exact Int.ofNat_inj.mp (Coeff.unique p.left law.lead)
theorem diff_mul_scalar(f:ℕ→ℤ)(a:ℤ)(d m:ℕ):
  (diff^[d+1] fun i:ℕ=>((i:ℤ)*a)*f i) m =
   ((m:ℤ)*a)*(diff^[d+1] f m)+(d+1:ℤ)*a*(diff^[d] f (m+1)):=by
 induction d generalizing m with
 | zero=>
  simp only[Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
  ring
 | succ d ih=>
  rw[Function.iterate_succ_apply',diff,ih,ih]
  simp only[Function.iterate_succ_apply',diff,Nat.cast_succ]
  ring
theorem general_monomial(a n:ℕ):
  Coeff (fun m=>(a:ℤ)*m^n) n ((n.factorial*a:ℕ):ℤ):=by
 induction n with
 | zero=>exact⟨0,by simp⟩
 | succ n ih=>
  obtain⟨k,hk⟩:=ih
  refine⟨k,?_⟩
  intro q hq
  rw[show(fun m:ℕ=>(a:ℤ)*m^(n+1)) =
   fun m:ℕ=>(m:ℤ)*1*((a:ℤ)*m^n) from funext fun m=>by ring,
   diff_mul_scalar,Function.iterate_succ_apply',diff,hk _ (by omega),hk q hq,Nat.factorial_succ]
  push_cast
  ring
variable{E}
omit [Infinite K]
theorem Geometry.bound(G:Geometry E φ A V):
  6*(finrank K V:ℚ)/(92151602049024*∏i,((A i:ℚ)+1))≤G.p.val (Fintype.card σ):=by
 have h:=G.p.rank_bound (general_monomial (finrank K V) _)
  (fun q=>by unfold term;exact_mod_cast G.rank q)
 rw[G.volume] at h
 push_cast at h
 have hp:0<((Fintype.card σ).factorial:ℚ):=by exact_mod_cast Nat.factorial_pos _
 rw[mul_div_mul_left _ _ (ne_of_gt hp)] at h
 exact le_trans (le_of_eq (by field_simp;ring)) h
theorem Geometry.bound_drop(G:Geometry E φ A V){b r:ℕ}
  (hr:r≤b*finrank K V)(hb:0<b):
  6*(r:ℚ)/((b:ℚ)*92151602049024*∏i,((A i:ℚ)+1))≤G.p.val (Fintype.card σ):=by
 refine le_trans ?_ G.bound
 rw[mul_assoc,div_mul_eq_div_div]
 have hq:(r:ℚ)≤(b:ℚ)*finrank K V:=by exact_mod_cast hr
 apply div_le_div_of_nonneg_right _ (by positivity)
 apply(div_le_iff₀ (by positivity:0<(b:ℚ))).mpr
 linarith only[hq]
end Atlas71
end
end
section
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
/- AtlasForms71 -/
section
variable{σ ι K:Type*} [Field K]
local notation "R" => MvPolynomial σ K
variable{M N:Submodule K (MvPolynomial σ K)}{f g:MvPolynomial σ K}
variable{w:(σ →₀ ℕ)→ℕ}
lemma sup_weight_mul_field{F σ:Type*} [Field F](φ:(σ →₀ ℕ)→ℕ)
  (hφ:∀a b,φ (a+b)=φ a+φ b){f g:MvPolynomial σ F}(hf:f≠0)(hg:g≠0):
  (f*g).support.sup φ=f.support.sup φ+g.support.sup φ:=by
 classical
 refine le_antisymm ?_ ?_
 · refine Finset.sup_le fun m hm=> ?_
   obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
   rw[hφ]
   exact Nat.add_le_add (Finset.le_sup (f:=φ) ha) (Finset.le_sup (f:=φ) hb)
 · let Mf:=f.support.sup φ
   let Mg:=g.support.sup φ
   let fTop:MvPolynomial σ F:= ∑a∈f.support.filter (fun a=>φ a=Mf),MvPolynomial.monomial a (f.coeff a)
   let gTop:MvPolynomial σ F:= ∑b∈g.support.filter (fun b=>φ b=Mg),MvPolynomial.monomial b (g.coeff b)
   have hfTop_c:∀a,fTop.coeff a=if φ a=Mf then f.coeff a else 0:=fun a=>by
    dsimp only[fTop];rw[MvPolynomial.coeff_sum];simp_rw [MvPolynomial.coeff_monomial]
    rw[Finset.sum_ite_eq']
    simp only[Finset.mem_filter]
    by_cases h1:φ a=Mf
    · rw[ite_eq_left h1]
      by_cases ha:a∈f.support
      · rw[ite_eq_left ⟨ha,h1⟩]
      · rw[ite_eq_right (fun h=>ha h.1),MvPolynomial.notMem_support_iff.mp ha]
    · rw[ite_eq_right h1,ite_eq_right (fun h=>h1 h.2)]
   have hgTop_c:∀b,gTop.coeff b=if φ b=Mg then g.coeff b else 0:=fun b=>by
    dsimp only[gTop];rw[MvPolynomial.coeff_sum];simp_rw [MvPolynomial.coeff_monomial]
    rw[Finset.sum_ite_eq']
    simp only[Finset.mem_filter]
    by_cases h1:φ b=Mg
    · rw[ite_eq_left h1]
      by_cases hb:b∈g.support
      · rw[ite_eq_left ⟨hb,h1⟩]
      · rw[ite_eq_right (fun h=>hb h.1),MvPolynomial.notMem_support_iff.mp hb]
    · rw[ite_eq_right h1,ite_eq_right (fun h=>h1 h.2)]
   have hfTop_ne:fTop≠0:=by
    obtain⟨a0,ha0,hmax⟩:=Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hf) φ
    intro h0
    have hc:=congrArg (fun p:MvPolynomial σ F=>p.coeff a0) h0
    rw[hfTop_c,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,
     ite_eq_left (by dsimp only[Mf];rw[←Finset.sup'_eq_sup (MvPolynomial.support_nonempty.mpr hf)];exact hmax.symm)] at hc
    exact MvPolynomial.mem_support_iff.mp ha0 hc
   have hgTop_ne:gTop≠0:=by
    obtain⟨b0,hb0,hmax⟩:=Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hg) φ
    intro h0
    have hc:=congrArg (fun p:MvPolynomial σ F=>p.coeff b0) h0
    rw[hgTop_c,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,
     ite_eq_left (by dsimp only[Mg];rw[←Finset.sup'_eq_sup (MvPolynomial.support_nonempty.mpr hg)];exact hmax.symm)] at hc
    exact MvPolynomial.mem_support_iff.mp hb0 hc
   obtain⟨m,hm⟩:=MvPolynomial.support_nonempty.mpr (mul_ne_zero hfTop_ne hgTop_ne)
   obtain⟨a1,ha1,b1,hb1,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul fTop gTop hm)
   have hfa1:φ a1=Mf:=by
    by_contra hne;have:=MvPolynomial.mem_support_iff.mp ha1;rw[hfTop_c,ite_eq_right hne] at this;exact this rfl
   have hgb1:φ b1=Mg:=by
    by_contra hne;have:=MvPolynomial.mem_support_iff.mp hb1;rw[hgTop_c,ite_eq_right hne] at this;exact this rfl
   have hcoeff_eq:(f*g).coeff (a1+b1)=(fTop*gTop).coeff (a1+b1):=by
    rw[MvPolynomial.coeff_mul,MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy=> ?_
    rw[hfTop_c,hgTop_c]
    by_cases ha:xy.1∈f.support
    · by_cases hb:xy.2∈g.support
      · have hleA:φ xy.1≤Mf:=Finset.le_sup (f:=φ) ha
        have hleB:φ xy.2≤Mg:=Finset.le_sup (f:=φ) hb
        have hsum:φ xy.1+φ xy.2=Mf+Mg:=by
         rw[←hφ,Finset.mem_antidiagonal.mp hxy,hφ,hfa1,hgb1]
        rw[ite_eq_left (by omega),ite_eq_left (by omega)]
      · rw[MvPolynomial.notMem_support_iff.mp hb];split_ifs<;>simp
    · rw[MvPolynomial.notMem_support_iff.mp ha];split_ifs<;>simp
   have hm_fg:a1+b1∈(f*g).support:=by
    rw[MvPolynomial.mem_support_iff,hcoeff_eq];exact MvPolynomial.mem_support_iff.mp hm
   calc Mf+Mg=φ (a1+b1):=by rw[hφ,hfa1,hgb1]
    _≤(f*g).support.sup φ:=Finset.le_sup (f:=φ) hm_fg
def wt(w:(σ →₀ ℕ)→ℕ)(f:MvPolynomial σ K):=f.support.sup w
theorem wt_pow(hw:∀a b,w (a+b)=w a+w b)(hf:f≠0)(n:ℕ):
  wt w (f^n)=n*wt w f:=by
 induction n with
 | zero=>
  have h0:w 0=0:=by have:=hw 0 0;rw[add_zero] at this;omega
  simp[wt,h0]
 | succ n ih=>
  rw[pow_succ,Nat.succ_mul,←ih]
  exact sup_weight_mul_field w hw (pow_ne_zero _ hf) hf
theorem wt_max(M:Submodule K R)[Module.Finite K M](w:(σ →₀ ℕ)→ℕ):
  ∃f∈M, ∀g∈M,wt w g≤wt w f:=by
 obtain⟨s,hs⟩:=(Module.Finite.iff_fg.mp (inferInstance:Module.Finite K M))
 by_cases h:s.Nonempty
 · obtain⟨f,hf,hm⟩:=s.exists_mem_eq_sup h (wt w)
   refine⟨f,hs ▸ Submodule.subset_span hf,?_⟩
   have he:M≤restrictSupport K {x | w x≤wt w f}:=by
    rw[←hs]
    apply Submodule.span_le.mpr
    intro g hg
    apply(mem_restrictSupport_iff K).mpr
    intro e he
    exact(le_sup (f:=w) he).trans (show wt w g≤wt w f from hm ▸ le_sup hg)
   exact fun g hg=>Finset.sup_le fun e he'=>(mem_restrictSupport_iff K).mp (he hg) he'
 · rw[not_nonempty_iff_eq_empty.mp h] at hs
   simp at hs
   simp[←hs]
theorem general_wt(M:Submodule K R)[Module.Finite K M](w:(σ →₀ ℕ)→ℕ):
  General K (fun f:M=> ∀g∈M,wt w g≤wt w f.val):=by
 obtain⟨f,hf,hm⟩:=wt_max M w
 by_cases h0:wt w f=0
 · exact⟨∅,Set.finite_empty,by simp,fun x _ g hg=>(hm g hg).trans (by rw[h0];omega)⟩
 let U:=(restrictSupport K {e | w e<wt w f}).comap M.subtype
 have hu:U≠ ⊤ := by
  intro hh
  have he:f∈restrictSupport K {e | w e<wt w f}:=show(⟨f,hf⟩:M)∈U by simp[hh]
  obtain⟨d,hd,hd'⟩:=f.support.exists_mem_eq_sup
   (support_nonempty.mpr (fun h=>h0 (by simp[h,wt]))) w
  exact(ne_of_lt (show w d<f.support.sup w from (mem_restrictSupport_iff K).mp he hd)) hd'.symm
 apply(General.avoid U hu).imp
 intro x hx g hg
 by_contra! he
 apply hx
 exact(mem_restrictSupport_iff K).mpr (fun e h=>(le_sup (f:=w) h).trans_lt (he.trans_le (hm g hg)))
theorem General.finite{W:Type*} [AddCommGroup W][Module K W]
  {p:W→ι→ Prop} [Finite ι](h:∀i,General K (fun x=>p x i)):
  General K (fun x=> ∀i,p x i):=by
 let:=Fintype.ofFinite ι
 suffices ∀s:Finset ι,General K (fun x=> ∀i∈s,p x i) by
  simpa using this univ
 intro s
 induction s using Finset.induction_on with
 | empty=>exact⟨∅,Set.finite_empty,by simp,by simp⟩
 | @insert i s hi ih=>
  apply((h i).and ih).imp
  intro x hx j hj
  rcases Finset.mem_insert.mp hj with rfl|hj
  · exact hx.1
  · exact hx.2 j hj
theorem general_nz(h:M≠ ⊥):General K (fun x:M=>x.val≠0):=by
 have hh:(⊥ : Submodule K M)≠ ⊤ := by
  obtain⟨f,hf,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot h
  intro he
  have hh:(⟨f,hf⟩:M)∈(⊥ : Submodule K M):=by rw[he];trivial
  exact hn (congrArg Subtype.val (show(⟨f,hf⟩:M)=0 from hh))
 exact(General.avoid _ hh).imp fun x hx hm=>hx (show x=0 from Subtype.ext hm)
end
/- AtlasRanges71 -/
section
universe uK
variable{σ ι K:Type uK} [Field K][Fintype σ]
local notation "R" => MvPolynomial σ K
variable{M N:Submodule K (MvPolynomial σ K)}{f g:MvPolynomial σ K}
variable(E:(Fin 3 ⊕ ι) ≃ σ){D w m:ℕ}{A:ι→ℕ}
def jetF(a:σ →₀ ℕ):=a (xSlot E 0)+a (xSlot E 1)+a (xSlot E 2)
def idxF(a:σ →₀ ℕ):=a (xSlot E 1)+2*a (xSlot E 2)
def seedF(i:ι)(a:σ →₀ ℕ):=a (seedSlot E i)
theorem jetF_add(x y:σ →₀ ℕ):jetF E (x+y)=jetF E x+jetF E y:=by
 simp only[jetF,Finsupp.add_apply];omega
theorem idxF_add(x y:σ →₀ ℕ):idxF E (x+y)=idxF E x+idxF E y:=by
 simp only[idxF,Finsupp.add_apply];omega
theorem seedF_add(i:ι)(x y:σ →₀ ℕ):seedF E i (x+y)=seedF E i x+seedF E i y:=rfl
theorem box_mem:f∈boxSpace E K D w A↔wt (jetF E) f≤D∧wt (idxF E) f≤w ∧
  ∀i,wt (seedF E i) f≤A i:=by
 rw[boxSpace,mem_restrictSupport_iff]
 exact⟨fun h=>⟨Finset.sup_le fun x hx=>(h hx).1,Finset.sup_le fun x hx=>(h hx).2.1,
  fun i=>Finset.sup_le fun x hx=>(h hx).2.2 i⟩,
  fun h x hx=>⟨(le_sup (f:=jetF E) hx).trans h.1,(le_sup (f:=idxF E) hx).trans h.2.1,
   fun i=>(le_sup (f:=seedF E i) hx).trans (h.2.2 i)⟩⟩
theorem box_good [Fintype ι] (K : Type uK) [Field K] (D w : ℕ) (A : ι → ℕ) :
    Good (boxSpace E K D w A) := by
  have := finite_boxSpace E K (by omega : 2*w ≤ D+2*w) A
  exact ⟨box_one E,Submodule.finiteDimensional_of_le
    (box_incl E (by omega : D ≤ D+2*w) (by omega : w ≤ 2*w) (fun i => le_refl (A i)))⟩
theorem box_pow(h:f∈(boxSpace E K D w A)^m):
  f∈boxSpace E K (m*D) (m*w) (fun i=>m*A i):=by
 induction m generalizing f with
 | zero=>
  rw[pow_zero] at h
  exact Submodule.one_le.mpr (box_one E) h
 | succ m ih=>
  rw[pow_succ] at h
  simp only[Nat.succ_mul]
  exact(Submodule.mul_le (M:=(boxSpace E K D w A)^m) (N:=boxSpace E K D w A)).mpr
   (fun _ hx _ hy=>box_mul E (ih hx) hy) h
theorem box_power_eq(hd:2*m≤D)(A:ι→ℕ)(q:ℕ):
  (boxSpace E K D (2*m) A)^q=boxSpace E K (q*D) (q*(2*m)) (fun i=>q*A i):=by
 rw[boxSpace,←restrictSupport_nsmul,box_powers E hd,boxSpace,mul_left_comm q 2]
def envelope(f:MvPolynomial σ K):Submodule K R:=
 boxSpace E K (wt (jetF E) f) (wt (idxF E) f) (fun i=>wt (seedF E i) f)
theorem envelope_good[Fintype ι](f:MvPolynomial σ K):Good (envelope E f):=box_good _ _ _ _ _
theorem envelope_self(f:MvPolynomial σ K):f∈envelope E f:=
 (box_mem E).mpr ⟨le_rfl,le_rfl,fun _=>le_rfl⟩
theorem envelope_le(h:f∈boxSpace E K D w A):envelope E f≤boxSpace E K D w A:=
 box_incl E ((box_mem E).mp h).1 ((box_mem E).mp h).2.1 ((box_mem E).mp h).2.2
theorem cell_box{i j:ℕ}{D' w':ℕ}{A':ι→ℕ}
  (h:f∈cell (boxSpace E K D w A) (boxSpace E K D' w' A') i j):
  f∈boxSpace E K (i*D+j*D') (i*w+j*w') (fun a=>i*A a+j*A' a):=
 (Submodule.mul_le (M:=(boxSpace E K D w A)^i) (N:=(boxSpace E K D' w' A')^j)).mpr
  (fun _ hx _ hy=>box_mul E (box_pow E hx) (box_pow E hy)) h
theorem box_sharp(hd:2*m≤D)(A:ι→ℕ)(hf:f≠0):
  Sharp (boxSpace E K D (2*m) A) (envelope E f) f:=by
 refine⟨envelope_self E _,hf,?_⟩
 intro i j x hx
 by_cases h0:x=0
 · rw[h0];exact Submodule.zero_mem _
 obtain⟨h₀,h₁,h₂⟩:=(box_mem E).mp (cell_box E hx)
 rw[box_power_eq E hd,box_mem E]
 rw[wt,sup_weight_mul_field _ (jetF_add E) (pow_ne_zero _ hf) h0] at h₀
 rw[wt,sup_weight_mul_field _ (idxF_add E) (pow_ne_zero _ hf) h0] at h₁
 have ht:=wt_pow (jetF_add E) hf j
 have hu:=wt_pow (idxF_add E) hf j
 refine⟨?_,?_,fun a=> ?_⟩
 · unfold wt at *;omega
 · unfold wt at *;omega
 · specialize h₂ a
   rw[wt,sup_weight_mul_field _ (seedF_add E a) (pow_ne_zero _ hf) h0] at h₂
   have hv:=wt_pow (seedF_add E a) hf j
   unfold wt at *;omega
end
/- AtlasEnvelope71 -/
section
universe uK
variable{σ ι K:Type uK} [Field K][Fintype σ]
local notation "R" => MvPolynomial σ K
variable{M N:Submodule K (MvPolynomial σ K)}{f g:MvPolynomial σ K}
variable(E:(Fin 3 ⊕ ι) ≃ σ){D w m:ℕ}{A:ι→ℕ}
def Attains(M:Submodule K R)(f:R):Prop:=
 f≠0∧M≤envelope E f
theorem general_attain[Finite ι][Module.Finite K M](h:M≠ ⊥):
  General K (fun x:M=>Attains E M x.val):=by
 have hs:General K (fun x:M=> ∀i, ∀g∈M,wt (seedF E i) g≤wt (seedF E i) x.val):=
  General.finite (fun i=>general_wt M (seedF E i))
 apply((general_nz h).and ((general_wt M (jetF E)).and ((general_wt M (idxF E)).and hs))).imp
 rintro x ⟨hx,hj,hw,hs⟩
 refine⟨hx,fun y hy=> ?_⟩
 exact(box_mem E).mpr ⟨hj y hy,hw y hy,fun i=>hs i y hy⟩
theorem Attains.eq{E:(Fin 3 ⊕ ι) ≃ σ}(h:Attains E M f)(hf:f∈M)
  (h':Attains E M g)(hg:g∈M):envelope E f=envelope E g:=
 le_antisymm (envelope_le E (h'.2 hf)) (envelope_le E (h.2 hg))
theorem uniform_sharp[Finite ι][Module.Finite K M](h:M≠ ⊥)
  (hd:2*m≤D)(A:ι→ℕ)(hf:Attains E M f)(hm:f∈M):
  General K (fun x:M=>Sharp (boxSpace E K D (2*m) A) (envelope E f) x.val):=by
 apply(general_attain E h).imp
 intro x hx
 rw[hf.eq hm hx x.property]
 exact box_sharp E hd _ hx.1
theorem envelope_mul_le(hf:f≠0)(hg:g≠0):
  envelope E f*envelope E g≤envelope E (f*g):=by
 have eq:envelope E (f*g)=boxSpace E K
   (wt (jetF E) f+wt (jetF E) g) (wt (idxF E) f+wt (idxF E) g)
   (fun i=>wt (seedF E i) f+wt (seedF E i) g):=by
  unfold envelope wt
  simp_rw [sup_weight_mul_field _ (jetF_add E) hf hg,
   sup_weight_mul_field _ (idxF_add E) hf hg,sup_weight_mul_field _ (seedF_add E _) hf hg]
 rw[eq]
 exact Submodule.mul_le.mpr (fun _ hx _ hy=>box_mul E hx hy)
theorem envelope_dvd(h:f∣g)(hg:g≠0):envelope E f≤envelope E g:=by
 obtain⟨q,rfl⟩:=h
 obtain⟨h₁,h₂⟩:=mul_ne_zero_iff.mp hg
 exact(le_prod (box_one E (D:=wt (jetF E) q) (w:=wt (idxF E) q)
  (A:=fun i=>wt (seedF E i) q))).trans (envelope_mul_le E h₁ h₂)
theorem divide_box(hf:f≠0)(h:f*g∈boxSpace E K D w A):
  g∈boxSpace E K D w A:=by
 by_cases h0:g=0
 · rw[h0];exact Submodule.zero_mem _
 exact envelope_le E h (envelope_dvd E (dvd_mul_left g f) (mul_ne_zero hf h0) (envelope_self E g))
end
section
variable{σ ι K:Type*} [Field K]
local notation "R" => MvPolynomial σ K
variable{M N:Submodule K (MvPolynomial σ K)}{f g:MvPolynomial σ K}
variable{w:(σ →₀ ℕ)→ℕ}
/- AtlasContent71 -/
section
def Primitive(M:Submodule K R):Prop:=
 ∀p:R,Prime p→ ∃f∈M, ¬p∣f
def discount(M:Submodule K R)(f:R):Submodule K R:=
 M.comap (LinearMap.mulLeft K f)
theorem prime_deg(hp:Prime f):0<f.totalDegree:=by
 by_contra! he
 have h:=totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero he)
 have hn:constantCoeff f≠0:=by
  intro hf
  change f.coeff 0=0 at hf
  rw[hf,map_zero] at h
  exact hp.ne_zero h
 exact hp.not_isUnit (h.symm ▸ (isUnit_iff_ne_zero.mpr hn).map (C:K →+* R))
theorem split_content(h:M≠ ⊥):
  ∃c:R,c≠0∧(∀f∈M,c∣f)∧Primitive (discount M c):=by
 obtain⟨f,hf,h0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot h
 suffices ∀u:R,u≠0→(∀p∈M,u∣p)→ ∀v:R,f=u*v →
   ∃c:R,c≠0∧(∀p∈M,c∣p)∧Primitive (discount M c) from
  this _ one_ne_zero (fun p _=>one_dvd p) _ (one_mul f).symm
 intro u hu hd v he
 generalize hk:v.totalDegree=k
 induction k using Nat.strong_induction_on generalizing u v with
 | ind k ih=>
  by_cases ht:Primitive (discount M u)
  · exact⟨u,hu,hd,ht⟩
  unfold Primitive at ht
  push Not at ht
  obtain⟨p,hp,ht⟩:=ht
  have hh:v∈discount M u:=show u*v∈M from he ▸ hf
  obtain⟨q,rfl⟩:=ht v hh
  have hq:q≠0:=by intro h;rw[h,mul_zero,mul_zero] at he;exact h0 he
  rw[totalDegree_mul_of_isDomain hp.ne_zero hq] at hk
  refine ih q.totalDegree (by have:=prime_deg hp;omega)
   (u*p) (mul_ne_zero hu hp.ne_zero) ?_ q (by rw[mul_assoc];exact he) rfl
  intro g hg
  obtain⟨a,rfl⟩:=hd g hg
  obtain⟨b,rfl⟩:=ht a hg
  exact⟨b,(mul_assoc _ _ _).symm⟩
theorem Primitive.div(h:Primitive M)(hf:f≠0)(hh:∀y∈M,f∣y*g):f∣g:=by
 induction f using UniqueFactorizationMonoid.induction_on_prime generalizing g with
 | h₁=>exact(hf rfl).elim
 | h₂ u hu=>exact hu.dvd
 | h₃ a p ha hp ih=>
  obtain⟨y,hy,hn⟩:=h p hp
  obtain⟨x,rfl⟩:=(hp.dvd_or_dvd ((dvd_mul_right p a).trans (hh y hy))).resolve_left hn
  suffices a∣x from mul_dvd_mul_left p this
  apply ih ha
  intro z hz
  have hc:=hh z hz
  rw[mul_left_comm z p] at hc
  exact(mul_dvd_mul_iff_left hp.ne_zero).mp hc
theorem Primitive.free[Infinite K][Finite σ](h:Primitive M)(hf:f≠0):
  ∃z∈M,NZ (Ideal.span {f}) z:=by
 have ht:General K (fun x:M=>NZ (Ideal.span {f}) x.val):=by
  apply general_sub M.subtype (Ideal.span {f})
  intro m hm
  apply Ideal.mem_span_singleton.mpr
  exact h.div hf (fun x hx=>Ideal.mem_span_singleton.mp (hm ⟨x,hx⟩))
 obtain⟨z,hz⟩:=ht.choose
 exact⟨z.val,z.property,hz⟩
end
/- AtlasCancel71 -/
section
def multiple(c:R)(V:Submodule K R):=V.map (LinearMap.mulLeft K c)
theorem multiple_mul(f g:R)(A B:Submodule K R):
  multiple f A*multiple g B=multiple (f*g) (A*B):=by
 apply le_antisymm
 · apply Submodule.mul_le.mpr
   rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
   exact⟨x*y,Submodule.mul_mem_mul hx hy,mul_mul_mul_comm f g x y⟩
 · rintro _ ⟨x,hx,rfl⟩
   apply Submodule.mul_induction_on (C:=fun x=>f*g*x∈multiple f A*multiple g B) hx
   · intro u hu v hv
     rw[mul_mul_mul_comm]
     exact Submodule.mul_mem_mul (show f*u∈multiple f A from ⟨u,hu,rfl⟩)
      (show g*v∈multiple g B from ⟨v,hv,rfl⟩)
   · intro u v hu hv
     rw[mul_add];exact Submodule.add_mem _ hu hv
theorem multiple_one(A:Submodule K R):multiple 1 A=A:=by simp[multiple]
theorem multiple_pow(f:R)(A:Submodule K R)(j:ℕ):
  (multiple f A)^j=multiple (f^j) (A^j):=by
 induction j with
 | zero=>simp only[pow_zero,multiple_one]
 | succ j ih=>rw[pow_succ,ih,multiple_mul,pow_succ,pow_succ]
theorem multiple_discount(M:Submodule K R)(h:∀g∈M,f∣g):
  multiple f (discount M f)=M:=by
 refine le_antisymm ?_ ?_
 · rintro _ ⟨x,hx,rfl⟩;exact hx
 · intro x hx
   obtain⟨u,rfl⟩:=h x hx
   exact⟨u,hx,rfl⟩
theorem discount_ne(h:M≠ ⊥)(hd:∀g∈M,f∣g):discount M f≠ ⊥ := by
 intro ht
 have he:=multiple_discount M hd
 rw[ht,multiple,Submodule.map_bot] at he
 exact h he.symm
theorem col_bot(M:Submodule K R)[Module.Finite K M]:col ⊥ M=finrank K M:=by
 rw[col_eq,Submodule.restrictScalars_bot,inf_bot_eq];simp
theorem ranks_multiple[Module.Finite K M][Module.Finite K N](hf:f≠0):
  ranks M (multiple f N) ⊥ = ranks M N ⊥ := by
 have:Module.Finite K (multiple f N):=by unfold multiple;infer_instance
 funext i j
 rw[ranks,ranks,col_bot,col_bot,cell,multiple_pow,←multiple_one (M^i),multiple_mul,one_mul]
 have hinj:Function.Injective (LinearMap.mulLeft K (f^j)):=
  fun _ _ h=>mul_left_cancel₀ (pow_ne_zero _ hf) h
 rw[multiple,(Submodule.equivMapOfInjective _ hinj _).symm.finrank_eq,cell]
theorem Motion.discounted{d:ℕ→ℕ}{n:ℕ}(hm:Motion M N ⊥ n d)
  [Module.Finite K M][Module.Finite K (discount N f)](hf:f≠0)(hd:∀g∈N,f∣g):
  Motion M (discount N f) ⊥ n d:=by
 unfold Motion
 rw[←ranks_multiple hf,multiple_discount N hd]
 exact hm
end
end
/- AtlasSeparated71 -/
section
universe uK
variable{σ ι K:Type uK} [Field K][Fintype σ]
local notation "R" => MvPolynomial σ K
variable{M N:Submodule K (MvPolynomial σ K)}{f g:MvPolynomial σ K}
variable(E:(Fin 3 ⊕ ι) ≃ σ){D w m:ℕ}{A:ι→ℕ}
variable[Fintype ι][Infinite K]{n:ℕ}{d:ℕ→ℕ}
def price(B:Submodule K R)(n:ℕ)(f:R):=
 mixed (⊥ : Ideal R) (envelope E f :: List.replicate n B)
theorem price_add(B:Submodule K R)(hB:Good B)
  (hd:dim (⊥ : Ideal R)≤n+1)(hf:f≠0)(hg:g≠0):
  price E B n f+price E B n g≤price E B n (f*g):=by
 have h₁:=envelope_good E f
 have h₂:=envelope_good E g
 have h:=ProperList.replicate hB n
 have ht:dim (⊥ : Ideal R)≤(List.replicate n B).length+1:=by simpa using hd
 unfold price
 rw[←mixed_mul h ht h₁ h₂]
 exact mixed_mono h ht (h₁.mul h₂) (envelope_good E _) (envelope_mul_le E hf hg)
theorem price_nonneg(hB:Good M)(hd:dim (⊥ : Ideal R)≤n+1)(f:R):
  0≤price E M n f:=
 mixed_nonneg ((ProperList.replicate hB n).cons (envelope_good E _)) (by simpa using hd)
theorem separated(hd:2*m≤D)
  (p:Stage (boxSpace E K D (2*m) A) M ⊥ (n+2) d)
  (hM:M≠ ⊥)(hinc:M≤boxSpace E K D (2*m) A)
  (hI:IndexTwo (boxSpace E K D (2*m) A) n):
  ∃c:R,c≠0∧(∀g∈M,c∣g) ∧
   price E (boxSpace E K D (2*m) A) (n+1) c+(d 1:ℚ)≤d 0 ∧
   ∃S,Removed (discount M c) n S ∧
    (d 0:ℚ)*(fee (boxSpace E K D (2*m) A) S+(d 2:ℚ))≤(d 1:ℚ)^2:=by
 obtain⟨c,hc,hdiv,hpr⟩:=split_content hM
 let B:=boxSpace E K D (2*m) A
 let N:=discount M c
 have hN:N≠ ⊥ := discount_ne hM hdiv
 have hsub:N≤B:=fun _ hx=>divide_box E hc (hinc hx)
 have:=p.good.2
 have:Module.Finite K N:=Submodule.finiteDimensional_of_le hsub
 have q:Stage B N ⊥ (n+2) d:=
  Stage.initial p.good p.ample hN p.dim_le (p.motion.discounted hc hdiv) p.positive
 obtain⟨⟨f,hf⟩,ht,hz,hu⟩:=((general_attain E hN).and
  (general_filtered q.ample q.good q.free)).choose
 have hfree:=hpr.free ht.1
 have hstep:=hu.rank hz hf
 rw[bot_sup_eq] at hstep
 have hcap:=box_sharp E hd A ht.1
 refine⟨c,hc,hdiv,?_,q.second hI (envelope_good E _) ht.2 hcap hf hstep hfree⟩
 have hb:=hz.cut_dim q.dim_le
 rw[bot_sup_eq] at hb
 obtain⟨htd,hval⟩:=(q.advance hfree hb hstep).dim_deg
 have he:price E B (n+1) f=(d 1:ℚ):=by
  rw[deg,htd,mixed] at hval
  rw[price,mixed,hcap.symbol q.ample q.good (envelope_good E _) q.dim_le]
  exact hval
 change price E B (n+1) c+(d 1:ℚ)≤_
 rw[←he]
 refine(price_add E B q.good q.dim_le hc ht.1).trans ?_
 obtain⟨h0,hm⟩:=q.dim_deg
 rw[deg,h0,List.replicate_succ] at hm
 exact(mixed_mono (ProperList.replicate q.good (n+1)) (by simpa using q.dim_le)
  (envelope_good E _) q.good (envelope_le E (hinc (show c*f∈M from hf)))).trans_eq hm
end
/- AtlasPrepared71 -/
section
universe uK
variable{σ ι K:Type uK} [Field K][Fintype σ]
local notation "R" => MvPolynomial σ K
variable{M N:Submodule K (MvPolynomial σ K)}{f g:MvPolynomial σ K}
variable(E:(Fin 3 ⊕ ι) ≃ σ){D w m:ℕ}{A:ι→ℕ}
variable[Fintype ι][Infinite K]{L:Type uK} [Field L][Algebra K L]
variable{φ:MvPolynomial σ K →ₐ[K] L}{n:ℕ}
abbrev paddedBox(K:Type uK) [Field K] (A:ι→ℕ):=
 boxSpace E K 88024 28896 (fun i=>A i+1)
theorem padded_good(K:Type uK)[Field K](A:ι→ℕ):Good (paddedBox E K A):=
 box_good E K _ _ _
theorem padded_coords(K:Type uK)[Field K](A:ι→ℕ)(i:σ):
  («X» i : MvPolynomial σ K) ∈ paddedBox E K A :=
 box_X E (fun j=>Nat.succ_pos (A j)) Dp Dp i
theorem padded_ample(K:Type uK)[Field K](A:ι→ℕ):Ample (paddedBox E K A):=
 ample_coords (box_one E) (padded_coords E _ _)
omit [Infinite K] [Fintype ι] in
theorem dim_zero_ideal(K σ:Type*)[Field K][Fintype σ]:
  dim (⊥ : Ideal (MvPolynomial σ K))=Fintype.card σ:=by
 rw[dim,natDegree_affineHilbertPolynomial_bot,Nat.card_eq_fintype_card]
theorem prepared(mod:RationalModel φ)(hv:M≤boxSpace E K 88021 28892 A)
  (G:Geometry E φ A M)(hn:Fintype.card σ=n):
  Stage (paddedBox E K A) (enlarge M) ⊥ n G.p.d:=by
 subst n
 have hD:=padded_good E K A
 have he:enlarge M≤paddedBox E K A:=
  box_enlarge E hv Dp Dp (fun i=>le_rfl)
 have:=hD.2
 have:Module.Finite K (enlarge M):=Submodule.finiteDimensional_of_le he
 have hn:enlarge M≠ ⊥ := by
  intro hh
  have hz:=G.p.sys.oneB
  simp[scaled,hh] at hz
 exact Stage.initial hD (padded_ample E K A) hn (dim_zero_ideal K σ).le
  (scaled_motion (A:=paddedBox E K A) mod G.nc G.p) G.p.pos
theorem prepared_index(mod:RationalModel φ)(G:Geometry E φ A M)
  (hn:Fintype.card σ=n+2):IndexTwo (paddedBox E K A) n:=by
 intro B hB
 apply mixed_index_any mod (padded_good E _ _) hB (padded_coords E K A)
 · rw[←hn];exact G.p.sys.growth
 · rw[dim_zero_ideal,hn]
end
end Atlas71.Multi
end
end
section
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
section
open Finset Module MvPolynomial
open scoped Classical Pointwise
section
variable{K E L ι σ:Type*} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι]
variable{A B:Submodule K L}{d e:G ι}
/- AtlasCube71 -/
section
def cubeSet(d:G ι):={x:ι →₀ ℕ | ∀i,x i≤d i}
def cube(K:Type*)[Field K](d:G ι):=restrictSupport K (cubeSet d)
def cubeEquiv(d:G ι):cubeSet d ≃ (∀i,Fin (d i+1)) where
 toFun:=fun x i=>⟨x.val i,Nat.lt_succ_iff.mpr (x.property i)⟩
 invFun:=fun f=>⟨Finsupp.equivFunOnFinite.symm (fun i=>(f i).val),
  fun i=>Nat.le_of_lt_succ (f i).isLt⟩
 left_inv:=fun x=>Subtype.ext (by ext;rfl)
 right_inv:=fun f=>by ext;rfl
theorem cube_rank(K:Type*)[Field K](d:G ι):
  finrank K (cube K d)= ∏i,(d i+1):=by
 let:=Fintype.ofEquiv _ (cubeEquiv d).symm
 rw[cube,finrank_eq_card_basis (basisRestrictSupport K _),Fintype.card_congr (cubeEquiv d)]
 simp[Fintype.card_pi]
theorem cube_good(K:Type*)[Field K](d:G ι):Good (cube K d):=by
 let:=Fintype.ofEquiv _ (cubeEquiv d).symm
 exact⟨by simp[cube,mem_restrictSupport_iff,cubeSet],Module.Finite.of_basis (basisRestrictSupport K _)⟩
theorem cube_add(K:Type*)[Field K](d e:G ι):
  cube K (d+e)=cube K d*cube K e:=by
 have he:cubeSet (d+e)=cubeSet d+cubeSet e:=by
  ext x
  constructor
  · intro hx
    let y:=Finsupp.equivFunOnFinite.symm (fun i=>min (x i) (d i))
    have h:y≤x:=fun i=>min_le_left _ _
    refine Set.mem_add.mpr ⟨y,fun i=>min_le_right _ _,x-y,?_,add_tsub_cancel_of_le h⟩
    intro i
    have hi:x i≤d i+e i:=hx i
    change x i-min (x i) (d i)≤e i
    omega
  · intro hx
    obtain⟨u,hu,v,hv,rfl⟩:=Set.mem_add.mp hx
    exact fun i=>add_le_add (hu i) (hv i)
 rw[cube,he,restrictSupport_add];rfl
theorem cube_zero(K ι:Type*)[Field K][Fintype ι]:cube K (0:G ι)=1:=by
 have he:cubeSet (0:G ι)=0:=by
  ext x
  exact⟨fun h=>Finsupp.ext fun i=>Nat.eq_zero_of_le_zero (h i),by rintro rfl i;exact le_rfl⟩
 rw[cube,he]
 simp
def cubeDirs(K:Type*)[Field K](i:ι):=cube K (unitAt i)
theorem cube_piece(K:Type*)[Field K](d:G ι):
  piece (cubeDirs K) d=cube K d:=by
 have hh (s:Finset ι):
   piece (cubeDirs K) (∑i∈s,d i•unitAt i)=cube K (∑i∈s,d i•unitAt i):=by
  induction s using Finset.induction_on with
  | empty=>rw[sum_empty,piece_zero,cube_zero]
  | @insert i s hi ih=>
   rw[sum_insert hi,piece_add,cube_add,ih]
   congr 1
   generalize d i=a
   induction a with
   | zero=>rw[zero_smul,piece_zero,cube_zero]
   | succ a ih=>rw[succ_nsmul,piece_add,cube_add,ih,piece_unit];rfl
 simpa only[unit_sum] using hh univ
omit [Fintype ι] in
theorem cube_exhaust(f:MvPolynomial ι K):∃d:G ι,f∈cube K d:=by
 refine⟨fun i=>f.support.sup (fun a=>a i),?_⟩
 exact(mem_restrictSupport_iff K).mpr fun a ha i=>le_sup (f:=fun e=>e i) ha
theorem cube_unit(K:Type*)[Field K](i:ι):
  cubeDirs K i=Submodule.span K ({1,MvPolynomial.X i}:Set (MvPolynomial ι K)):=by
 apply le_antisymm
 · intro f hf
   rw[as_sum f]
   apply Submodule.sum_mem
   intro a ha
   have h:∀j,a j≤unitAt i j:=(mem_restrictSupport_iff K).mp hf ha
   have he:a=0∨a=Finsupp.single i 1:=by
    have h₀ (j:ι) (hne:j≠i):a j=0:=
     Nat.eq_zero_of_le_zero (by simpa[unitAt,hne] using h j)
    have hi:a i≤1:=by simpa[unitAt] using h i
    rcases Nat.eq_zero_or_pos (a i) with hz|hp
    · left;ext j
      by_cases hj:j=i
      · simp[hj,hz]
      · simp[h₀ j hj]
    · right;ext j
      by_cases hj:j=i
      · simp[hj];omega
      · simp[h₀ j hj,Ne.symm hj]
   have hs:monomial a (1:K)∈({1,MvPolynomial.X i}:Set (MvPolynomial ι K)):=by
    rcases he with rfl|rfl
    · simp
    · exact Set.mem_insert_of_mem _ rfl
   simpa only[MvPolynomial.smul_monomial,smul_eq_mul,mul_one] using
    Submodule.smul_mem _ (f.coeff a) (Submodule.subset_span hs)
 · refine Submodule.span_le.mpr ?_
   rintro f (rfl|h)
   · exact(cube_good K _).1
   · obtain rfl:f=MvPolynomial.X i:=h
     refine(monomial_mem_restrictSupport K).mpr (.inl ?_)
     intro j
     by_cases hj:j=i
     · simp[hj,unitAt]
     · simp[unitAt,hj]
end
/- AtlasTensor71 -/
section
variable{κ γ:Type*} [Fintype κ][Fintype γ]
theorem map_piece{R S:Type*} [CommRing R][CommRing S][Algebra K R][Algebra K S]
  (V:ι→ Submodule K R)(f:R →ₐ[K] S)(d:G ι):
  (piece V d).map f.toLinearMap=piece (fun i=>(V i).map f.toLinearMap) d:=by
 suffices ∀t:Finset ι,(∏i∈t,V i^d i:Submodule K R).map f.toLinearMap =
   ∏i∈t,((V i).map f.toLinearMap)^d i from this univ
 intro t
 induction t using Finset.induction_on with
 | empty=>rw[prod_empty,prod_empty,Submodule.map_one]
 | @insert i t hi ih=>rw[prod_insert hi,prod_insert hi,Submodule.map_mul,Submodule.map_pow,ih]
theorem tensor_indep{x:κ→E}{y:γ→ L}
  (hx:LinearIndependent K x)(hy:LinearIndependent E y):
  LinearIndependent K (fun a:γ×κ=>algebraMap E L (x a.2)*y a.1):=by
 rw[Fintype.linearIndependent_iff]
 intro f h a
 let g:=fun i=> ∑j,f (i,j)•x j
 have hg: ∑i,g i•y i=0:=by
  rw[Fintype.sum_prod_type] at h
  simp only[g,Algebra.smul_def,map_sum,Finset.sum_mul] at h ⊢
  simpa only[IsScalarTower.algebraMap_apply K E L,map_mul,mul_assoc] using h
 have hg':=Fintype.linearIndependent_iff.mp hy g hg a.1
 exact Fintype.linearIndependent_iff.mp hx (fun j=>f (a.1,j)) hg' a.2
omit [Fintype κ] in
theorem basis_span(A:Submodule K L)(v:Module.Basis κ K A):
  Submodule.span K (Set.range (fun i=>(v i).val))=A:=by
 have h:=congrArg (Submodule.map A.subtype) v.span_eq
 rw[Submodule.map_span,←Set.range_comp,Submodule.map_subtype_top] at h
 exact h
theorem tensor_rank(M:Submodule K E)[Module.Finite K M]
  {y:γ→ L}(hy:LinearIndependent E y):
  finrank K (M.map (IsScalarTower.toAlgHom K E L).toLinearMap*Submodule.span K (Set.range y):
   Submodule K L)=Fintype.card γ*finrank K M:=by
 let v:=Module.finBasis K M
 let x:=fun i=>(v i).val
 have hx:LinearIndependent K x:=v.linearIndependent.map' M.subtype
  (LinearMap.ker_eq_bot.mpr M.injective_subtype)
 have hs:=finrank_span_eq_card (tensor_indep hx hy)
 rw[Fintype.card_prod,Fintype.card_fin] at hs
 have he:Set.range (fun a:γ×Fin (finrank K M)=>
   algebraMap E L (x a.2)*y a.1) =
   (IsScalarTower.toAlgHom K E L).toLinearMap '' Set.range x*Set.range y:=by
  ext z
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact Set.mem_mul.mpr ⟨_,⟨x j,⟨j,rfl⟩,rfl⟩,_,⟨i,rfl⟩,rfl⟩
  · intro hz
    obtain⟨_,⟨_,⟨j,rfl⟩,rfl⟩,_,⟨i,rfl⟩,rfl⟩:=Set.mem_mul.mp hz
    exact⟨(i,j),rfl⟩
 rw[he,←Submodule.span_mul_span,←Submodule.map_span,show Submodule.span K (Set.range x)=M
  from basis_span M v] at hs
 exact hs
end
end
section
variable{K E L ι σ:Type} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι]
variable{A B:Submodule K L}{d e:G ι}
/- AtlasFractions71 -/
section
variable{V:ι→ Submodule K L}{θ:MvPolynomial ι K →ₐ[K] E}{x y:L}
def castTo(θ:MvPolynomial ι K →ₐ[K] E)(L:Type)[Field L][Algebra K L]
  [Algebra E L][IsScalarTower K E L]:=(IsScalarTower.toAlgHom K E L).comp θ
def seed(θ:MvPolynomial ι K →ₐ[K] E)(L:Type)[Field L][Algebra K L]
  [Algebra E L][IsScalarTower K E L](i:ι):=
 (cubeDirs K i).map (castTo θ L).toLinearMap
theorem seed_good(θ:MvPolynomial ι K →ₐ[K] E)(i:ι):Good (seed θ L i):=by
 have:=(cube_good K (unitAt i)).2
 exact⟨⟨1,(cube_good K (unitAt i)).1,map_one (castTo θ L)⟩,by unfold seed cubeDirs;infer_instance⟩
theorem seed_piece(θ:MvPolynomial ι K →ₐ[K] E)(d:G ι):
  piece (seed θ L) d=(cube K d).map (castTo θ L).toLinearMap:=by
 rw[←cube_piece,map_piece];rfl
theorem seed_mem(θ:MvPolynomial ι K →ₐ[K] E)(f:MvPolynomial ι K):
  ∃d:G ι,algebraMap E L (θ f)∈piece (seed θ L) d:=by
 obtain⟨d,hd⟩:=cube_exhaust f
 rw[show algebraMap E L (θ f)=castTo θ L f from rfl]
 exact⟨d,by rw[seed_piece];exact Submodule.mem_map_of_mem hd⟩
def Clears(V:ι→ Submodule K L)(B:Submodule K L)(x:L):=
 ∃d, ∃a∈piece V d,a≠0∧a*x∈sheet V B d
theorem Clears.base(h:x∈B):Clears V B x:=by
 refine⟨0,1,?_,one_ne_zero,?_⟩
 · rw[piece_zero];exact Submodule.one_le.mp le_rfl
 · rwa[sheet,piece_zero,one_mul,one_mul]
theorem Clears.add(hx:Clears V B x)(hy:Clears V B y):Clears V B (x+y):=by
 obtain⟨d,a,ha,ha0,hax⟩:=hx
 obtain⟨e,b,hb,hb0,hby⟩:=hy
 refine⟨d+e,a*b,cell_mul ha hb,mul_ne_zero ha0 hb0,?_⟩
 rw[mul_add,mul_assoc,mul_assoc,mul_left_comm a b x]
 exact Submodule.add_mem _ (add_comm e d ▸ sheet_mul hb hax) (sheet_mul ha hby)
theorem Clears.smul(hm:RationalModel θ)(hx:Clears (seed θ L) B x)
  (r:E):Clears (seed θ L) B (r•x):=by
 obtain⟨d,c,hc,hc0,hcx⟩:=hx
 obtain⟨a,b,hb,rfl⟩:=hm.generate r
 obtain⟨u,hu⟩:=seed_mem (L:=L) θ a
 obtain⟨v,hv⟩:=seed_mem (L:=L) θ b
 have h0:algebraMap E L (θ b)≠0:=(map_ne_zero_iff _ (algebraMap E L).injective).mpr hb
 have ht:=fun i=>(seed_good (L:=L) θ i).1
 refine⟨(u⊔v)+d,_,cell_mul (piece_mono ht (le_sup_right:v≤u⊔v) hv) hc,
  mul_ne_zero h0 hc0,?_⟩
 rw[Algebra.smul_def,map_div₀,mul_mul_mul_comm,mul_div_cancel₀ _ h0]
 exact sheet_mul (piece_mono ht (le_sup_left:u≤u⊔v) hu) hcx
theorem clear_mem (hm : RationalModel θ) (hx : x ∈ «over» E B) :
  Clears (seed θ L) B x:=by
 induction hx using Submodule.span_induction with
 | mem y hy=>exact Clears.base hy
 | zero=>exact Clears.base (B.zero_mem)
 | add _ _ _ _ h₁ h₂=>exact h₁.add h₂
 | smul r _ _ h=>exact h.smul hm r
theorem clear_set(s:Set L)(hs:s.Finite)(h:∀x∈s,Clears V B x):
  ∃d, ∃a∈piece V d,a≠0∧ ∀x∈s,a*x∈sheet V B d:=by
 induction s,hs using Set.Finite.induction_on with
 | empty=>exact⟨0,1,by rw[piece_zero];exact Submodule.one_le.mp le_rfl,one_ne_zero,by simp⟩
 | @insert x s _ _ ih=>
  obtain⟨d,a,ha,ha0,hax⟩:=h x (by simp)
  obtain⟨e,b,hb,hb0,hby⟩:=ih (fun y hy=>h _ (Set.mem_insert_of_mem _ hy))
  refine⟨d+e,a*b,cell_mul ha hb,mul_ne_zero ha0 hb0,?_⟩
  intro y hy
  rcases Set.mem_insert_iff.mp hy with rfl|hh
  · rw[mul_comm a b,mul_assoc,add_comm d]
    exact sheet_mul hb hax
  · rw[mul_assoc]
    exact sheet_mul ha (hby y hh)
theorem clear_over (hm : RationalModel θ) [Module.Finite K A] (h : «over» E A ≤ «over» E B) :
  ∃e, ∃c:L,c≠0∧ ∀x∈A,c*x∈sheet (seed θ L) B e:=by
 obtain⟨s,hs,eq⟩:=Submodule.fg_def.mp (Submodule.FG.of_finite (N:=A))
 obtain⟨e,c,_,hc,hh⟩:=clear_set s hs (fun x hx=>
  clear_mem hm (h (over_mem E (show x∈A from eq ▸ Submodule.subset_span hx))))
 have hi:A≤(sheet (seed θ L) B e).comap (LinearMap.mulLeft K c):=by
  rw[←eq]
  exact Submodule.span_le.mpr (fun _ hx=>hh _ hx)
 exact⟨e,c,hc,fun _ hx=>hi hx⟩
end
/- AtlasSeedDegree71 -/
section
variable{V:ι→ Submodule K L}{θ:MvPolynomial ι K →ₐ[K] E}
def size(V:ι→ Submodule K L)(A:Submodule K L)(d:G ι):ℤ:=
 finrank K (sheet V A d)
omit [Fintype ι] in
theorem steps_shift(l:List ι)(f:G ι→ℤ)(e d:G ι):
  steps l (fun x=>f (x+e)) d=steps l f (d+e):=by
 induction l generalizing f with
 | nil=>rfl
 | cons i l ih=>
  rw[steps,steps,show step i (fun x=>f (x+e))=fun x=>step i f (x+e) by
   funext x;rw[step,step,add_right_comm],ih]
theorem size_le[Infinite K] [∀i,Module.Finite K (V i)][Module.Finite K A]
  [Module.Finite K B]{c:L}(hc:c≠0)(hh:∀x∈A,c*x∈sheet V B e)
  (l:List ι):High (fun d=>steps l (size V A) d≤ steps l (size V B) (d+e)):=by
 have hp:=gap_up V (bot_le:(⊥ : Ideal L)≤ ⊤) (g:=c) (by trivial) hh l
 have ht (C:Submodule K L) [Module.Finite K C]:col (⊤ : Ideal L) C=0:=by
  rw[col_eq,Submodule.restrictScalars_top,inf_top_eq,sub_self]
 have h₀ (C:Submodule K L) [Module.Finite K C]:col (⊥ : Ideal L) C=finrank K C:=by
  rw[col_eq,Submodule.restrictScalars_bot,inf_bot_eq];simp
 have he:(fun d=>col (⊥ : Ideal L) (sheet V (sheet V B e) d))=fun d=>size V B (d+e):=by
  funext d
  rw[h₀,size,sheet,sheet,sheet,piece_add,mul_assoc]
 have hq:(fun d=>col (⊥ : Ideal L) (sheet V A d))=size V A:=
  funext fun d=>h₀ _
 simp only[ht,sub_zero,(NZ.bot hc).colon,steps_sub,sub_nonneg] at hp
 rw[he,hq] at hp
 simpa only[steps_shift] using hp
def counts(s:Finset ι)(n:ℕ)(d:G ι):ℤ:=n * ∏i∈s,((d i:ℤ)+1)
omit [Fintype ι] in
theorem counts_step(i:ι)(s:Finset ι)(hi:i∉s)(n:ℕ):
  step i (counts (insert i s) n)=counts s n:=by
 funext d
 simp only[step,counts,prod_insert hi,Pi.add_apply]
 have he:(∏j∈s,((↑(d j+unitAt i j):ℤ)+1))= ∏j∈s,((d j:ℤ)+1):=by
  exact prod_congr rfl (fun j hj=>by simp[unitAt,show j≠i by rintro rfl;contradiction])
 rw[he]
 simp[unitAt]
 ring
theorem counts_full(l:List ι)(hl:l.Nodup)(n:ℕ)(d:G ι):
  steps l (counts l.toFinset n) d=n:=by
 induction l with
 | nil=>simp[steps,counts]
 | cons i l ih=>
  rw[List.toFinset_cons,steps,counts_step i l.toFinset (by simpa using (List.nodup_cons.mp hl).1)]
  exact ih (List.nodup_cons.mp hl).2
theorem free_size(hm:RationalModel θ){γ:Type} [Fintype γ]{y:γ→ L}
  (hy:LinearIndependent E y):
  size (seed θ L) (Submodule.span K (Set.range y))=counts univ (Fintype.card γ):=by
 funext d
 have h:=(cube_good K d).2
 let M:=(cube K d).map θ.toLinearMap
 have he:piece (seed θ L) d=M.map (IsScalarTower.toAlgHom K E L).toLinearMap:=by
  rw[seed_piece]
  unfold M
  rw[←Submodule.map_comp]
  rfl
 have hh:finrank K M= ∏i,(d i+1):=
  (Submodule.equivMapOfInjective θ.toLinearMap hm.injective _).symm.finrank_eq.trans (cube_rank K d)
 have:Module.Finite K M:=by unfold M;infer_instance
 rw[size,sheet,he,tensor_rank M hy,hh,counts]
 push_cast
 rfl
def enumeration(ι:Type)[Fintype ι]:=(Finset.univ:Finset ι).toList
theorem scalar_size[Infinite K](hm:RationalModel θ)(A:Submodule K L)[Module.Finite K A]:
  High (fun d => steps (enumeration ι) (size (seed θ L) A) d = finrank E («over» E A)) := by
 let b := Module.finBasis E («over» E A)
 let y:=fun i=>(b i).val
 let U:=Submodule.span K (Set.range y)
 have hU:Module.Finite K U:=Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
 have hs : «over» E U = «over» E A := by
  unfold U
  rw [«over»,Submodule.span_span_of_tower]
  exact basis_span («over» E A) b
 have hy:LinearIndependent E y:=b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr
  («over» E A).injective_subtype)
 have ht (d : G ι) : steps (enumeration ι) (size (seed θ L) U) d = finrank E («over» E A) := by
  unfold U
  rw[free_size hm hy,Fintype.card_fin]
  simpa [enumeration] using counts_full (enumeration ι) (Finset.nodup_toList _) (finrank E («over» E A)) d
 have:∀i,Module.Finite K (seed θ L i):=fun i=>(seed_good _ i).2
 obtain⟨e,c,hc,h⟩:=clear_over hm hs.le
 obtain⟨g,x,hx,r⟩:=clear_over hm hs.ge
 obtain⟨a,ha⟩:=size_le hc h (enumeration ι)
 obtain⟨j,hj⟩:=size_le hx r (enumeration ι)
 refine⟨(a+e)⊔j,?_⟩
 intro d hd
 obtain⟨h₁,h₂⟩:=sup_le_iff.mp hd
 have hh:a≤d-e:=fun i=>Nat.le_sub_of_add_le (h₁ i)
 have he:e≤d:=fun i=>(Nat.le_add_left _ _).trans (h₁ i)
 have h₀:steps (enumeration ι) (size (seed θ L) U) (d-e) ≤
   steps (enumeration ι) (size (seed θ L) A) (d-e+e):=ha (d-e) hh
 rw[ht,show d-e+e=d from funext fun i=>Nat.sub_add_cancel (he i)] at h₀
 exact le_antisymm ((hj _ h₂).trans_eq (ht (d+g))) h₀
end
end
end
/- AtlasChange71 -/
section
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
variable{K E L ι σ τ R S:Type} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι][CommRing R][CommRing S][Algebra K R]
 [Algebra E S][Algebra K S][IsScalarTower K E S]
variable{A B:Submodule K R}{V:ι→ Submodule K R}
def liftSystem(E:Type)[Field E][Algebra K E][Algebra E S][IsScalarTower K E S]
  (π:R →ₐ[K] S)(A:Submodule K R):=
 Submodule.span E (A.map π.toLinearMap:Set S)
variable(E)(π:R →ₐ[K] S)
theorem change_mul(A B:Submodule K R):
  liftSystem E π (A*B)=liftSystem E π A*liftSystem E π B:=by
 unfold liftSystem
 rw[Submodule.map_mul]
 conv_rhs=>rw[Submodule.span_mul_span,←Submodule.span_span_of_tower K E,
  ←Submodule.span_mul_span,Submodule.span_eq,Submodule.span_eq]
theorem change_one:liftSystem E π 1=1:=by
 unfold liftSystem
 rw[Submodule.map_one,Submodule.one_eq_span,Submodule.span_span_of_tower,Submodule.one_eq_span]
theorem change_pow(A:Submodule K R)(n:ℕ):
  liftSystem E π (A^n)=liftSystem E π A^n:=by
 induction n with
 | zero=>rw[pow_zero,pow_zero,change_one]
 | succ n ih=>rw[pow_succ,change_mul,ih,pow_succ]
theorem change_piece(V:ι→ Submodule K R)(d:G ι):
  liftSystem E π (piece V d)=piece (fun i=>liftSystem E π (V i)) d:=by
 suffices ∀t:Finset ι,liftSystem E π (∏i∈t,V i^d i) =
   ∏i∈t,(liftSystem E π (V i))^d i from this univ
 intro t
 induction t using Finset.induction_on with
 | empty=>rw[prod_empty,prod_empty,change_one]
 | @insert i t hi ih=>rw[prod_insert hi,prod_insert hi,change_mul,change_pow,ih]
theorem change_mem{x:R}(hx:x∈A):π x∈liftSystem E π A:=
 Submodule.subset_span (show π x∈A.map π.toLinearMap from Submodule.mem_map_of_mem hx)
instance change_finite [Module.Finite K A]:Module.Finite E (liftSystem E π A):=by
 obtain⟨s,hs,eq⟩:=Submodule.fg_def.mp (Submodule.FG.of_finite (N:=A.map π.toLinearMap))
 unfold liftSystem
 rw[←eq,Submodule.span_span_of_tower]
 exact Module.Finite.iff_fg.mpr (Submodule.fg_span hs)
theorem Good.change_system(h:Good A):Good (liftSystem E π A):=by
 have:=h.2
 exact⟨by simpa only[map_one] using change_mem E π h.1,inferInstance⟩
theorem change_span(s:Set R):
  liftSystem E π (Submodule.span K s)=Submodule.span E (π '' s):=by
 rw[liftSystem,Submodule.map_span,Submodule.span_span_of_tower];rfl
end
end Atlas71.Multi
end
end
end
end
section
/- Products of two-dimensional spaces control many sections in one step. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
namespace Koala29.Sections
section
open Module Submodule Finset
open scoped Classical
variable{K R T ι:Type*} [Field K][CommRing R][IsDomain R][Algebra K R]
variable[CommRing T][Algebra K T]
variable{U V A B:Submodule K R}{s:Finset ι}
private theorem count_image(A:Submodule K R)[Module.Finite K A](f:R →ₗ[K] T):
  finrank K (A.map f)+finrank K (A⊓LinearMap.ker f:Submodule K R)=finrank K A:=by
 have h:=(f.domRestrict A).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,(A.equivSubtypeMap _).finrank_eq] at h
 have he:(LinearMap.ker (f.domRestrict A)).map A.subtype=A⊓LinearMap.ker f:=by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact⟨y.property,hy⟩
  · rintro ⟨h₁,h₂⟩
    exact⟨⟨x,h₁⟩,h₂,rfl⟩
 rwa[he] at h
theorem step[Module.Finite K V](g:R)(φ:R →ₐ[K] T)
  (hne:g≠0)(h:φ g=0)(f:U≤V)(j:∀x∈U,g*x∈V):
  finrank K U+finrank K (U.map φ.toLinearMap)≤finrank K V:=by
 have hu:U.map (LinearMap.mulLeft K g)≤V⊓LinearMap.ker φ.toLinearMap:=by
  rintro _ ⟨x,hx,rfl⟩
  refine⟨j x hx,?_⟩
  change φ (g*x)=0
  rw[map_mul,h,zero_mul]
 have hf:Function.Injective (LinearMap.mulLeft K g):=fun _ _ e=>mul_left_cancel₀ hne e
 have hr:=(U.equivMapOfInjective (LinearMap.mulLeft K g) hf).finrank_eq
 have hm:=Submodule.finrank_mono hu
 have hl:=Submodule.finrank_mono (Submodule.map_mono (f:=φ.toLinearMap) f)
 have hc:=count_image V φ.toLinearMap
 omega
def two(K:Type*)[Field K][Algebra K R](x:R):Submodule K R:=
 1⊔span K {x}
theorem two_fin(x:R):(two K x).FG:=
 (Submodule.fg_of_isUnit isUnit_one).sup (fg_span_singleton x)
theorem product(s:Finset ι)(g:ι→R)(φ:ι→R →ₐ[K] T)
  (hne:∀i∈s,g i≠0)(h:∀i∈s,φ i (g i)=0)
  [Module.Finite K U]:
  let M:=(∏i∈s,two K (g i))*U
  U≤M∧M.FG ∧
   finrank K U + ∑i∈s,finrank K (U.map (φ i).toLinearMap)≤finrank K M:=by
 induction s using Finset.induction_on with
 | empty=>
  dsimp
  rw[one_mul]
  exact⟨le_rfl,FG.of_finite,le_rfl⟩
 | @insert i s hi ih=>
  dsimp
  rw[prod_insert hi,sum_insert hi,mul_assoc]
  let N:=(∏j∈s,two K (g j))*U
  obtain⟨hU,hN,hf⟩:=ih (fun j hj=>hne j (mem_insert_of_mem hj))
   (fun j hj=>h j (mem_insert_of_mem hj))
  have:Module.Finite K N:=Module.Finite.iff_fg.mpr hN
  have hg:(two K (g i)*N).FG:=(two_fin _).mul hN
  have:Module.Finite K ↥(two K (g i)*N):=Module.Finite.iff_fg.mpr hg
  have he:N≤two K (g i)*N:=by
   intro x hx
   have hm:(1:R)∈two K (g i):=Submodule.one_le.mp le_sup_left
   simpa only[one_mul] using Submodule.mul_mem_mul hm hx
  have hin:span K {g i}≤two K (g i):=le_sup_right
  have hp:∀x∈N,g i*x∈two K (g i)*N:=
   fun x hx=>Submodule.mul_mem_mul (hin (mem_span_singleton_self _)) hx
  refine⟨hU.trans he,hg,?_⟩
  rw[add_left_comm,add_comm]
  exact(Nat.add_le_add hf (Submodule.finrank_mono
   (Submodule.map_mono (f:=(φ i).toLinearMap) hU))).trans
    (step (g i) (φ i) (hne i (mem_insert_self ..)) (h i (mem_insert_self ..)) he hp)
end
section
open Module Submodule Finset Atlas71
open scoped Classical
variable{K R T ι:Type*} [Field K][CommRing R][IsDomain R][Algebra K R]
variable[CommRing T][Algebra K T]
variable{U V A B:Submodule K R}{s:Finset ι}
theorem increments(φ:ι→R →ₐ[K] T)(g:ι→R)(m:ℕ)
  (hne:∀i∈s,g i≠0)(h:∀i∈s,φ i (g i)=0)
  [Module.Finite K U]:
  let M:=(∏i∈s,two K (g i))^m*U
  U≤M∧M.FG ∧
   finrank K U+m * ∑i∈s,finrank K (U.map (φ i).toLinearMap)≤finrank K M:=by
 induction m with
 | zero=>
  dsimp
  rw[pow_zero,one_mul,zero_mul,add_zero]
  exact⟨le_rfl,FG.of_finite,le_rfl⟩
 | succ m ih=>
  dsimp
  rw[pow_succ',mul_assoc,Nat.succ_mul,←add_assoc]
  let N:=(∏i∈s,two K (g i))^m*U
  obtain⟨hu,hN,hg⟩:=ih
  have:Module.Finite K N:=Module.Finite.iff_fg.mpr hN
  obtain⟨hl,hf,hr⟩:=product s g φ (U:=N) hne h
  refine⟨hu.trans hl,hf,(Nat.add_le_add hg ?_).trans hr⟩
  exact Finset.sum_le_sum fun i _=>Submodule.finrank_mono
   (Submodule.map_mono (f:=(φ i).toLinearMap) hu)
theorem leading_jump(f:Table)(n D k t:ℕ)
  (hf:∀i j,k≤ i→k≤j→delta 1 n f i j=D):
  Coeff (fun j=>f (k+t) j-f k j) n (t*(D:ℤ)):=by
 have eqn (m j:ℕ):
   diff^[m] (fun j=>f (k+t) j-f k j) j=delta 0 m f (k+t) j-delta 0 m f k j:=by
  induction m generalizing j with
  | zero=>rfl
  | succ m ih=>
   rw[Function.iterate_succ_apply',diff,ih,ih,delta_zero_succ]
   simp only[Atlas71.col]
   omega
 refine⟨k,fun j hj=>(eqn n j).trans ?_⟩
 clear eqn
 induction t with
 | zero=>simp
 | succ t ih=>
  have h:=hf (k+t) j (by omega) hj
  rw[delta_succ,row] at h
  rw[show k+t.succ=k+t+1 by omega,Nat.cast_succ,add_mul,one_mul]
  omega
def series(A B:Submodule K R):Table:=
 fun i j=>finrank K ↥(A^i*B^j)
theorem section_estimate[Module.Finite K A][Module.Finite K B]
  (φ:ι→R →ₐ[K] T)(g:ι→R)(a b n D k:ℕ)
  (hne:∀i∈s,g i≠0)(h:∀i∈s,φ i (g i)=0)
  (hA:(1:R)∈A)(hab:(∏i∈s,two K (g i))^a≤A^b)
  (hF:∀i j,k≤ i→k≤j→delta 1 n (series A B) i j=D)
  (w:ι→ℕ)
  (pad:∀j, ∀i∈s,w i*j^n≤finrank K ((B^j:Submodule K R).map (φ i).toLinearMap)):
  n.factorial*(a * ∑i∈s,w i)≤b*D:=by
 have hh:=leading_jump _ _ _ _ b hF
 have hh':=general_monomial (a * ∑i∈s,w i) n
 suffices hcomp:∀j:ℕ,((a * ∑i∈s,w i:ℕ):ℤ)*j^n ≤
   series A B (k+b) j-series A B k j by
  exact_mod_cast hh'.compare hh ⟨0,fun j _=>hcomp j⟩
 intro j
 let U:=A^k*B^j
 have hA':A.FG:=FG.of_finite
 have hB':B.FG:=FG.of_finite
 have:Module.Finite K U:=Module.Finite.iff_fg.mpr ((hA'.pow k).mul (hB'.pow j))
 have:Module.Finite K ↥(A^(k+b)*B^j):=
  Module.Finite.iff_fg.mpr ((hA'.pow (k+b)).mul (hB'.pow j))
 have ha:(1:R)∈A^k:=by
  simpa only[one_pow] using A.pow_mem_pow hA k
 have he:B^j≤U:=by
  intro x hx
  simpa only[one_mul] using Submodule.mul_mem_mul ha hx
 have hp:(∏i∈s,two K (g i))^a*U≤A^(k+b)*B^j:=by
  rw[Nat.add_comm k,pow_add,mul_assoc]
  exact Submodule.mul_le.mpr fun _ hx _ hy=>Submodule.mul_mem_mul (hab hx) hy
 have hw:(∑i∈s,w i)*j^n≤ ∑i∈s,finrank K (U.map (φ i).toLinearMap):=by
  rw[Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi=>(pad j i hi).trans
   (Submodule.finrank_mono (Submodule.map_mono (f:=(φ i).toLinearMap) he))
 have hv:=(increments φ g a (U:=U) hne h).2.2.trans (Submodule.finrank_mono hp)
 have hq:=(Nat.add_le_add_left (Nat.mul_le_mul_left a hw) (finrank K U)).trans hv
 rw[←Nat.mul_assoc,Nat.add_comm] at hq
 unfold series
 apply le_sub_iff_add_le.mpr
 exact_mod_cast hq
end
section
open Module Finset MvPolynomial Atlas71
open scoped Classical
universe uK
variable{σ τ K L:Type uK}{ι:Type*} [Field K][Field L][Algebra K L]
variable[Fintype τ]
variable{B V:Submodule K (MvPolynomial σ K)}
variable(ord:MonomialOrder τ)(ψ:MvPolynomial τ K →ₐ[K] L)
/-- A coordinate section retains the squarefree padding in all remaining variables. -/
theorem in_section(E:τ ↪ σ)(φ:MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
  (h : ∀ j : τ, φ («X» (E j)) = «X» j) (hv : enlarge V ≤ B) :
  enlarge (V.map φ.toLinearMap)≤B.map φ.toLinearMap:=by
 have hs:φ.comp (rename E)=AlgHom.id _ _:=by
  ext j
  simp[h]
 apply enlarge_le
 rintro _ ⟨p,hp,rfl⟩ e he
 have he' (j:σ):(e.embDomain E) j≤1:=by
  by_cases hj:j∈Set.range E
  · obtain⟨u,rfl⟩:=hj
    rw[Finsupp.embDomain_apply_self];exact he u
  · rw[Finsupp.embDomain_of_notMem_range _ _ _ hj];exact Nat.zero_le _
 refine⟨_,hv (enlarged hp he'),?_⟩
 change φ (p*monomial (e.embDomain E) 1)=φ p*monomial e 1
 rw[map_mul,Finsupp.embDomain_eq_mapDomain,←rename_monomial]
 exact congrArg (fun f=>φ p*f) (DFunLike.congr_fun hs (monomial e 1))
include ord ψ in
theorem padded_sections[Module.Finite K V][Module.Finite K B]
  (hi:Function.Injective ψ)(E:τ ↪ σ)
  (φ:MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
  (h : ∀ j : τ, φ («X» (E j)) = «X» j) (hv : enlarge V ≤ B) (q : ℕ) :
  finrank K (V.map φ.toLinearMap)*q^Fintype.card τ ≤
   finrank K ((B^q:Submodule K (MvPolynomial σ K)).map φ.toLinearMap):=by
 rw[Submodule.map_pow,←map_rank hi]
 refine rank_padding ord hi (one_ne_zero:(1:L)≠0) _ ?_ q
 intro p hp e he
 rw[one_mul]
 exact Submodule.mem_map_of_mem (in_section E φ h hv (enlarged hp he))
include ord ψ in
theorem motion_sections{s:Finset ι}
  {A:Submodule K (MvPolynomial σ K)} [Module.Finite K A][Module.Finite K B]
  [Module.Finite K V]{d:ℕ→ℕ}{a b:ℕ}
  (hi:Function.Injective ψ)(E:ι→τ ↪ σ)
  (φ:ι→MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
  (h : ∀ i ∈ s, ∀ j : τ, φ i («X» (E i j)) = «X» j) (hv : enlarge V ≤ B)
  (g:ι→MvPolynomial σ K)(hne:∀i∈s,g i≠0)
  (hz:∀i∈s,φ i (g i)=0)
  (hA:(1:MvPolynomial σ K)∈A)(hab:(∏i∈s,two K (g i))^a≤A^b)
  (hm:Atlas71.Multi.Motion A B ⊥ (Fintype.card τ+1) d):
  (Fintype.card τ).factorial*(a * ∑i∈s,finrank K (V.map (φ i).toLinearMap)) ≤
   b*d (Fintype.card τ):=by
 obtain⟨k,hk⟩:=hm 1 (Fintype.card τ) (Nat.add_comm ..)
 have he:Atlas71.Multi.ranks A B ⊥ = series A B:=by
  funext i j
  rw[Atlas71.Multi.ranks,Atlas71.Multi.col_bot]
  rfl
 rw[he] at hk
 exact section_estimate φ g a b _ _ k hne hz hA hab hk _
  (fun j i h'=>padded_sections ord ψ hi (E i) (φ i) (h i h') hv j)
end
end Koala29.Sections
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasScalar71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
section
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
variable{K E L ι σ τ R S:Type} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι][CommRing R][CommRing S][Algebra K R]
 [Algebra E S][Algebra K S][IsScalarTower K E S]
variable{A B:Submodule K R}{V:ι→ Submodule K R}
section
variable(E)(π:R →ₐ[K] S)
theorem col_ker(ψ:R →ₐ[K] L)(A:Submodule K R)[Module.Finite K A]:
  col (RingHom.ker ψ) A=finrank K (A.map ψ.toLinearMap):=by
 have he:LinearMap.ker ψ.toLinearMap=(RingHom.ker ψ).restrictScalars K:=by
  ext x;rfl
 have hi:=image_rank A ψ.toLinearMap
 rw[he] at hi
 rw[col_eq];omega
theorem push_span(δ:S →ₐ[E] L)(A:Submodule K R):
  (liftSystem E π A).map δ.toLinearMap =
   «over» E (A.map (((δ.restrictScalars K).comp π).toLinearMap)) := by
 rw [liftSystem,Submodule.map_span,«over»]
 congr 1
 ext x
 constructor
 · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩;exact⟨a,ha,rfl⟩
 · rintro ⟨a,ha,rfl⟩;exact⟨π a,⟨a,ha,rfl⟩,rfl⟩
def varied(K:Type)[Field K]{R:Type} [CommRing R][Algebra K R](x:R):=
 Submodule.span K ({1,x}:Set R)
theorem varied_good(x:R):Good (varied K x):=by
 exact⟨Submodule.subset_span (by simp),Module.Finite.iff_fg.mpr (Submodule.fg_span (by simp))⟩
variable{θ:MvPolynomial ι K →ₐ[K] E}{z:ι→R}
theorem varied_map(ψ:R →ₐ[K] L)
  (h:∀i,ψ (z i)=algebraMap E L (θ (MvPolynomial.X i)))(i:ι):
  (varied K (z i)).map ψ.toLinearMap=seed θ L i:=by
 rw[varied,seed,cube_unit,Submodule.map_span,Submodule.map_span]
 simp only[Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one,h]
 rfl
theorem seed_col[Infinite K](hm:RationalModel θ)(ψ:R →ₐ[K] L)
  (h:∀i,ψ (z i)=algebraMap E L (θ (MvPolynomial.X i)))
  (A:Submodule K R)[Module.Finite K A]:
  High (fun d=>moves ((enumeration ι).map (fun i=>varied K (z i))) (col (RingHom.ker ψ))
    (sheet (fun i=>varied K (z i)) A d) =
   finrank E («over» E (A.map ψ.toLinearMap))) := by
 let V:=fun i=>varied K (z i)
 have:∀i,Module.Finite K (V i):=fun i=>(varied_good (K:=K) (z i)).2
 have he:(fun d=>col (RingHom.ker ψ) (sheet V A d)) =
   size (seed θ L) (A.map ψ.toLinearMap):=by
  funext d
  rw[col_ker ψ,size,sheet,sheet,Submodule.map_mul,map_piece]
  have hv:(fun i=>(V i).map ψ.toLinearMap)=seed θ L:=funext (varied_map E ψ h)
  rw[hv]
 have hh:=scalar_size hm (A.map ψ.toLinearMap)
 rw[←he,moves_steps] at hh
 exact hh
end
/- AtlasEval71 -/
section
variable{θ:MvPolynomial ι K →ₐ[K] E}{z:ι→R}
def directions(K:Type)[Field K]{ι R:Type} [Fintype ι][CommRing R][Algebra K R]
  (z:ι→R):=(enumeration ι).map (fun i=>varied K (z i))
theorem directions_proper(z:ι→R):ProperList (directions K z):=by
 intro D hD
 obtain⟨i,_,rfl⟩:=List.mem_map.mp hD
 exact varied_good _
theorem directions_length(z:ι→R):
  (directions K z).length=Fintype.card ι:=by
 simp[directions,enumeration]
variable[Infinite K] (E)(π:R →ₐ[K] S)(δ:S →ₐ[E] L)
theorem projection_eval(hm:RationalModel θ)
  (hz:∀i,π (z i)=algebraMap E S (θ (MvPolynomial.X i)))
  (l:List (Submodule K R))(hl:ProperList l)
  (A:Submodule K R)[Module.Finite K A]:
  High (fun d=>moves (directions K z ++ l) (col (RingHom.ker ((δ.restrictScalars K).comp π)))
   (sheet (fun i=>varied K (z i)) A d) =
   moves (l.map (liftSystem E π)) (col (RingHom.ker δ)) (liftSystem E π A)):=by
 induction l generalizing A with
 | nil=>
  have hh:∀i,((δ.restrictScalars K).comp π) (z i) =
    algebraMap E L (θ (MvPolynomial.X i)):=by
   intro i;change δ (π (z i))=_;rw[hz,AlgHom.commutes]
  simp only[List.append_nil,List.map_nil,moves]
  rw[col_ker δ,push_span]
  exact seed_col E hm _ hh A
 | cons B l ih=>
  have hB:=hl B (List.mem_cons_self ..)
  have:=hB.2
  have:Module.Finite K (A*B):=
   Module.Finite.iff_fg.mpr ((Submodule.FG.of_finite (N:=A)).mul Submodule.FG.of_finite)
  have hl':ProperList l:=fun _ h=>hl _ (List.mem_cons_of_mem B h)
  apply((ih hl' (A*B)).both (ih hl' A)).mp
  intro d h
  rw[moves_append,moves_cons,List.map_cons,moves_cons,
   show sheet (fun i=>varied K (z i)) A d*B =
   sheet (fun i=>varied K (z i)) (A*B) d from mul_assoc _ _ _,←change_mul,
   ←moves_append,h.1,h.2]
variable{κ:Type} [Fintype κ]
theorem piece_direct(U:κ→ Submodule K R)(V:ι→ Submodule K R)(a:G κ)(b:G ι):
  piece (Sum.elim U V) (Sum.elim a b)=sheet V (piece U a) b:=by
 rw[piece,Fintype.prod_sum_type,sheet,piece,piece,mul_comm]
 rfl
theorem Valid.join{U:κ→ Submodule K R}(hu:Valid U)
  (hv:∀i,Good (V i)):Valid (Sum.elim U V):=by
 refine⟨by rintro (i|i);exact hu.1 _;exact hv _,hu.2.inc ?_⟩
 have he:(fun _:κ ⊕ ι=>(1:ℕ))=Sum.elim (fun _=>1) (fun _=>1):=by
  funext x;cases x<;>rfl
 rw[product,product,he,piece_direct,sheet,mul_comm]
 exact le_prod (product_unit (fun i=>(hv i).1))
end
end
section
open Finset Module MvPolynomial Koala73.Geometry
open scoped Classical
variable{K E L ι σ τ:Type} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι][Finite σ][Finite τ]
/- AtlasProjection71 -/
section
local notation "R" => MvPolynomial σ K
local notation "S" => MvPolynomial τ E
variable{A B:Submodule K (MvPolynomial σ K)}
variable{l:List (Submodule K (MvPolynomial σ K))}
variable{θ:MvPolynomial ι K →ₐ[K] E}{z:ι→MvPolynomial σ K}
variable{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ E}
variable{I:Ideal (MvPolynomial σ K)}{J:Ideal (MvPolynomial τ E)}
theorem canon_change (hl : ProperList l) (h : ∀ i, ∃ j, π («X» j) = «X» i) :
  Valid (fun i=>liftSystem E π (canon l i)):=by
 have h₀:=fun i=>((canon_valid hl).1 i).change_system E π
 have h₁:=fun i=>(h₀ i).1
 refine⟨h₀,ample_coords (product_unit h₁) (fun i=>product_le h₁ none ?_)⟩
 obtain⟨j,hj⟩:=h i
 rw[←hj]
 exact change_mem E π (show «X» j ∈ restrictTotalDegree σ K 1 by simp [mem_restrictTotalDegree])
variable[Infinite K]
theorem projection_kernel(hm:RationalModel θ)(δ:S →ₐ[E] L)
  (hz : ∀ i, π (z i) = algebraMap E S (θ («X» i))) (h : ∀ i, ∃ j, π («X» j) = «X» i)
  (hl:ProperList l)(hd:dim (RingHom.ker ((δ.restrictScalars K).comp π)) ≤
    (directions K z ++ l).length)
  (he:dim (RingHom.ker δ)≤l.length):
  symbol (RingHom.ker ((δ.restrictScalars K).comp π)) (directions K z ++ l) =
   symbol (RingHom.ker δ) (l.map (liftSystem E π)):=by
 have:Infinite E:=Infinite.of_injective _ (algebraMap K E).injective
 let U:=canon l
 let W:=fun i=>varied K (z i)
 have hu:=canon_valid hl
 have hv:=hu.join (V:=W) (fun i=>varied_good _)
 have h₁:∀A∈directions K z ++ l, ∃i,Sum.elim U W i=A:=by
  intro A hA
  rcases List.mem_append.mp hA with hA|hA
  · obtain⟨i,_,rfl⟩:=List.mem_map.mp hA
    exact⟨.inr i,rfl⟩
  · obtain⟨i,hi⟩:=canon_mem hA
    exact⟨.inl i,hi⟩
 have h₂:∀B∈l.map (liftSystem E π), ∃i,liftSystem E π (U i)=B:=by
  intro B hB
  obtain⟨A,hA,rfl⟩:=List.mem_map.mp hB
  obtain⟨i,hi⟩:=canon_mem hA
  exact⟨i,congrArg (liftSystem E π) hi⟩
 obtain⟨k,hk⟩:=High.uniform (symbol_fixed hv h₁ hd)
 obtain⟨r,hr⟩:=High.uniform (symbol_fixed (canon_change hl h) h₂
  (I:=RingHom.ker δ) (by simpa using he))
 let d:G (Option (Fin l.length)):=fun _=>k+r
 have hD:Good (piece U d):=by
  have:∀i,Module.Finite K (U i):=fun i=>(hu.1 i).2
  exact⟨piece_contains (fun i=>(hu.1 i).1) _,finite_piece _ _⟩
 have:=hD.2
 obtain⟨s,hs⟩:=(projection_eval E π δ hm hz l hl (piece U d)).uniform
 let e:G ι:=fun _=>k+s
 have h₃:=hk (Sum.elim d e) (by
  rintro (i|i)
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _)
 have h₄:=hr d (fun _=>Nat.le_add_left _ _)
 have h₅:=hs e (fun _=>Nat.le_add_left _ _)
 rw[piece_direct] at h₃
 rw[change_piece] at h₅
 exact h₃.symm.trans (h₅.trans h₄)
end
/- AtlasTranscendence71 -/
section
local notation "RkPoly" => MvPolynomial σ K
local notation "S" => MvPolynomial τ E
variable{A B:Submodule K (MvPolynomial σ K)}
variable{l:List (Submodule K (MvPolynomial σ K))}
variable{θ:MvPolynomial ι K →ₐ[K] E}{z:ι→MvPolynomial σ K}
variable{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ E}
variable{I:Ideal (MvPolynomial σ K)}{J:Ideal (MvPolynomial τ E)}
open Algebra
open scoped nonZeroDivisors
theorem quotient_dimension(h:I.IsPrime):
  trdeg K (RkPoly ⧸ I)=(dim I:Cardinal):=by
 let Q:=RkPoly ⧸ I
 have:IsDomain Q:=Ideal.Quotient.isDomain I
 obtain⟨d,g,hg,hfin⟩:=exists_finite_inj_algHom_of_fg K Q
 have hd:dim I=d:=by
  simpa[dim,Nat.card_fin] using
   natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective g hfin hg
 let N:=MvPolynomial (Fin d) K
 let:Algebra N Q:=g.toRingHom.toAlgebra
 let:IsScalarTower K N Q:=IsScalarTower.of_algebraMap_eq fun a=>(g.commutes a).symm
 let:FaithfulSMul N Q:=(faithfulSMul_iff_algebraMap_injective N Q).mpr hg
 let:Module.Finite N Q:=hfin
 let:Algebra.IsAlgebraic N Q:=Algebra.IsAlgebraic.of_finite N Q
 rw[hd]
 simpa[N,trdeg_eq_zero (R:=N) (A:=Q),Cardinal.mk_fin] using (trdeg_add_eq (A:=Q) K N).symm
theorem rational_trdeg(K D:Type)[Field K][CommRing D][IsDomain D][Algebra K D]:
  trdeg K (FractionRing D)=trdeg K D:=by
 let:Algebra.IsAlgebraic D (FractionRing D):=IsLocalization.isAlgebraic _ D⁰
 rw[←trdeg_add_eq K D (A:=FractionRing D),
  trdeg_eq_zero (R:=D) (A:=FractionRing D),add_zero]
theorem parameter_trdeg(K ι:Type)[Field K][Fintype ι]:
  trdeg K (FractionRing (MvPolynomial ι K))=(Fintype.card ι:Cardinal):=by
 rw[rational_trdeg]
 simp
theorem project_upper(hj:J.IsPrime)(π:RkPoly →ₐ[K] S)(he:trdeg K E=(Fintype.card ι:Cardinal)):
  dim (J.comap π)≤Fintype.card ι+dim J:=by
 let ψ:=((Ideal.Quotient.mkₐ E J).restrictScalars K).comp π
 let f:=Ideal.Quotient.liftₐ (J.comap π) ψ
  (fun x hx=>Ideal.Quotient.eq_zero_iff_mem.mpr hx)
 have hf:Function.Injective f:=by
  apply(injective_iff_map_eq_zero f).mpr
  intro x hx
  obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk J (π a)=0 at hx
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact(Ideal.Quotient.eq_zero_iff_mem.mp hx:π a∈J)
 have ht:=trdeg_le_of_injective f hf
 rw[quotient_dimension (hj.comap π),←trdeg_add_eq K E (A:=S ⧸ J),
  quotient_dimension hj,he] at ht
 exact_mod_cast ht
variable[Infinite K]
theorem project_mixed(hm:RationalModel θ)
  (hz : ∀ i, π (z i) = algebraMap E S (θ («X» i))) (h : ∀ i, ∃ j, π («X» j) = «X» i)
  (hj:J.IsPrime)(hl:ProperList l)
  (hd:dim (J.comap π)≤(directions K z ++ l).length)
  (he:dim J≤l.length):
  mixed (J.comap π) (directions K z ++ l)=mixed J (l.map (liftSystem E π)):=by
 let D:=S ⧸ J
 let F:=FractionRing D
 let δ:S →ₐ[E] F:=(IsScalarTower.toAlgHom E D F).comp (Ideal.Quotient.mkₐ E J)
 have hk:RingHom.ker δ=J:=by
  ext a
  change algebraMap D F (Ideal.Quotient.mk J a)=0↔a∈J
  rw[map_eq_zero_iff _ (IsFractionRing.injective D F),Ideal.Quotient.eq_zero_iff_mem]
 have hp:RingHom.ker ((δ.restrictScalars K).comp π)=J.comap π:=by
  exact congrArg (fun W:Ideal S=>W.comap π) hk
 have hh:=projection_kernel hm δ hz h hl (by rwa[hp]) (by rwa[hk])
 rw[hp,hk] at hh
 rw[mixed,mixed,hh]
theorem lift_standard (h : ∀ i, ∃ j, π («X» j) = «X» i) :
  Ample (liftSystem E π (standard σ K)):=by
 have hA:=(standard_good σ K).change_system E π
 apply ample_coords hA.1
 intro i
 obtain⟨j,hj⟩:=h i
 rw[←hj]
 exact change_mem E π (show «X» j ∈ restrictTotalDegree σ K 1 by simp [mem_restrictTotalDegree])
theorem project_dimension(hm:RationalModel θ)
  (hz : ∀ i, π (z i) = algebraMap E S (θ («X» i))) (h : ∀ i, ∃ j, π («X» j) = «X» i)
  (hj:J.IsPrime)(he:Algebra.trdeg K E=(Fintype.card ι:Cardinal)):
  dim (J.comap π)=Fintype.card ι+dim J:=by
 have hu:=project_upper hj π he
 refine eq_of_le_of_not_lt hu ?_
 intro hh
 let A:=standard σ K
 let l:=List.replicate (dim J) A
 have hl:ProperList l:=ProperList.replicate (standard_good σ K) _
 have hd:dim (J.comap π)<(directions K z ++ l).length:=by
  rw[List.length_append,directions_length,List.length_replicate];exact hh
 have hc:=project_mixed hm hz h hj hl hd.le (by simp[l])
 have:Infinite E:=Infinite.of_injective _ (algebraMap K E).injective
 have hp:=deg_positive hj.ne_top ((standard_good σ K).change_system E π) (lift_standard h)
 have hf:ProperList (directions K z ++ l):=fun D hd=>
  (List.mem_append.mp hd).elim (directions_proper z D) (hl D)
 rw[mixed_drop hf hd,List.map_replicate] at hc
 exact(ne_of_gt hp) hc.symm
end
end
section
open Finset Module Koala73.Geometry MvPolynomial
/- AtlasParameter71 -/
section
open scoped Classical nonZeroDivisors
variable{K ι σ τ:Type} [Field K]
variable(e:(τ ⊕ ι) ≃ σ)
variable{I:Ideal (MvPolynomial σ K)}
variable{l:List (Submodule K (MvPolynomial σ K))}
abbrev Param(K ι:Type) [Field K]:=FractionRing (MvPolynomial ι K)
abbrev coeffMap(K ι:Type) [Field K]:=
 IsScalarTower.toAlgHom K (MvPolynomial ι K) (Param K ι)
def splitEquiv(K:Type)[Field K]:=
 (renameEquiv K e.symm).trans (sumAlgEquiv K τ ι)
def generic(K:Type)[Field K]:MvPolynomial σ K →ₐ[K] MvPolynomial τ (Param K ι):=
 (mapAlgHom (coeffMap K ι)).comp (splitEquiv e K).toAlgHom
def seedPoly (K : Type) [Field K] (i : ι) : MvPolynomial σ K := «X» (e (.inr i))
def independent(I:Ideal (MvPolynomial σ K)):Prop:=
 I.comap (aeval (R:=K) (seedPoly e K))= ⊥
theorem split_left(K:Type)[Field K](i:τ):
  splitEquiv e K («X» (e (.inl i))) = «X» i := by
 simp only[splitEquiv,AlgEquiv.trans_apply,renameEquiv_apply,rename_X,
  Equiv.symm_apply_apply,sumAlgEquiv_X_inl]
theorem split_right(K:Type)[Field K](i:ι):
  splitEquiv e K (seedPoly e K i) = C («X» i) := by
 simp only[seedPoly,splitEquiv,AlgEquiv.trans_apply,renameEquiv_apply,rename_X,
  Equiv.symm_apply_apply,sumAlgEquiv_X_inr]
theorem split_coeff(f:MvPolynomial ι K):
  splitEquiv e K (aeval (R:=K) (seedPoly e K) f)=C f:=by
 induction f using MvPolynomial.induction_on with
 | C c=>
  rw[aeval_C,AlgEquiv.commutes,MvPolynomial.algebraMap_apply,algebraMap_eq]
 | add p q hp hq=>rw[map_add,map_add,hp,hq,map_add]
 | mul_X p i hp=>rw[map_mul,map_mul,hp,aeval_X,split_right,map_mul]
theorem generic_left(K:Type)[Field K](i:τ):
  generic e K («X» (e (.inl i))) = «X» i := by
 simp[generic,split_left]
theorem generic_right(K:Type)[Field K](i:ι):
  generic e K (seedPoly e K i) = algebraMap (Param K ι) _ (coeffMap K ι («X» i)) := by
 simp[generic,split_right,algebraMap_eq]
theorem generic_injective(K:Type)[Field K]:Function.Injective (generic e K):=
 (MvPolynomial.map_injective (coeffMap K ι).toRingHom
  (IsFractionRing.injective _ _)).comp (splitEquiv e K).injective
attribute [local instance] MvPolynomial.algebraMvPolynomial
theorem generic_prime(hp:I.IsPrime)(hi:independent e I):
  (I.map (generic e K)).IsPrime∧(I.map (generic e K)).comap (generic e K)=I:=by
 let M:=(MvPolynomial ι K)⁰.map (C (σ:=τ))
 let f:=splitEquiv e K
 let g:=algebraMap (MvPolynomial τ (MvPolynomial ι K)) (MvPolynomial τ (Param K ι))
 have hf:=I.comap_map_of_bijective f f.bijective
 have hP:(I.map f).IsPrime:=Ideal.map_isPrime_of_equiv f
 have hm:Disjoint (M:Set (MvPolynomial τ (MvPolynomial ι K))) ↑(I.map f):=by
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,ha,rfl⟩ ha'
  have hx:aeval (R:=K) (seedPoly e K) a∈I:=by
   rw[←hf,Ideal.mem_comap]
   rw[show f _=_ from split_coeff e a]
   exact ha'
  have h₀:a∈I.comap (aeval (R:=K) (seedPoly e K)):=hx
  rw[show _=_ from hi,Ideal.mem_bot] at h₀
  exact(mem_nonZeroDivisors_iff_ne_zero.mp ha) h₀
 have hs:=IsLocalization.isPrime_of_isPrime_disjoint M (MvPolynomial τ (Param K ι)) _ hP hm
 have ht:=IsLocalization.under_map_of_isPrime_disjoint M (MvPolynomial τ (Param K ι)) hP hm
 change (I.map (g.comp f.toRingEquiv.toRingHom)).IsPrime ∧
  (I.map (g.comp f.toRingEquiv.toRingHom)).comap (g.comp f.toRingEquiv.toRingHom)=I
 rw[←Ideal.map_map,←Ideal.comap_comap]
 refine⟨hs,?_⟩
 exact(congrArg (fun P=>Ideal.comap f P) ht).trans hf
theorem generic_cover(x:MvPolynomial τ (Param K ι)):
  ∃a b,generic e K a=x*generic e K b∧IsUnit (generic e K b):=by
 let M:=(MvPolynomial ι K)⁰.map (C (σ:=τ))
 obtain⟨⟨a,b⟩,h⟩:=IsLocalization.surj M x
 let f:=splitEquiv e K
 let g:=algebraMap (MvPolynomial τ (MvPolynomial ι K)) (MvPolynomial τ (Param K ι))
 refine⟨f.symm a,f.symm b,?_⟩
 change g (f (f.symm a))=x*g (f (f.symm b))∧IsUnit (g (f (f.symm b)))
 rw[f.apply_symm_apply,f.apply_symm_apply]
 exact⟨h.symm,IsLocalization.map_units _ b⟩
variable[Infinite K][Finite σ][Finite τ][Fintype ι]
theorem generic_dimension(hp:I.IsPrime)(hi:independent e I):
  dim I=Fintype.card ι+dim (I.map (generic e K)):=by
 obtain⟨hj,hc⟩:=generic_prime e hp hi
 have h:=project_dimension (fraction_model K ι) (generic_right e K)
  (fun i=>⟨e (.inl i),generic_left e K i⟩) hj (parameter_trdeg K ι)
 rwa[hc] at h
theorem generic_mixed(hp:I.IsPrime)(hi:independent e I)(hl:ProperList l)
  (hd:dim I≤Fintype.card ι+l.length):
  mixed I (directions K (seedPoly e K) ++ l) =
  mixed (I.map (generic e K)) (l.map (liftSystem (Param K ι) (generic e K))):=by
 obtain⟨hj,hc⟩:=generic_prime e hp hi
 have hx:=generic_dimension e hp hi
 have h:=project_mixed (fraction_model K ι) (generic_right e K)
  (fun i=>⟨e (.inl i),generic_left e K i⟩) hj hl
  (by rw[hc,List.length_append,directions_length];exact hd) (by omega)
 rwa[hc] at h
end
/- AtlasSeed71 -/
section
open scoped Classical
variable{K ι σ τ:Type} [Field K]
variable{I:Ideal (MvPolynomial σ K)}
variable{l:List (Submodule K (MvPolynomial σ K))}
theorem seed_eq(e:(τ ⊕ ι) ≃ σ)(K:Type)[Field K]:
  aeval (R:=K) (seedPoly e K)=rename (fun i=>e (.inr i)):=by
 ext i
 rw[aeval_X,rename_X];rfl
theorem closed_const{F:Type} [CommRing F][IsDomain F][Algebra K F][IsAlgClosed K]
  {x:F}(ha:IsAlgebraic K x):∃a:K,x=algebraMap K F a:=by
 have hi:=ha.isIntegral
 have hq:(minpoly K x).leadingCoeff=1:=minpoly.monic hi
 have h:=IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi)
 have ht:=minpoly.aeval K x
 rw[Polynomial.eq_X_add_C_of_degree_eq_one h,hq,Polynomial.C_1,one_mul,Polynomial.aeval_add,
  Polynomial.aeval_X,Polynomial.aeval_C,add_eq_zero_iff_eq_neg] at ht
 exact⟨_,ht.trans (map_neg _ _).symm⟩
theorem single_independent[IsAlgClosed K](e:(τ ⊕ Fin 1) ≃ σ)(hp:I.IsPrime)
  (hn:∀a:K,seedPoly e K 0-C a∉I):independent e I:=by
 let φ:=Ideal.Quotient.mkₐ K I
 have ht:AlgebraicIndependent K (fun i=>φ (seedPoly e K i)):=by
  rw[algebraicIndependent_singleton_iff 0]
  intro ha
  obtain⟨a,he⟩:=closed_const ha
  apply hn a
  rw[←Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
  exact he
 have he:φ.comp (aeval (R:=K) (seedPoly e K)) =
   aeval (R:=K) (fun i=>φ (seedPoly e K i)):=by
  ext i
  rw[AlgHom.comp_apply,aeval_X,aeval_X]
 refine bot_unique (fun f hf=>Ideal.mem_bot.mpr (ht ?_))
 rw[map_zero,←he,AlgHom.comp_apply]
 exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
theorem seed_unit[Fintype ι](E:(Fin 3 ⊕ ι) ≃ σ)(K:Type)[Field K](i:ι):
  boxSpace E K 0 0 (unitAt i) = varied K («X» (seedSlot E i) : MvPolynomial σ K) := by
 let _:=Fintype.ofEquiv (Fin 3 ⊕ ι) E
 have he:box E 0 0 (unitAt i)=cubeSet (unitAt (seedSlot E i)):=by
  ext a
  constructor
  · rintro ⟨hd,_,ha⟩ j
    obtain⟨k,rfl⟩:=E.surjective j
    cases k with
    | inl k=>
     change a (xSlot E k)≤_
     have:k=0∨k=1∨k=2:=by omega
     rcases this with rfl|rfl|rfl<;>omega
    | inr k=>simpa[unitAt,seedSlot] using ha k
  · intro h
    have h₁:∀k,a (xSlot E k)=0:=fun k=>Nat.eq_zero_of_le_zero
     (by simpa[xSlot,seedSlot,unitAt] using h (xSlot E k))
    refine⟨by simp[h₁],by simp[h₁],fun k=> ?_⟩
    simpa[unitAt,seedSlot] using h (seedSlot E k)
 rw[boxSpace,he]
 exact cube_unit K _
theorem directions_single{R:Type} [CommRing R][Algebra K R](f:Fin 1→R):
  directions K f=[varied K (f 0)]:=by
 have h:enumeration (Fin 1)=[0]:=by
  unfold enumeration
  rw[show(univ:Finset (Fin 1))={0} by decide]
  simp
 rw[directions,h];rfl
theorem directions_pair{R:Type} [CommRing R][Algebra K R](f:Fin 2→R):
  (directions K f).Perm [varied K (f 0),varied K (f 1)]:=by
 have h:(enumeration (Fin 2)).Perm [0,1]:=by
  unfold enumeration
  rw[show(univ:Finset (Fin 2))=[0,1].toFinset by decide]
  exact List.toFinset_toList (by decide)
 exact h.map (fun i=>varied K (f i))
end
end
end Atlas71.Multi
end
/- AtlasGeo71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry MvPolynomial
open scoped Classical
variable{P:Ideal R}{l:List System}
theorem S_varied:S=varied Ω (MvPolynomial.X 3:R):=by
 have he:(![1,0]:Fin 2→ℕ)=unitAt 0:=by funext i;fin_cases i<;>simp[unitAt]
 rw[S,he,seed_unit];rfl
theorem T_varied:T=varied Ω (MvPolynomial.X 4:R):=by
 have he:(![0,1]:Fin 2→ℕ)=unitAt 1:=by funext i;fin_cases i<;>simp[unitAt]
 rw[T,he,seed_unit];rfl
theorem directions_slots_perm:(directions Ω (seedPoly slots Ω)).Perm [S,T]:=by
 rw[S_varied,T_varied]
 exact directions_pair (K:=Ω) (seedPoly slots Ω)
theorem directions_slotsS:directions Ω (seedPoly slotsS Ω)=[S]:=by
 rw[directions_single,S_varied]
 rfl
theorem directions_slotsT:directions Ω (seedPoly slotsT Ω)=[T]:=by
 rw[directions_single,T_varied]
 rfl
theorem independent_slots(hi:seedIdeal P= ⊥):independent slots P:=by
 rw[independent,seed_eq]
 exact hi
theorem independent_slotsS(hp:P.IsPrime)(hi:Nonconstant P 3):independent slotsS P:=
 single_independent slotsS hp hi
theorem independent_slotsT(hp:P.IsPrime)(hi:Nonconstant P 4):independent slotsT P:=
 single_independent slotsT hp hi
theorem mixed_slots(hp:P.IsPrime)(hi:seedIdeal P= ⊥)(hl:ProperList l)
  (hd:dim P≤2+l.length):
  mixed P (S :: T :: l)=mixed (P.map (generic slots Ω))
   (l.map (liftSystem (Generic 2) (generic slots Ω))):=by
 have hx:dim P≤Fintype.card (Fin 2)+l.length:=by simpa using hd
 rw[←generic_mixed slots hp (independent_slots hi) hl hx]
 apply mixed_perm ((hl.cons (box_good slots _ _ _ _)).cons (box_good slots _ _ _ _))
  (by simp;omega)
 exact directions_slots_perm.symm.append_right _
theorem mixed_slotsS(hp:P.IsPrime)(hi:Nonconstant P 3)(hl:ProperList l)
  (hd:dim P≤1+l.length):
  mixed P (S :: l)=mixed (P.map (generic slotsS Ω))
   (l.map (liftSystem (Generic 1) (generic slotsS Ω))):=by
 have hx:dim P≤Fintype.card (Fin 1)+l.length:=by simpa using hd
 have he:=generic_mixed slotsS hp (independent_slotsS hp hi) hl hx
 rw[directions_slotsS] at he
 exact he
theorem mixed_slotsT(hp:P.IsPrime)(hi:Nonconstant P 4)(hl:ProperList l)
  (hd:dim P≤1+l.length):
  mixed P (T :: l)=mixed (P.map (generic slotsT Ω))
   (l.map (liftSystem (Generic 1) (generic slotsT Ω))):=by
 have hx:dim P≤Fintype.card (Fin 1)+l.length:=by simpa using hd
 have he:=generic_mixed slotsT hp (independent_slotsT hp hi) hl hx
 rw[directions_slotsT] at he
 exact he
end Iris71.Geo
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasRestrict71 -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
section
open Finset MvPolynomial Koala73.Geometry Module
open scoped Classical
variable{σ τ ι K:Type} [Field K][Fintype τ][Fintype ι]
variable(e:(τ ⊕ ι) ≃ σ)
variable{A:ι→ℕ}{F:Set (σ →₀ ℕ)}{H:Set (τ →₀ ℕ)}
variable{V:Submodule K (MvPolynomial σ K)}{f:MvPolynomial σ K}
def keep(d:σ →₀ ℕ):τ →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm fun j=>d (e (.inl j))
def omitExp(d:σ →₀ ℕ):ι →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm fun j=>d (e (.inr j))
@[simp] theorem keep_at (d:σ →₀ ℕ) (j:τ):keep e d j=d (e (.inl j)):=rfl
@[simp] theorem omit_at (d:σ →₀ ℕ) (j:ι):omitExp e d j=d (e (.inr j)):=rfl
theorem generic_monomial(d:σ →₀ ℕ)(c:K):
  generic e K (monomial d c) =
  monomial (keep e d) (coeffMap K ι (monomial (omitExp e d) c)):=by
 induction d using Finsupp.induction with
 | zero=>
  rw[show keep e 0=0 by ext;simp,show omitExp e 0=0 by ext;simp]
  simp only[monomial_zero',←algebraMap_eq,AlgHom.commutes]
  rfl
 | single_add i n d _ _ ih=>
  obtain⟨j,rfl⟩:=e.surjective i
  rw[add_comm,monomial_add_single,map_mul,map_pow,ih]
  cases j with
  | inl j=>
   rw[generic_left,←monomial_add_single]
   have h₁:keep e (d+Finsupp.single (e (.inl j)) n) =
     keep e d+Finsupp.single j n:=by ext i;simp[Finsupp.single_apply]
   have he:omitExp e (d+Finsupp.single (e (.inl j)) n)= omitExp e d:=by
    ext i;simp
   rw[he,h₁]
  | inr j=>
   have he:keep e (d+Finsupp.single (e (.inr j)) n)=keep e d:=by
    ext i;simp
   have ht:omitExp e (d+Finsupp.single (e (.inr j)) n) =
     omitExp e d+Finsupp.single j n:=by
    ext i;simp[Finsupp.single_apply]
   rw[he,ht,monomial_add_single,map_mul,map_pow]
   rw[show MvPolynomial.X (e (.inr j))=seedPoly e K j from rfl,generic_right,algebraMap_eq,
    ←map_pow,mul_comm,C_mul_monomial,mul_comm]
theorem generic_left_le(h:∀d∈F,keep e d∈H)(hv:V≤restrictSupport K F):
  liftSystem (Param K ι) (generic e K) V≤restrictSupport (Param K ι) H:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨f,hf,rfl⟩
 simp only[AlgHom.toLinearMap_apply]
 rw[as_sum f,map_sum]
 apply Submodule.sum_mem
 intro d hd
 rw[generic_monomial]
 apply(mem_restrictSupport_iff _).mpr
 intro a ha
 have he:=mem_support_iff.mp ha
 rw[coeff_monomial] at he
 split at he
 · subst a
   exact h d ((mem_restrictSupport_iff _).mp (hv hf) hd)
 · contradiction
theorem generic_right_mem(h:∀d∈F,omitExp e d∈cubeSet A)
  (hf:f∈restrictSupport K F)(a:τ →₀ ℕ):
  (generic e K f).coeff a∈(cube K A).map (coeffMap K ι).toLinearMap:=by
 rw[as_sum f,map_sum,coeff_sum]
 apply Submodule.sum_mem
 intro d hd
 rw[generic_monomial,coeff_monomial]
 split
 · refine Submodule.mem_map_of_mem ?_
   apply(mem_restrictSupport_iff _).mpr
   intro b hb
   change b∈(monomial (omitExp e d) (f.coeff d)).support at hb
   have he:=mem_support_iff.mp hb
   rw[coeff_monomial] at he
   split at he
   · subst b
     exact h d ((mem_restrictSupport_iff _).mp hf hd)
   · contradiction
 · exact Submodule.zero_mem _
theorem generic_lift_le(h:∀a∈H, ∃d∈F,keep e d=a∧omitExp e d=0):
  restrictSupport (Param K ι) H≤liftSystem (Param K ι) (generic e K) (restrictSupport K F):=by
 intro f hf
 rw[as_sum f]
 apply Submodule.sum_mem
 intro a ha
 obtain⟨d,hd,rfl,h₀⟩:=h _ ((mem_restrictSupport_iff _).mp hf ha)
 have hx:monomial d 1∈restrictSupport K F:=by
  rw[mem_restrictSupport_iff]
  simpa[support_monomial] using hd
 have hu:=change_mem (Param K ι) (generic e K) hx
 rw[generic_monomial,h₀,monomial_zero',map_one,map_one] at hu
 simpa only[smul_monomial,smul_eq_mul,mul_one] using
  Submodule.smul_mem _ (f.coeff (keep e d)) hu
end
section
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
/- AtlasWOrd71 -/
section
variable{σ K L:Type} [Field K][Field L][Algebra K L]
variable{x:σ→K}{w:σ→ℕ}{d:σ →₀ ℕ}{f g:MvPolynomial σ K}{s t:ℕ}
def WOrd(w:σ→ℕ)(x:σ→K)(f:MvPolynomial σ K)(t:ℕ):=
 ∀d∈(around x f).support,t≤Finsupp.weight w d
theorem around_eval(x:σ→K)(f:MvPolynomial σ K):
  (around x f).coeff 0=aeval x f:=by
 change (constantCoeff.comp (around x).toRingHom) f=(aeval x).toRingHom f
 congr 1
 ext<;>simp[around]
theorem around_partial(x:σ→K)(i:σ)(f:MvPolynomial σ K):
  around x (pderiv i f)=pderiv i (around x f):=by
 induction f using MvPolynomial.induction_on with
 | C c=>simp[around]
 | add p q hp hq=>rw[map_add,map_add,hp,hq,map_add,map_add]
 | mul_X p j hp=>
  rw[pderiv_mul,map_add,map_mul,map_mul,hp,map_mul,pderiv_mul]
  by_cases h:j=i
  · subst j;simp[around]
  · simp[around,pderiv_X_of_ne h]
theorem support_partial{i:σ}(h:d∈(pderiv i f).support):
  d+Finsupp.single i 1∈f.support:=by
 rw[mem_support_iff,coeff_pderiv] at h
 exact mem_support_iff.mpr (left_ne_zero_of_mul h)
theorem support_remove{i:σ}(h:d∈f.support)(hp:0<d i)
  (hc:(d i:K)≠0):d-Finsupp.single i 1∈(pderiv i f).support:=by
 have hi:Finsupp.single i 1≤d:=Finsupp.single_le_iff.mpr hp
 rw[mem_support_iff,coeff_pderiv,tsub_add_cancel_of_le hi,←Nat.cast_add_one]
 rw[Finsupp.tsub_apply,Finsupp.single_eq_same,Nat.sub_add_cancel hp]
 exact mul_ne_zero (mem_support_iff.mp h) hc
theorem WOrd.lower(h:WOrd w x f t)(hs:s≤t):WOrd w x f s:=
 fun d hd=>hs.trans (h d hd)
theorem WOrd.partial(h:WOrd w x f t)(i:σ):
  WOrd w x (pderiv i f) (t-w i):=by
 intro d hd
 rw[around_partial] at hd
 have hh:=h _ (support_partial hd)
 rw[map_add,Finsupp.weight_single,one_smul] at hh
 omega
theorem WOrd.mul(h:WOrd w x f t)(h':WOrd w x g s):
  WOrd w x (f*g) (t+s):=by
 intro d hd
 rw[map_mul] at hd
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hd)
 rw[map_add]
 exact Nat.add_le_add (h a ha) (h' b hb)
theorem WOrd.vanish(h:WOrd w x f t)(ht:0<t):aeval x f=0:=by
 by_contra hn
 rw[←around_eval] at hn
 have hu:=h _ (mem_support_iff.mpr hn)
 rw[map_zero] at hu;omega
end
/- AtlasExtended71 -/
section
variable{σ K L:Type} [Field K][Field L]
variable{x:σ→K}{w:σ→ℕ}{d:σ →₀ ℕ}{f g:MvPolynomial σ K}{s t:ℕ}
theorem WOrd.add(h:WOrd w x f t)(h':WOrd w x g t):WOrd w x (f+g) t:=by
 intro d hd
 rw[map_add] at hd
 exact(Finset.mem_union.mp (support_add hd)).elim (h d) (h' d)
theorem WOrd.zero(w:σ→ℕ)(x:σ→K)(t:ℕ):WOrd w x 0 t:=by
 intro d hd
 simp at hd
theorem WOrd.smul(h:WOrd w x f t)(c:K):WOrd w x (c•f) t:=by
 rw[←C_mul']
 exact WOrd.mul (t:=0) (fun _ _=>Nat.zero_le _) h |>.lower (by omega)
theorem around_map(φ:K →+* L)(x:σ→K)(f:MvPolynomial σ K):
  around (φ ∘ x) (MvPolynomial.map φ f)=MvPolynomial.map φ (around x f):=by
 induction f using MvPolynomial.induction_on with
 | C c=>simp[around]
 | add p q hp hq=>simp only[map_add,hp,hq]
 | mul_X p j hp=>
  rw[map_mul,map_mul,map_mul,map_mul,hp]
  simp[around]
theorem WOrd.map(h:WOrd w x f t)(φ:K →+* L):
  WOrd w (φ ∘ x) (MvPolynomial.map φ f) t:=by
 intro d hd
 rw[around_map] at hd
 exact h d (support_map_subset _ _ hd)
theorem WOrd.raise{v:σ→ℕ}(h:WOrd w x f t)
  (a:ℕ)(hv:∀j,a*w j≤v j):WOrd v x f (a*t):=by
 intro d hd
 refine(Nat.mul_le_mul_left a (h d hd)).trans ?_
 simp only[Finsupp.weight_apply,Finsupp.sum,smul_eq_mul,Finset.mul_sum]
 exact sum_le_sum fun j _=>by rw[mul_left_comm];exact Nat.mul_le_mul_left _ (hv j)
theorem box_partial{ι:Type}(e:(Fin 3 ⊕ ι) ≃ σ){D m:ℕ}{A:ι→ℕ}
  (h:f∈boxSpace e K D m A)(j:σ):
  pderiv j f∈boxSpace e K D m A:=by
 apply(mem_restrictSupport_iff _).mpr
 intro d hd
 obtain⟨ha,hb,hc⟩:=(mem_restrictSupport_iff K).mp h (support_partial hd)
 simp only[Finsupp.add_apply] at ha hb hc
 exact⟨by omega,by omega,fun i=>(Nat.le_add_right _ _).trans (hc i)⟩
theorem larger_rank(L:Type)[Field L][Algebra K L](ord:MonomialOrder σ)
  (V:Submodule K (MvPolynomial σ K))(W:Submodule L (MvPolynomial σ L))
  [Module.Finite K V][Module.Finite L W]
  (h:∀f∈V,MvPolynomial.map (algebraMap K L) f∈W):
  Module.finrank K V≤Module.finrank L W:=by
 obtain⟨T,p,hT,hp⟩:=pivot_card ord V
 let q:=fun i=>MvPolynomial.map (algebraMap K L) (p i)
 have hn:∀i,q i≠0:=fun i=>(map_ne_zero_iff _
  (MvPolynomial.map_injective _ (algebraMap K L).injective)).mpr (hp i).2.1
 have hd:∀i,ord.degree (q i)=i.val:=by
  intro i
  rw[←(hp i).2.2]
  simp only[q,MonomialOrder.degree,support_map_of_injective _ (algebraMap K L).injective]
 have li:=distinct_leaders ord q hn (by
  intro a b hab;simp only[hd] at hab;exact Subtype.ext hab)
 refine hT.trans ?_
 simpa only[Fintype.card_coe] using!
  (li.codRestrict W (fun i=>h _ (hp i).1)).fintype_card_le_finrank
end
/- AtlasNet71 -/
section
variable{σ K L:Type} [Field K][Field L][Algebra K L]
local notation "R" => MvPolynomial σ K
variable{w:σ→ℕ}{d:σ →₀ ℕ}{f g:MvPolynomial σ K}{s t:ℕ}
variable{I J:Ideal (MvPolynomial σ K)}{δ:MvPolynomial σ K →ₐ[K] L}
structure Net(K σ:Type) [Field K] where
 w:σ→ℕ
 T:ℕ
 V:ℕ→ Submodule K (MvPolynomial σ K)
 initial:1∈V 0
 nested:Antitone V
 derive:∀t f,f∈V t→ ∀i,pderiv i f∈V (t-w i)
 bound:∀i,0<w i
variable(N:Net K σ)
def Net.atLevel(I:Ideal R)(t:ℕ):= ∃f∈N.V t,f∉I
def Net.top(I:Ideal R):=Nat.findGreatest (N.atLevel I) N.T
theorem Net.attain(hi:I≠ ⊤):N.atLevel I (N.top I):=
 Nat.findGreatest_spec (Nat.zero_le _) ⟨1,N.initial,fun h=>hi (Ideal.eq_top_iff_one _ |>.mpr h)⟩
theorem Net.top_le(I:Ideal R):N.top I≤N.T:=Nat.findGreatest_le _
theorem Net.vanish(ht:t≤N.T)(hi:N.top I<t)(hf:f∈N.V t):f∈I:=
 Classical.byContradiction fun hn=>Nat.findGreatest_is_greatest hi ht ⟨f,hf,hn⟩
theorem Net.anti(h:I≤J):N.top J≤N.top I:=
 Nat.findGreatest_mono_left (fun _ ⟨f,hf,hn⟩=>⟨f,hf,fun hi=>hn (h hi)⟩) _
def atImage (δ : R →ₐ[K] L) := fun j => δ («X» j)
def original(L:Type)[Field L][Algebra K L]:=MvPolynomial.map (σ:=σ) (algebraMap K L)
theorem image_eval(δ:R →ₐ[K] L)(f:R):
  aeval (atImage δ) (original L f)=δ f:=by
 induction f using MvPolynomial.induction_on with
 | C c=>simp[original]
 | add p q hp hq=>simp only[map_add,hp,hq]
 | mul_X p j hp=>rw[map_mul,map_mul,hp,map_mul];simp[original,atImage]
def Net.Valid(p:ℕ):= ∀i,N.T≤p*N.w i
theorem Net.order[Finite σ](δ:R →ₐ[K] L){p:ℕ} [CharP L p](ha:N.Valid p)
  (ht:t≤N.T)(hf:f∈N.V t):
  WOrd N.w (atImage δ) (original L f) (t-N.top (RingHom.ker δ)):=by
 let _:=Fintype.ofFinite σ
 induction t using Nat.strong_induction_on generalizing f with
 | ind t ih=>
  intro d hd
  by_contra! he
  by_cases hz:d=0
  · rw[hz,mem_support_iff,around_eval,image_eval] at hd
    rw[hz,map_zero] at he
    exact hd (N.vanish ht (by omega:N.top (RingHom.ker δ)<t) hf)
  obtain⟨i,hi⟩:=Finsupp.support_nonempty_iff.mpr hz
  have hp:=Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have h₁:d i*N.w i≤Finsupp.weight N.w d:=by
   rw[Finsupp.weight_eq_sum]
   exact single_le_sum (f:=fun j=>d j•N.w j) (fun _ _=>Nat.zero_le _) (mem_univ i)
  have hc:(d i:L)≠0:=by
   intro hm
   have h₂:=Nat.mul_le_mul_right (N.w i) (Nat.le_of_dvd hp ((CharP.cast_eq_zero_iff L p _).mp hm))
   have:=ha i;omega
  have hx:=support_remove hd hp hc
  rw[←around_partial,original,pderiv_map] at hx
  have hv:=N.bound i
  have hi':=ih (t-N.w i) (by omega) (by omega) (N.derive t f hf i) _ hx
  have:=Finsupp.weight_sub_single_add (w:=N.w) (Finsupp.mem_support_iff.mp hi)
  omega
end
/- AtlasBottom71 -/
section
variable{σ K L:Type} [Field K][Field L]
variable{x:σ→K}{w:σ→ℕ}{d:σ →₀ ℕ}{f g:MvPolynomial σ K}{s t:ℕ}
lemma inf_weight_mul_field{F σ:Type*} [Field F](φ:(σ →₀ ℕ)→ℕ)
  (hφ:∀a b,φ (a+b)=φ a+φ b){f g:MvPolynomial σ F}(hf:f≠0)(hg:g≠0):
  (f*g).support.inf' (support_nonempty.mpr (mul_ne_zero hf hg)) φ=f.support.inf' (support_nonempty.mpr hf) φ+g.support.inf' (support_nonempty.mpr hg) φ:=by
 classical
 refine le_antisymm ?_ ?_
 swap
 · rw[Finset.le_inf'_iff]
   intro m hm
   obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
   rw[hφ]
   exact Nat.add_le_add (Finset.inf'_le _ ha) (Finset.inf'_le _ hb)
 · let Mf:=f.support.inf' (support_nonempty.mpr hf) φ
   let Mg:=g.support.inf' (support_nonempty.mpr hg) φ
   let fTop:MvPolynomial σ F:= ∑a∈f.support.filter (fun a=>φ a=Mf),MvPolynomial.monomial a (f.coeff a)
   let gTop:MvPolynomial σ F:= ∑b∈g.support.filter (fun b=>φ b=Mg),MvPolynomial.monomial b (g.coeff b)
   have hfTop_c:∀a,fTop.coeff a=if φ a=Mf then f.coeff a else 0:=fun a=>by
    dsimp only[fTop];rw[MvPolynomial.coeff_sum];simp_rw [MvPolynomial.coeff_monomial]
    rw[Finset.sum_ite_eq']
    simp only[Finset.mem_filter]
    by_cases h1:φ a=Mf
    · rw[ite_eq_left h1]
      by_cases ha:a∈f.support
      · rw[ite_eq_left ⟨ha,h1⟩]
      · rw[ite_eq_right (fun h=>ha h.1),MvPolynomial.notMem_support_iff.mp ha]
    · rw[ite_eq_right h1,ite_eq_right (fun h=>h1 h.2)]
   have hgTop_c:∀b,gTop.coeff b=if φ b=Mg then g.coeff b else 0:=fun b=>by
    dsimp only[gTop];rw[MvPolynomial.coeff_sum];simp_rw [MvPolynomial.coeff_monomial]
    rw[Finset.sum_ite_eq']
    simp only[Finset.mem_filter]
    by_cases h1:φ b=Mg
    · rw[ite_eq_left h1]
      by_cases hb:b∈g.support
      · rw[ite_eq_left ⟨hb,h1⟩]
      · rw[ite_eq_right (fun h=>hb h.1),MvPolynomial.notMem_support_iff.mp hb]
    · rw[ite_eq_right h1,ite_eq_right (fun h=>h1 h.2)]
   have hfTop_ne:fTop≠0:=by
    obtain⟨a0,ha0,hmax⟩:=Finset.exists_mem_eq_inf' (MvPolynomial.support_nonempty.mpr hf) φ
    intro h0
    have hc:=congrArg (fun p:MvPolynomial σ F=>p.coeff a0) h0
    rw[hfTop_c,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,
     ite_eq_left (hmax.symm)] at hc
    exact MvPolynomial.mem_support_iff.mp ha0 hc
   have hgTop_ne:gTop≠0:=by
    obtain⟨b0,hb0,hmax⟩:=Finset.exists_mem_eq_inf' (MvPolynomial.support_nonempty.mpr hg) φ
    intro h0
    have hc:=congrArg (fun p:MvPolynomial σ F=>p.coeff b0) h0
    rw[hgTop_c,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,
     ite_eq_left (hmax.symm)] at hc
    exact MvPolynomial.mem_support_iff.mp hb0 hc
   obtain⟨m,hm⟩:=MvPolynomial.support_nonempty.mpr (mul_ne_zero hfTop_ne hgTop_ne)
   obtain⟨a1,ha1,b1,hb1,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul fTop gTop hm)
   have hfa1:φ a1=Mf:=by
    by_contra hne;have:=MvPolynomial.mem_support_iff.mp ha1;rw[hfTop_c,ite_eq_right hne] at this;exact this rfl
   have hgb1:φ b1=Mg:=by
    by_contra hne;have:=MvPolynomial.mem_support_iff.mp hb1;rw[hgTop_c,ite_eq_right hne] at this;exact this rfl
   have hcoeff_eq:(f*g).coeff (a1+b1)=(fTop*gTop).coeff (a1+b1):=by
    rw[MvPolynomial.coeff_mul,MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy=> ?_
    rw[hfTop_c,hgTop_c]
    by_cases ha:xy.1∈f.support
    · by_cases hb:xy.2∈g.support
      · have hleA:Mf≤φ xy.1:=Finset.inf'_le _ ha
        have hleB:Mg≤φ xy.2:=Finset.inf'_le _ hb
        have hsum:φ xy.1+φ xy.2=Mf+Mg:=by
         rw[←hφ,Finset.mem_antidiagonal.mp hxy,hφ,hfa1,hgb1]
        rw[ite_eq_left (by omega),ite_eq_left (by omega)]
      · rw[MvPolynomial.notMem_support_iff.mp hb];split_ifs<;>simp
    · rw[MvPolynomial.notMem_support_iff.mp ha];split_ifs<;>simp
   have hm_fg:a1+b1∈(f*g).support:=by
    rw[MvPolynomial.mem_support_iff,hcoeff_eq];exact MvPolynomial.mem_support_iff.mp hm
   apply(Finset.inf'_le φ hm_fg).trans_eq
   rw[hφ,hfa1,hgb1]
def lowest(w:σ→ℕ)(f:MvPolynomial σ K):=
 if h:f≠0 then f.support.inf' (support_nonempty.mpr h) (Finsupp.weight w) else 0
theorem lowest_mul(w:σ→ℕ)(hf:f≠0)(hg:g≠0):
  lowest w (f*g)=lowest w f+lowest w g:=by
 rw[lowest,dite_eq_left (mul_ne_zero hf hg),lowest,dite_eq_left hf,lowest,dite_eq_left hg]
 exact inf_weight_mul_field _ (map_add _) hf hg
theorem le_lowest(hf:f≠0):
  t≤lowest w f↔ ∀d∈f.support,t≤Finsupp.weight w d:=by
 rw[lowest,dite_eq_left hf,Finset.le_inf'_iff]
theorem around_injective(x:σ→K):Function.Injective (around x):=by
 have h:(around (-x)).comp (around x)=AlgHom.id _ _:=by
  ext i
  simp[around]
 exact Function.LeftInverse.injective (g:=around (-x))
  (fun f=>DFunLike.congr_fun h f)
theorem WOrd.iff_lowest(hf:f≠0):
  WOrd w x f t↔t≤lowest w (around x f):=
 (le_lowest ((map_ne_zero_iff _ (around_injective x)).mpr hf)).symm
end
end
end Atlas71.Multi
end
end
noncomputable section
namespace Atlas71
open Koala73.Geometry MvPolynomial Finset Module
open scoped Classical
section
variable{σ k ξ F R:Type*} [Field k][Field F][CommRing R]
local notation "A" => MvPolynomial σ k
local notation "S" => MvPolynomial ξ F
local notation "D" => thick (0 : ξ → F)
variable{I J P:Ideal (MvPolynomial σ k)}
variable{π:R →+* MvPolynomial σ k}{ρ:R →+* MvPolynomial ξ F}
variable{g:MvPolynomial σ k}{a b:R}
/- AtlasCharts71 -/
section
theorem local_unit{u:S}(hu:u∉D 1){J:Ideal S}{m:ℕ}(hm:D (m+1)≤J)
  {x:S}(hx:x*u∈J):x∈J:=by
 let y:S:=C ((aeval (0:ξ→F) u)⁻¹)
 have hy:1-u*y∈D 1:=by
  rw[thick_one] at hu ⊢
  dsimp only[y]
  rw[map_sub,map_one,map_mul,aeval_C]
  change 1-aeval (0:ξ→F) u*(aeval (0:ξ→F) u)⁻¹=0
  rw[mul_inv_cancel₀ hu,sub_self]
 have hz:=hm (thick_pow (0:ξ→F) (m+1) (Ideal.pow_mem_pow hy (m+1)))
 have hv (i:ℕ) (hi:x*(1-u*y)^i∈J):x∈J:=by
  induction i with
  | zero=>simpa using hi
  | succ i ih=>
   apply ih
   have h:=J.add_mem hi (J.mul_mem_right (y*(1-u*y)^i) hx)
   convert h using 1
   ring
 exact hv (m+1) (J.mul_mem_left _ hz)
def Represents(π:R →+* A)(ρ:R →+* S)(g:A)(a b:R):=
 π a=g*π b∧ρ b∉D 1
structure ChartAt(π:R →+* A) (ρ:R →+* S) (P:Ideal A):Prop where
 cover:∀g, ∃a b,Represents π ρ g a b
 atPoint:∀x,π x∈P↔ρ x∈D 1
def chartIdeal(π:R →+* A)(ρ:R →+* S)(I:Ideal A):=
 Ideal.map ρ (I.comap π)
def chartOrder(π:R →+* A)(ρ:R →+* S)(g:A)(t:ℕ):=
 ∃a b,Represents π ρ g a b∧ρ a∈D t
theorem chart_mem{x:R}(h:π x∈I):ρ x∈chartIdeal π ρ I:=
 Ideal.mem_map_of_mem ρ (show x∈I.comap π from h)
theorem chart_colon(I:Ideal A)(h:Represents π ρ g a b):
  chartIdeal π ρ (I.colon {g})≤(chartIdeal π ρ I).colon {ρ a}:=by
 apply Ideal.map_le_iff_le_comap.mpr
 intro x hx
 change π x∈I.colon {g} at hx
 apply Submodule.mem_colon_singleton.mpr
 change ρ x*ρ a∈chartIdeal π ρ I
 rw[←map_mul]
 apply chart_mem
 rw[map_mul,h.1,←mul_assoc]
 exact I.mul_mem_right _ (Submodule.mem_colon_singleton.mp hx)
theorem chart_cut(c:ChartAt π ρ P)(I:Ideal A)(h:Represents π ρ g a b)(m:ℕ):
  chartIdeal π ρ (I⊔Ideal.span {g})≤chartIdeal π ρ I⊔Ideal.span {ρ a}⊔D (m+1):=by
 apply Ideal.map_le_iff_le_comap.mpr
 intro x hx
 change π x∈I⊔Ideal.span {g} at hx
 obtain⟨y,hy,z,hz,he⟩:=Submodule.mem_sup.mp hx
 obtain⟨u,rfl⟩:=Ideal.mem_span_singleton.mp hz
 obtain⟨v,w,hw⟩:=c.cover u
 have hm:π (x*b*w-v*a)∈I:=by
  rw[map_sub,map_mul,map_mul,map_mul,←he,hw.1,h.1]
  convert I.mul_mem_right (π b*π w) hy using 1
  ring
 apply local_unit h.2 (m:=m) le_sup_right
 apply local_unit hw.2 (m:=m) le_sup_right
 apply Ideal.mem_sup_left
 have hs:ρ (x*b*w-v*a)∈chartIdeal π ρ I:=chart_mem hm
 rw[map_sub,map_mul,map_mul,map_mul] at hs
 exact(sub_add_cancel _ _:ρ x*ρ b*ρ w-ρ v*ρ a+ρ v*ρ a=_ ) ▸
  (Submodule.add_mem_sup hs (Ideal.mem_span_singleton.mpr ⟨ρ v,mul_comm _ _⟩))
end
/- AtlasTesting71 -/
section
variable[Finite ξ]
theorem chart_step(c:ChartAt π ρ P)(I:Ideal A){t:ℕ}(hg:chartOrder π ρ g t)(m:ℕ):
  localSize (chartIdeal π ρ I) 0 (m+t) ≤
   localSize (chartIdeal π ρ (I⊔Ideal.span {g})) 0 (m+t) +
   localSize (chartIdeal π ρ (I.colon {g})) 0 m:=by
 obtain⟨a,b,h,hg⟩:=hg
 refine(local_step _ _ _ 0 m t (chart_colon I h) hg).trans (Nat.add_le_add ?_ le_rfl)
 have he:chartIdeal π ρ (I⊔Ideal.span {g})⊔D (m+t+1) ≤
   chartIdeal π ρ I⊔Ideal.span {ρ a}⊔D (m+t+1):=
  sup_le (chart_cut c I h _) le_sup_right
 exact LinearMap.finrank_le_finrank_of_surjective
  (f:=(Ideal.Quotient.factorₐ F he).toLinearMap) (Ideal.Quotient.factor_surjective he)
omit [Finite ξ] in
theorem chart_zero_order(c:ChartAt π ρ P)(g:A):chartOrder π ρ g 0:=by
 obtain⟨a,b,h⟩:=c.cover g
 exact⟨a,b,h,by rw[thick_at_zero,pow_zero,Ideal.one_eq_top];trivial⟩
omit [Finite ξ] in
theorem chart_one_order(c:ChartAt π ρ P)(hg:g∈P):chartOrder π ρ g 1:=by
 obtain⟨a,b,h⟩:=c.cover g
 refine⟨a,b,h,(c.atPoint a).mp ?_⟩
 rw[h.1]
 exact P.mul_mem_right _ hg
omit [Finite ξ] in
theorem chart_off(c:ChartAt π ρ P)(hp:P.IsPrime)(h:¬ I≤P):
  tangent (chartIdeal π ρ I)= ⊤ := by
 obtain⟨g,hg,hn⟩:=IsConcreteLE.not_le_iff_exists.mp h
 obtain⟨a,b,h⟩:=c.cover g
 have ha:ρ a∉D 1:=by
  rw[←c.atPoint,h.1]
  exact fun he=>((c.atPoint b).not.mpr h.2) ((hp.mem_or_mem he).resolve_left hn)
 apply(Ideal.eq_top_iff_one _).mpr
 intro i
 rw[←thick_at_zero]
 apply local_unit ha (m:=i) le_sup_right
 apply Ideal.mem_sup_left
 apply Ideal.mul_mem_left
 apply chart_mem
 rw[h.1]
 exact I.mul_mem_right _ hg
variable[Finite σ]
def ChartAt.test(c:ChartAt π ρ P)(hp:P.IsPrime)(d:ℕ)
  (hd:dim (tangent (chartIdeal π ρ P))≤dim P+d):JetTest σ k where
 center:=P
 prime:=hp
 extra:=d
 rank:=fun I=>localSize (chartIdeal π ρ I) 0
 poly:=fun I=>affineHilbertPolynomial (tangent (chartIdeal π ρ I))
 formula:=fun _=>germ_eventual _
 base:=hd
 off:=fun _ h=>by rw[chart_off c hp h,affineHilbertPolynomial_top]
 split:=fun I g m=>chart_step c I (chart_zero_order c g) m
 order:=chartOrder π ρ
 first:=fun _ h=>chart_one_order c h
 cut:=by
  intro I g t ho m
  refine(chart_step c I ho m).trans (Nat.add_le_add le_rfl ?_)
  have he:chartIdeal π ρ I⊔D (m+1)≤chartIdeal π ρ (I.colon {g})⊔D (m+1):=
   sup_le_sup (Ideal.map_mono (Ideal.comap_mono Ideal.le_colon)) le_rfl
  exact LinearMap.finrank_le_finrank_of_surjective
   (f:=(Ideal.Quotient.factorₐ F he).toLinearMap) (Ideal.Quotient.factor_surjective he)
end
end
/- AtlasTransverse71 -/
section
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable{I J:Ideal (MvPolynomial σ k)}{f g:MvPolynomial σ k}{n:ℕ}
theorem monomial_vanish(d:σ →₀ ℕ)(a:k){i:σ}
  (h : «X» i ^ n ∈ I) (hd : n ≤ d i) :
  monomial d a∈I:=by
 have he:Finsupp.single i n≤d:=Finsupp.single_le_iff.mpr hd
 have hm:=I.mul_mem_left (monomial (d-Finsupp.single i n) a) h
 rwa[ X_pow_eq_monomial,monomial_mul_monomial,mul_one,tsub_add_cancel_of_le he] at hm
theorem quotient_cap (I : Ideal R) (w : σ → ℕ) (h : ∀ i, «X» i ^ w i ∈ I)
  [Fintype σ]:finrank k (R ⧸ I)≤ ∏i,w i:=by
 let s:={d:σ →₀ ℕ | ∀i,d i<w i}
 let r:s→ ∀i,Fin (w i):=fun d i=>⟨_,d.property i⟩
 have hr:Function.Injective r:=fun _ _ he=>
  Subtype.ext (Finsupp.ext fun i=>congrArg Fin.val (congrFun he i))
 let _:=Fintype.ofInjective r hr
 let V:=restrictSupport k s
 let a:=(Ideal.Quotient.mkₐ k I).toLinearMap.domRestrict V
 have ha:Function.Surjective a:=by
  intro y
  obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective y
  induction p using MvPolynomial.induction_on' with
  | monomial u b=>
   by_cases he:u∈s
   · exact⟨⟨monomial u b,(monomial_mem_restrictSupport k).mpr (.inl he)⟩,rfl⟩
   change ¬ ∀i,u i<w i at he
   obtain⟨i,hi⟩:=not_forall.mp he
   exact⟨0,by rw[map_zero,Ideal.Quotient.eq_zero_iff_mem.mpr
    (monomial_vanish u b (h i) (le_of_not_gt hi))]⟩
  | add p q hp hq=>
   obtain⟨u,hu⟩:=hp
   obtain⟨v,hv⟩:=hq
   exact⟨u+v,by rw[map_add,hu,hv,map_add]⟩
 have:Module.Finite k V:=Module.Finite.of_basis (basisRestrictSupport k s)
 refine(LinearMap.finrank_le_finrank_of_surjective ha).trans ?_
 unfold V
 rw[finrank_eq_card_basis (basisRestrictSupport k s)]
 simpa using Fintype.card_le_of_injective r hr
theorem local_zero_step(I:Ideal R)(i:σ):
  localSize I 0 0 = localSize (I ⊔ Ideal.span {«X» i}) 0 0 := by
 have hi : «X» i ∈ thick (0 : σ → k) 1 := thick_one.mpr (by simp)
 have ha : Ideal.span {«X» i} ≤ thick (0 : σ → k) 1 :=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hi)
 rw[localSize,localSize,sup_assoc,sup_eq_right.mpr ha]
def via (I : Ideal R) (s : Finset σ) := I ⊔ Ideal.span («X» '' (s : Set σ))
variable[Finite σ]
theorem local_via(I:Ideal R)(s:Finset σ){C₀:ℕ}
  (h:∀n,localSize (via I s) 0 n≤C₀):
  ∀n,localSize I 0 n≤C₀*(n+s.card).choose s.card:=by
 induction s using Finset.induction_on generalizing I with
 | empty=>simpa[via] using h
 | @insert i s hi ih=>
  have he : via I (insert i s) = via (I ⊔ Ideal.span {«X» i}) s := by
   simp[via,Ideal.span_insert,sup_assoc]
  rw[he] at h
  have ht:=ih _ h
  rw[card_insert_of_notMem hi]
  intro n
  induction n with
  | zero=>
   rw[local_zero_step I i]
   simpa using ht 0
  | succ n hn=>
   have hg : «X» i ∈ thick (0 : σ → k) 1 := thick_one.mpr (by simp)
   apply(local_step I I _ 0 n 1 Ideal.le_colon hg).trans
   rw[←Nat.add_assoc,Nat.choose_succ_succ (n+1+s.card) s.card,mul_add,
    show n+1+s.card=n+(s.card+1) by omega]
   exact Nat.add_le_add (by simpa only[show n+1+s.card=n+(s.card+1) by omega] using ht (n+1)) hn
omit [Finite σ] in
theorem local_replace{B:Ideal R}(h:B≤I⊔M*B)(m:ℕ):
  B≤I⊔M^m:=by
 induction m with
 | zero=>rw[pow_zero,Ideal.one_eq_top,sup_top_eq];exact le_top
 | succ n ih=>
  refine h.trans (sup_le le_sup_left ((mul_le_mul_right ih M).trans ?_))
  rw[Ideal.mul_sup,pow_succ']
  exact sup_le_sup (Ideal.mul_le_right) le_rfl
def weightedVars(k:Type*)[Field k](w:σ→ℕ):=
 Ideal.span (Set.range (fun i : σ => («X» i : R)^w i))
omit [Finite σ] in
theorem transverse{w:σ→ℕ}(I:Ideal R)(s:Finset σ)
  (h:weightedVars k w≤via I s⊔M*weightedVars k w)[Fintype σ]:
  ∀n,localSize I 0 n≤(∏i,if i∈s then 1 else w i)*(n+s.card).choose s.card:=by
 apply local_via
 intro n
 unfold localSize
 rw[thick_at_zero]
 apply quotient_cap
 intro i
 by_cases hi:i∈s
 · simp only[hi,ite_true,pow_one]
   exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨i,hi,rfl⟩))
 · simp only[hi,ite_false]
   exact local_replace h (n+1) (Ideal.subset_span ⟨i,rfl⟩)
open Filter
theorem local_cmp(I:Ideal R){d b:ℕ}
  (h:∀n,localSize I 0 n≤b*(n+d).choose d):
  dim (tangent I)≤d∧localCost I d≤b:=by
 let Q:=(⊥ : Ideal (MvPolynomial (Fin d) k))
 let F:=Polynomial.C (b:ℚ)*affineHilbertPolynomial Q
 have he:∀ᶠ m:ℕ in atTop,(affineHilbertPolynomial (tangent I)).eval (m:ℚ)≤F.eval (m:ℚ):=by
  filter_upwards [germ_eventual I,eventually_eval_affineHilbertPolynomial Q] with m hm hx
  rw[hm,show F=_*_ from rfl,Polynomial.eval_mul,Polynomial.eval_C,hx]
  simpa only[Q,affineHilbertFunction_bot,Nat.card_fin,Nat.cast_mul] using
   (Nat.cast_le (α:=ℚ)).mpr (h m)
 have hq:dim Q=d:=by simp[dim,Q]
 have hf:F.natDegree≤d:=(Polynomial.natDegree_C_mul_le _ _).trans hq.le
 have hi:=(Polynomial.natDegree_le_of_eventually_eval_natCast_le
  (eventually_eval_affineHilbertPolynomial_nonneg _) he).1.trans hf
 refine⟨hi,?_⟩
 have hc:=Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hi hf he
 unfold localCost cost
 have hu:cost Q d=1:=by
  have hh:=cost_at_dim Q
  rw[hq] at hh
  exact hh.trans affineDegree_bot
 unfold cost at hu
 unfold F at hc
 rw[Polynomial.coeff_C_mul] at hc
 exact(mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg d.factorial)).trans
  (by rw[mul_left_comm,hu,mul_one])
end
end Atlas71
end
section
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
section
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable{σ K L:Type} [Field K][Field L][Algebra K L]
local notation "A" => MvPolynomial σ K
variable{w:σ→ℕ}{d:σ →₀ ℕ}{f g:MvPolynomial σ K}{s t:ℕ}
variable{I J:Ideal (MvPolynomial σ K)}{δ:MvPolynomial σ K →ₐ[K] L}
/- AtlasSpread71 -/
section
variable[Fintype σ]
def grow(w:σ→ℕ)(d:σ →₀ ℕ):σ →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm fun i=>d i*w i
@[simp] theorem grow_apply (w:σ→ℕ) (d:σ →₀ ℕ) (i:σ):grow w d i=d i*w i:=rfl
theorem grow_injective(hw:∀i,0<w i):Function.Injective (grow w):=by
 intro a b h
 ext i
 exact Nat.eq_of_mul_eq_mul_right (hw i) (congrArg (fun d:σ →₀ ℕ=>d i) h)
theorem grow_degree(w:σ→ℕ)(d:σ →₀ ℕ):
  (grow w d).degree=Finsupp.weight w d:=by
 simp[Finsupp.degree_eq_sum,Finsupp.weight_eq_sum]
def spread(w:σ→ℕ)(K:Type)[Field K]:=
 aeval (R:=K) (fun i => («X» i : MvPolynomial σ K)^w i)
theorem spread_monomial(w:σ→ℕ)(c:K)(d:σ →₀ ℕ):
  spread w K (monomial d c)=monomial (grow w d) c:=by
 induction d using Finsupp.induction with
 | zero=>
  rw[show grow w 0=0 by ext;simp,monomial_zero']
  exact AlgHom.commutes _ _
 | single_add i n d _ _ ih=>
  have he:grow w (Finsupp.single i n+d)=grow w d+Finsupp.single i (w i*n):=by
   ext j
   by_cases h:j=i
   · subst j;simp;ring
   · simp[h,Ne.symm h]
  rw[he,add_comm (Finsupp.single i n),monomial_add_single,monomial_add_single,
   map_mul,map_pow,ih,show spread w K («X» i) = «X» i ^ w i from aeval_X _ _,pow_mul]
theorem spread_read(hw:∀i,0<w i)(f:A)(d:σ →₀ ℕ):
  (spread w K f).coeff (grow w d)=f.coeff d:=by
 conv=>lhs;rw[as_sum f,map_sum,coeff_sum]
 simp_rw [spread_monomial,coeff_monomial,(grow_injective hw).eq_iff]
 rw[sum_ite_eq']
 split
 · rfl
 · exact(notMem_support_iff.mp (by assumption)).symm
theorem spread_thick(hw:∀i,0<w i)(f:A)(t:ℕ):
  spread w K f∈thick 0 t↔ ∀d∈f.support,t≤Finsupp.weight w d:=by
 rw[thick_at_zero,mem_pow_idealOfVars_iff]
 constructor
 · intro h d hd
   rw[←grow_degree]
   exact h _ (mem_support_iff.mpr (by rwa[spread_read hw,←mem_support_iff]))
 · intro h d hd
   rw[as_sum f,map_sum] at hd
   obtain⟨a,ha,hn⟩:=mem_biUnion.mp (support_sum hd)
   rw[spread_monomial,mem_support_iff,coeff_monomial] at hn
   split at hn
   · subst d;rw[grow_degree];exact h a ha
   · contradiction
end
/- AtlasAtPoint71 -/
section
local notation "Germ" => MvPolynomial σ L
variable{a b:MvPolynomial σ K}
def displacement(δ:A →ₐ[K] L):A →+* Germ:=
 (around (atImage δ)).toRingHom.comp (original L)
def branch(δ:A →ₐ[K] L)(w:σ→ℕ):A →+* Germ:=
 (spread w L).toRingHom.comp (displacement δ)
def orderAt(δ:A →ₐ[K] L)(w:σ→ℕ)(f:A):=
 lowest w (displacement δ f)
theorem displacement_inj(δ:A →ₐ[K] L):Function.Injective (displacement δ):=
 (around_injective _).comp (MvPolynomial.map_injective _ (algebraMap K L).injective)
theorem displacement_zero(δ:A →ₐ[K] L)(f:A):
  (displacement δ f).coeff 0=δ f:=
 (around_eval _ _).trans (image_eval δ f)
theorem branch_X(δ:A →ₐ[K] L)(w:σ→ℕ)(j:σ):
  branch δ w («X» j) = C (δ («X» j)) + «X» j ^ w j := by
 simp[branch,displacement,spread,original,around,atImage]
theorem branch_C(δ:A →ₐ[K] L)(w:σ→ℕ)(a:K):
  branch δ w (C a)=C (algebraMap K L a):=by
 simp[branch,displacement,spread,original,around,atImage]
theorem branch_eval(δ:A →ₐ[K] L)(hw:∀i,0<w i)(f:A):
  aeval (0:σ→ L) (branch δ w f)=δ f:=by
 induction f using MvPolynomial.induction_on with
 | C a=>rw[branch_C,aeval_C];exact(δ.commutes a).symm
 | add f g hf hg=>rw[map_add,map_add,hf,hg,map_add]
 | mul_X f i hf=>
  rw[map_mul,map_mul,hf,branch_X,map_add,map_pow,aeval_X,Pi.zero_apply,
   zero_pow (hw i).ne',add_zero,aeval_C,map_mul];rfl
theorem branch_first(hw:∀i,0<w i):
  branch δ w f∈thick 0 1↔δ f=0:=by
 rw[thick_one,branch_eval δ hw]
theorem orderAt_mul(δ:A →ₐ[K] L)(w:σ→ℕ)(hf:f≠0)(hg:g≠0):
  orderAt δ w (f*g)= orderAt δ w f+orderAt δ w g:=by
 unfold orderAt
 rw[map_mul,lowest_mul w ((map_ne_zero_iff _ (displacement_inj δ)).mpr hf)
  ((map_ne_zero_iff _ (displacement_inj δ)).mpr hg)]
theorem orderAt_iff(hf:f≠0):
  t≤orderAt δ w f↔WOrd w (atImage δ) (original L f) t:=
 (WOrd.iff_lowest ((map_ne_zero_iff (original L) (MvPolynomial.map_injective _
  (algebraMap K L).injective)).mpr hf)).symm
theorem orderAt_off(w:σ→ℕ)(h:δ f≠0):orderAt δ w f=0:=by
 have h₀:f≠0:=fun he=>h (by simp[he])
 exact Nat.eq_zero_of_not_pos fun ht=>h ((image_eval δ f).symm.trans
  (((orderAt_iff (δ:=δ) (w:=w) h₀).mp le_rfl).vanish ht))
variable[Fintype σ]
theorem branch_thick(hw:∀i,0<w i):
  branch δ w f∈thick 0 t↔WOrd w (atImage δ) (original L f) t:=
 spread_thick hw _ _
theorem branch_cost(hw:∀i,0<w i)(hf:f≠0):
  branch δ w f∈thick 0 t↔t≤orderAt δ w f:=
 (branch_thick hw).trans (orderAt_iff hf).symm
theorem branch_pos(hw:∀i,0<w i)(hf:f≠0):
  0<orderAt δ w f↔δ f=0:=
 ((branch_cost (t:=1) hw hf).symm.trans (branch_first hw))
end
end
section
open Finset MvPolynomial Koala73.Geometry Module
open scoped Classical
/- AtlasProjectBound71 -/
section
variable{σ τ ι K:Type} [Field K][Fintype τ][Fintype ι]
variable(e:(τ ⊕ ι) ≃ σ)
variable{A:ι→ℕ}{F:Set (σ →₀ ℕ)}{H:Set (τ →₀ ℕ)}
variable{V:Submodule K (MvPolynomial σ K)}{f:MvPolynomial σ K}
theorem projection_bound(ord:MonomialOrder τ)[Module.Finite K V]
  (h:∀d∈F,omitExp e d∈cubeSet A)(hv:V≤restrictSupport K F):
  finrank K V≤finrank (Param K ι) (liftSystem (Param K ι) (generic e K) V) *
   ∏i,(A i+1):=by
 let E:=Param K ι
 let π:=generic e K
 let W:=liftSystem (Param K ι) π V
 let S:=pivots ord W
 choose f hf hn he using fun j:S=>show ∃p∈W,p≠0∧ord.degree p=j.val from j.property
 have:Module.Finite (Param K ι) W:=change_finite _ _
 have li:LinearIndependent (Param K ι) (fun i=>(⟨f i,hf i⟩:W)):=(distinct_leaders ord f hn (by
  intro a b hab;simp only[he] at hab;exact Subtype.ext hab)).codRestrict W hf
 have hfin:Finite S:=li.finite
 let _:=Fintype.ofFinite S
 let D:=(cube K A).map (coeffMap K ι).toLinearMap
 have:Module.Finite K (cube K A):=(cube_good K A).2
 have hD:finrank K D≤ ∏i,(A i+1):=by
  rw[←cube_rank K]
  exact Submodule.finrank_map_le _ _
 let r:V →ₗ[K] (S→D):=
  { toFun:=fun p j=>⟨(π p.val).coeff j.val,generic_right_mem e h (hv p.property) _⟩
    map_add':=by intro p q;funext j;apply Subtype.ext;simp
    map_smul':=by intro c p;funext j;apply Subtype.ext;simp }
 have hr:Function.Injective r:=by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro p hp
  apply Subtype.ext
  change p.val=0
  by_contra hn'
  have hm:=(map_ne_zero_iff π (generic_injective e K)).mpr hn'
  have hs:ord.degree (π p.val)∈S:=⟨_,change_mem (Param K ι) π p.property,hm,rfl⟩
  exact ord.coeff_degree_ne_zero_iff.mpr hm
   (congrArg Subtype.val (congrFun hp ⟨_,hs⟩))
 have hu:=LinearMap.finrank_le_finrank_of_injective hr
 simpa only[finrank_pi_fintype,sum_const,card_univ,smul_eq_mul] using!
  (show finrank K V≤Fintype.card S*finrank K D from by
    simpa[finrank_pi_fintype] using hu).trans (Nat.mul_le_mul li.fintype_card_le_finrank hD)
end
/- AtlasAligned71 -/
section
variable{σ τ ι κ ν K:Type} [Field K][Fintype τ][Fintype κ][Fintype ν][Fintype ι]
variable{E:(Fin 3 ⊕ ι) ≃ σ}{F:(Fin 3 ⊕ κ) ≃ τ}{e:(τ ⊕ ν) ≃ σ}
variable{j:(κ ⊕ ν) ≃ ι}{A:ι→ℕ}{D w:ℕ}
variable{V:Submodule K (MvPolynomial σ K)}
structure Aligned(E:(Fin 3 ⊕ ι) ≃ σ) (F:(Fin 3 ⊕ κ) ≃ τ)
  (e:(τ ⊕ ν) ≃ σ)(j:(κ ⊕ ν) ≃ ι):Prop where
 jet:∀i,e (.inl (xSlot F i))=xSlot E i
 seed:∀i,e (.inl (seedSlot F i))=seedSlot E (j (.inl i))
 param:∀i,e (.inr i)=seedSlot E (j (.inr i))
def rest(j:(κ ⊕ ν) ≃ ι)(A:ι→ℕ):=fun i=>A (j (.inl i))
def gone(j:(κ ⊕ ν) ≃ ι)(A:ι→ℕ):=fun i=>A (j (.inr i))
theorem Aligned.keep_mem(h:Aligned E F e j)(d:σ →₀ ℕ)(hd:d∈box E D w A):
  keep e d∈box F D w (rest j A):=by
 simp only[box,Set.mem_setOf_eq,keep_at,h.jet,h.seed,rest]
 exact⟨hd.1,hd.2.1,fun _=>hd.2.2 _⟩
theorem Aligned.omit_mem(h:Aligned E F e j)(d:σ →₀ ℕ)(hd:d∈box E D w A):
  omitExp e d∈cubeSet (gone j A):=by
 intro i
 rw[omit_at,h.param]
 exact hd.2.2 _
theorem Aligned.box_le(h:Aligned E F e j)(hv:V≤boxSpace E K D w A):
  liftSystem (Param K ν) (generic e K) V≤boxSpace F (Param K ν) D w (rest j A):=
 generic_left_le e h.keep_mem hv
theorem Aligned.box_eq(h:Aligned E F e j)(K:Type)[Field K](D w:ℕ)(A:ι→ℕ):
  liftSystem (Param K ν) (generic e K) (boxSpace E K D w A) =
  boxSpace F (Param K ν) D w (rest j A):=by
 refine le_antisymm (h.box_le le_rfl) (generic_lift_le e ?_)
 intro a ha
 let _:=Fintype.ofEquiv (τ ⊕ ν) e
 let d:σ →₀ ℕ:=Finsupp.equivFunOnFinite.symm fun x=>
  Sum.elim (fun k=>a k) (fun _=>0) (e.symm x)
 have hl (k:τ):d (e (.inl k))=a k:=by
  change Sum.elim _ _ (e.symm _)=_
  simp
 have hr (k:ν):d (e (.inr k))=0:=by
  change Sum.elim _ _ (e.symm _)=_
  simp
 refine⟨d,?_,Finsupp.ext hl,Finsupp.ext hr⟩
 refine⟨?_,?_,?_⟩
 · simp only[←h.jet,hl];exact ha.1
 · simp only[←h.jet,hl];exact ha.2.1
 · intro i
   obtain⟨k,rfl⟩:=j.surjective i
   cases k with
   | inl k=>rw[←h.seed,hl];exact ha.2.2 _
   | inr k=>rw[←h.param,hr];exact Nat.zero_le _
theorem Aligned.rank(h:Aligned E F e j)(ord:MonomialOrder τ)
  [Module.Finite K V](hv:V≤boxSpace E K D w A):
  finrank K V≤(∏i,(gone j A i+1)) *
   finrank (Param K ν) (liftSystem (Param K ν) (generic e K) V):=by
 rw[mul_comm]
 exact projection_bound e ord h.omit_mem hv
theorem prod_split(j:(κ ⊕ ν) ≃ ι)(A:ι→ℕ):
  (∏i,(A i+1))=(∏i,(gone j A i+1)) * ∏i,(rest j A i+1):=by
 rw[←Equiv.prod_comp j (fun i=>A i+1),Fintype.prod_sum_type,mul_comm]
 rfl
end
/- AtlasData71 -/
section
variable{σ ι K:Type} [Field K][Fintype σ][Fintype ι]
variable{E:(Fin 3 ⊕ ι) ≃ σ}{A:ι→ℕ}{d:ℕ→ℕ}{n:ℕ}{R:ℚ}
variable{V:Submodule K (MvPolynomial σ K)}
def ratio(d:ℕ→ℕ)(i:ℕ):ℚ:=d i/(d 0:ℚ)
structure LayerData(E:(Fin 3 ⊕ ι) ≃ σ) (A:ι→ℕ) (V:Submodule K (MvPolynomial σ K))
  (n:ℕ)(R:ℚ)(d:ℕ→ℕ):Prop where
 size:Fintype.card σ=n
 large:2≤n
 volume:d 0=n.factorial*(14448^2*73576*∏i,(A i+1))
 stage:Stage (paddedBox E K A) (enlarge V) ⊥ n d
 second:IndexTwo (paddedBox E K A) (n-2)
 sub:enlarge V≤paddedBox E K A
 pos:enlarge V≠ ⊥
 step:∀i,i+1≤n→ ratio d (i+1)≤ratio d i
 hodge:∀i,i+2≤n→ ratio d i*ratio d (i+2)≤ratio d (i+1)^2
 bound:R≤ratio d n
variable[Infinite K]
theorem data_exists(ord:MonomialOrder σ)(hcard:Fintype.card σ=n)
  (hv:V≤boxSpace E K 88021 28892 A)(hn:V≠ ⊥)
  (hr:R≤6*(finrank K V:ℚ)/(92151602049024*∏i,((A i:ℚ)+1))):
  ∃d,LayerData E A V n R d:=by
 subst n
 let φ:=coeffMap K σ
 have m:RationalModel φ:=fraction_model K σ
 let G:=geometry E ord m hv hn
 have H:=prepared E m hv G rfl
 have hh:2≤Fintype.card σ:=by
  rw[←Fintype.card_congr E,Fintype.card_sum,Fintype.card_fin];omega
 have hs:enlarge V≤paddedBox E K A:=
  box_enlarge E hv Dp Dp (fun _=>le_rfl)
 have:=H.good.2
 have:=H.finite
 have:Module.Finite K (ambient E φ A):=by
  unfold ambient
  infer_instance
 have:Module.Finite K (scaled φ (enlarge V) G.c):=by unfold scaled;infer_instance
 refine⟨G.p.d,rfl,hh,G.volume,H,prepared_index E m G (by omega),hs,?_,
  G.p.step,G.p.norm_index,hr.trans G.bound⟩
 intro h
 have h₁:=G.p.sys.oneB
 simp[scaled,h] at h₁
omit [Infinite K] in
theorem LayerData.unit(p:LayerData E A V n R d):ratio d 0=1:=
 div_self (by exact_mod_cast (p.stage.positive 0 (Nat.zero_le _)).ne')
omit [Infinite K] in
def LayerData.three(p:LayerData E A V 3 R d):Iris71.Residual3 R where
 r₁:=ratio d 1
 r₂:=ratio d 2
 r₃:=ratio d 3
 bound:=(p.step 0 Dp).trans_eq p.unit
 step₂:=p.step 1 Dp
 step₃:=p.step 2 Dp
 rank:=p.bound
 hodge₁:=by simpa only[p.unit,one_mul] using p.hodge 0 Dp
 hodge₂:=p.hodge 1 Dp
omit [Infinite K] in
def LayerData.four(p:LayerData E A V 4 R d):Iris71.Residual4 R where
 r₁:=ratio d 1
 r₂:=ratio d 2
 r₃:=ratio d 3
 r₄:=ratio d 4
 bound:=(p.step 0 Dp).trans_eq p.unit
 step₂:=p.step 1 Dp
 step₃:=p.step 2 Dp
 step₄:=p.step 3 Dp
 rank:=p.bound.trans (p.step 3 Dp)
 rank₄:=p.bound
 hodge₁:=by simpa only[p.unit,one_mul] using p.hodge 0 Dp
 hodge₂:=p.hodge 1 Dp
 hodge₃:=p.hodge 2 Dp
end
/- AtlasFrame71 -/
section
variable{σ τ ι κ ν K:Type} [Field K][Fintype τ][Fintype κ][Fintype ν][Fintype ι]
variable{E:(Fin 3 ⊕ ι) ≃ σ}{F:(Fin 3 ⊕ κ) ≃ τ}{e:(τ ⊕ ν) ≃ σ}
variable{j:(κ ⊕ ν) ≃ ι}{A:ι→ℕ}{D w:ℕ}
variable{V:Submodule K (MvPolynomial σ K)}
variable[Fintype σ][Infinite K]{n:ℕ}{R:ℚ}
theorem Aligned.data(h:Aligned E F e j)(ord:MonomialOrder τ)
  (hcard:Fintype.card τ=n)[Module.Finite K V]
  (hv:V≤boxSpace E K 88021 28892 A)(hp:0<R)
  (hr:R≤6*(finrank K V:ℚ)/(92151602049024*∏i,((A i:ℚ)+1))):
  ∃d,LayerData F (rest j A) (liftSystem (Param K ν) (generic e K) V) n R d:=by
 have:Infinite (Param K ν):=Infinite.of_injective _ (algebraMap K (Param K ν)).injective
 let W:=liftSystem (Param K ν) (generic e K) V
 have hc:=h.rank ord hv
 let b:= ∏i,(gone j A i+1)
 have hb:0<(b:ℚ):=by exact_mod_cast (show 0<b from Finset.prod_pos fun i _=>Nat.succ_pos _)
 have he:(∏i,((A i:ℚ)+1))=(b:ℚ) * ∏i,((rest j A i:ℚ)+1):=by
  exact_mod_cast prod_split j A
 rw[he] at hr
 have hq:(finrank K V:ℚ)≤(b:ℚ)*finrank (Param K ν) W:=by exact_mod_cast hc
 have hw:R≤6*(finrank (Param K ν) W:ℚ) /
   (92151602049024 * ∏i,((rest j A i:ℚ)+1)):=by
  refine hr.trans ?_
  rw[mul_left_comm (92151602049024:ℚ),div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply(div_le_iff₀ hb).mpr
  linarith only[hq]
 refine data_exists ord hcard (h.box_le hv) ?_ hw
 intro hz
 change W= ⊥ at hz
 rw[hz,finrank_bot,Nat.cast_zero,mul_zero,zero_div] at hw
 exact not_lt_of_ge hw hp
end
end
section
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable{σ K L τ F:Type} [Field K][Field L][Algebra K L][Field F][Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable{w:σ→ℕ}{s t:ℕ}
variable{f g:MvPolynomial σ K}{x y:MvPolynomial τ F}
variable{I:Ideal (MvPolynomial σ K)}{J:Ideal (MvPolynomial τ F)}
variable{δ:MvPolynomial σ K →ₐ[K] L}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{ρ:MvPolynomial σ K →+* MvPolynomial σ L}
/- AtlasPass71 -/
section
theorem rep_mul(ha:ρ f∉thick 0 1)(hb:ρ g∉thick 0 1):ρ (f*g)∉thick 0 1:=by
 rw[thick_one] at ha hb ⊢
 rw[map_mul,map_mul]
 exact mul_ne_zero ha hb
def orderIdeal(π:A →+* B)(ρ:A →+* Germ)(hc:ChartAt π ρ J)(t:ℕ):Ideal B where
 carrier:={x | chartOrder π ρ x t}
 zero_mem':=⟨0,1,⟨by simp,by rw[thick_one];simp⟩,by simp⟩
 add_mem':=by
  rintro x y ⟨a,b,⟨hx,hb⟩,ha⟩ ⟨c,d,⟨hy,hd⟩,he⟩
  refine⟨a*d+c*b,b*d,⟨?_,rep_mul hb hd⟩,?_⟩
  · rw[map_add,map_mul,map_mul,hx,hy,map_mul];ring
  · rw[map_add,map_mul,map_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ he)
 smul_mem':=by
  rintro y x ⟨a,b,⟨hx,hb⟩,ha⟩
  obtain⟨c,d,hy,hd⟩:=hc.cover y
  refine⟨c*a,d*b,⟨?_,rep_mul hd hb⟩,?_⟩
  · rw[smul_eq_mul,map_mul,map_mul,hx,hy];ring
  · rw[map_mul]
    exact Ideal.mul_mem_left _ _ ha
theorem chart_direct(π:A →+* B)(h:ρ f∈thick 0 t):chartOrder π ρ (π f) t:=
 ⟨f,1,⟨by simp,by rw[thick_one];simp⟩,h⟩
theorem chart_onto(hc:ChartAt π.toRingHom ρ J){V:Submodule K A}
  (hv:∀f∈V,ρ f∈thick 0 t):
  hull (enlarge (liftSystem F π V))≤orderIdeal π.toRingHom ρ hc t:=by
 let S:=orderIdeal π.toRingHom ρ hc t
 have h:liftSystem F π V≤S.restrictScalars F:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨f,hf,rfl⟩
  exact chart_direct π.toRingHom (hv f hf)
 apply Ideal.span_le.mpr
 exact show enlarge (liftSystem F π V)≤S.restrictScalars F from
  enlarge_le (fun f hf e _=>S.mul_mem_right _ (h hf))
theorem chart_above(hc:ChartAt π.toRingHom ρ J)(hp:J.IsPrime)
  (h:x∈orderIdeal π.toRingHom ρ hc t)(ht:0<t):x∈J:=by
 obtain⟨a,b,⟨ha,hb⟩,hx⟩:=h
 have hu:=(hc.atPoint a).mpr (show ρ a∈thick 0 1 from by
  rw[thick_at_zero] at hx ⊢
  exact Ideal.pow_le_pow_right ht hx)
 rw[ha] at hu
 exact(hp.mem_or_mem hu).resolve_right ((hc.atPoint b).not.mpr hb)
def Restriction(π:A →ₐ[K] B):Prop:=
 Function.Injective π∧ ∀x, ∃a b,π a=x*π b∧IsUnit (π b)
theorem restricted{ι:Type}(e:(τ ⊕ ι) ≃ σ)(K:Type)[Field K]:
  Restriction (generic e K):=⟨generic_injective e K,generic_cover e⟩
theorem restriction_id(σ K:Type)[Field K]:
  Restriction (AlgHom.id K (MvPolynomial σ K)):=
 ⟨fun _ _ h=>h,fun x=>⟨x,1,by simp⟩⟩
theorem Restriction.chart(h:Restriction π)(hw:∀i,0<w i)(hj:J.IsPrime)
  (hδ:RingHom.ker δ=J.comap π):
  ChartAt π.toRingHom (branch δ w) J:=by
 have hx (x:A):π.toRingHom x∈J↔branch δ w x∈thick 0 1:=by
  rw[branch_first hw,←RingHom.mem_ker,hδ]
  rfl
 refine⟨fun x=> ?_,hx⟩
 obtain⟨a,b,ha,hb⟩:=h.2 x
 exact⟨a,b,ha,(hx b).not.mp (fun he=>hj.ne_top (Ideal.eq_top_of_isUnit_mem _ he hb))⟩
end
section
variable[Fintype σ]{N:Net K σ}
/- AtlasSight71 -/
section
theorem order_quotient(hπ:Restriction π)(hw:∀i,0<w i)
  (hc:ChartAt π.toRingHom (branch δ w) J)(hf:f≠0)
  (h:chartOrder π.toRingHom (branch δ w) (π f*x) t):
  chartOrder π.toRingHom (branch δ w) x (t-orderAt δ w f):=by
 obtain⟨a,b,hx⟩:=hc.cover x
 refine⟨a,b,hx,?_⟩
 by_cases ha:a=0
 · simp[ha]
 obtain⟨c,d,⟨h₁,h₂⟩,h₃⟩:=h
 have hd:δ d≠0:=(branch_first hw).not.mp h₂
 have hd':d≠0:=by rintro rfl;exact hd (map_zero _)
 have he:a*f*d=c*b:=by
  apply hπ.1
  simp only[AlgHom.toRingHom_eq_coe,RingHom.coe_coe] at hx h₁
  have hx':π a=x*π b:=hx.1
  rw[map_mul,map_mul,map_mul,hx',h₁]
  ring
 have hm:branch δ w (a*f*d)∈thick 0 t:=by
  rw[he,map_mul];exact Ideal.mul_mem_right _ _ h₃
 rw[branch_cost hw (mul_ne_zero (mul_ne_zero ha hf) hd'),
  orderAt_mul _ _ (mul_ne_zero ha hf) hd',orderAt_mul _ _ ha hf,orderAt_off _ hd] at hm
 rw[branch_cost hw ha];omega
theorem Net.branch_hull(N:Net K σ)(hc:ChartAt π.toRingHom (branch δ N.w) J)
  {p:ℕ} [CharP L p](ha:N.Valid p)(ht:t≤N.T):
  hull (enlarge (liftSystem F π (N.V t))) ≤
   orderIdeal π.toRingHom (branch δ N.w) hc (t-N.top (RingHom.ker δ)):=
 chart_onto hc fun _ hf=>(branch_thick N.bound).mpr (N.order δ ha ht hf)
theorem Net.branch_discount(N:Net K σ)(hπ:Restriction π)
  (hc:ChartAt π.toRingHom (branch δ N.w) J)
  {p:ℕ} [CharP L p](ha:N.Valid p)(ht:t≤N.T)(hf:f≠0)
  (he:π f=x*y):
  hull (discount (enlarge (liftSystem F π (N.V t))) x) ≤
   orderIdeal π.toRingHom (branch δ N.w) hc (t-N.top (RingHom.ker δ)-orderAt δ N.w f):=by
 apply Ideal.span_le.mpr
 intro g hg
 apply order_quotient hπ N.bound hc hf
 rw[he,mul_right_comm]
 exact Ideal.mul_mem_right _ _ (N.branch_hull hc ha ht (Ideal.subset_span
  (show x*g∈enlarge (liftSystem F π (N.V t)) from hg)))
theorem Net.avoids(N:Net K σ)(hj:J.IsPrime)(ha:N.top (J.comap π)<t)
  (ht:t≤N.T):hull (enlarge (liftSystem F π (N.V t)))≤J:=by
 have h:liftSystem F π (N.V t)≤J.restrictScalars F:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨f,hf,rfl⟩
  exact N.vanish ht ha hf
 exact Ideal.span_le.mpr (show enlarge (liftSystem F π (N.V t))≤J.restrictScalars F from
  enlarge_le (fun _ hf _ _=>J.mul_mem_right _ (h hf)))
theorem Net.witness(N:Net K σ)(hj:J.IsPrime)(ha:t≤N.top (J.comap π)):
  ∃f∈N.V t,π f∉J:=by
 obtain⟨f,hf,hx⟩:=N.attain (hj.comap π).ne_top
 exact⟨f,N.nested ha hf,hx⟩
end
/- AtlasRegularPoint71 -/
section
variable{p:ℕ} [Fact p.Prime][CharP K p][IsAlgClosed K]
omit [Fintype σ] [Fact p.Prime] [CharP K p] [IsAlgClosed K] in
theorem partial_smaller{i:σ}(h:pderiv i f≠0):
  (pderiv i f).totalDegree<f.totalDegree:=by
 obtain⟨d,hd,he⟩:=(pderiv i f).support.exists_mem_eq_sup (support_nonempty.mpr h)
  (fun a=>Finsupp.degree a)
 have hv:(d+Finsupp.single i 1).degree≤f.totalDegree:=
  Finset.le_sup (f:=fun a=>Finsupp.degree a) (support_partial hd)
 change (pderiv i f).totalDegree=d.degree at he
 rw[he]
 rw[map_add,Finsupp.degree_single] at hv
 exact hv
theorem extract_power(h:∀i,pderiv i f=0):∃g:A,g^p=f:=by
 have hp:=(Fact.out:Nat.Prime p)
 have hex (a:σ →₀ ℕ) (ha:a∈f.support):∃g:A,g^p=monomial a (f.coeff a):=by
  have hd (i:σ):p∣a i:=by
   by_cases h₀:a i=0
   · rw[h₀];exact dvd_zero _
   apply(CharP.cast_eq_zero_iff K p _).mp
   by_contra hc
   have hh:=support_remove ha (Nat.pos_of_ne_zero h₀) hc
   simp[h] at hh
  obtain⟨c,hc⟩:=IsAlgClosed.exists_pow_nat_eq (f.coeff a) hp.pos
  let b:σ →₀ ℕ:=Finsupp.equivFunOnFinite.symm fun i=>a i/p
  have hb:p•b=a:=by
   ext i;rw[Finsupp.smul_apply,smul_eq_mul];exact Nat.mul_div_cancel' (hd i)
  exact⟨monomial b c,by rw[monomial_pow,hb,hc]⟩
 choose! g hg using hex
 refine⟨∑d∈f.support,g d,?_⟩
 rw[sum_pow_char]
 conv=>rhs;rw[as_sum f]
 exact sum_congr rfl hg
theorem regular_element(p:ℕ)[Fact p.Prime][CharP K p](hi:I.IsPrime)(hn:I≠ ⊥):
  ∃f∈I, ∃j,pderiv j f∉I:=by
 have hex:∃n, ∃f∈I,f≠0∧f.totalDegree=n:=by
  obtain⟨f,hf,h⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact⟨_,f,hf,h,rfl⟩
 obtain⟨f,hf,h₀,hv⟩:=Nat.find_spec hex
 have hm (g:A) (hg:g∈I) (hn:g≠0):f.totalDegree≤g.totalDegree:=by
  rw[hv];exact Nat.find_min' hex ⟨g,hg,hn,rfl⟩
 refine⟨f,hf,?_⟩
 by_contra! hs
 have hu (i:σ):pderiv i f=0:=by
  by_contra ht
  exact(partial_smaller ht).not_ge (hm _ (hs i) ht)
 obtain⟨g,rfl⟩:=extract_power (p:=p) hu
 have hg:g≠0:=by rintro rfl;exact h₀ (zero_pow (Fact.out:Nat.Prime p).ne_zero)
 have hx:=hi.mem_of_pow_mem _ hf
 have h₁:g.totalDegree≠0:=by
  intro h
  have he:=totalDegree_eq_zero_iff_eq_C.mp h
  have hc:g.coeff 0≠0:=fun hc=>hg (by rw[he,hc,map_zero])
  exact hi.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (by rw[he];exact hc.isUnit.map C))
 have hpow:(g^p).totalDegree=p*g.totalDegree:=
  wt_pow (w:=fun a=>a.degree) (fun a b=>map_add _ _ _) hg p
 apply(hm _ hx hg).not_gt
 rw[hpow]
 simpa using Nat.mul_lt_mul_of_pos_right (Fact.out:Nat.Prime p).one_lt (Nat.pos_of_ne_zero h₁)
omit [Fintype σ] [Fact p.Prime] [CharP K p] [IsAlgClosed K] in
theorem outside_var(v:τ→σ){i:σ}(h:∀j,v j≠i)(f:MvPolynomial τ K):
  pderiv i (rename v f)=0:=by
 induction f using MvPolynomial.induction_on with
 | C c=>simp
 | add p q hp hq=>rw[map_add,map_add,hp,hq,add_zero]
 | mul_X f j hf=>rw[map_mul,rename_X,pderiv_mul,hf,pderiv_X_of_ne (h j)];simp
omit [Fact p.Prime] [CharP K p] [IsAlgClosed K] in
theorem coord_relation[Fintype τ](hi:I.IsPrime)(v:τ→σ)(hd:dim I<Fintype.card τ):
  I.comap (rename v:MvPolynomial τ K →ₐ[K] A)≠ ⊥ := by
 intro h
 let φ:=(Ideal.Quotient.mkₐ K I).comp (rename v)
 have hinj:Function.Injective φ:=by
  apply(injective_iff_map_eq_zero φ).mpr
  intro f hf
  have hg:f∈I.comap (rename v:MvPolynomial τ K →ₐ[K] A):=
   show rename v f∈I from Ideal.Quotient.eq_zero_iff_mem.mp hf
  exact Ideal.mem_bot.mp (h ▸ hg)
 have hu:=trdeg_le_of_injective φ hinj
 rw[quotient_dimension hi] at hu
 exact(show ¬ (Fintype.card τ:Cardinal.{0})≤(dim I:Cardinal.{0}) by
  exact_mod_cast hd.not_ge) (by simpa using hu)
theorem next_coord(p:ℕ)[Fact p.Prime][CharP K p]
  (hi:I.IsPrime)(s:Finset σ)(hd:dim I<s.card):
  ∃f∈I, ∃j∈s,pderiv j f∉I∧ ∀i∉s,pderiv i f=0:=by
 let v:=fun i:s=>i.val
 have hh:=coord_relation hi v (by simpa using hd)
 obtain⟨f,hf,j,hj⟩:=regular_element (p:=p) (hi.comap _) hh
 refine⟨rename v f,hf,v j,j.property,?_,fun i h=>outside_var (i:=i) v (fun k he=>h (he ▸ (show v k∈s from k.property))) f⟩
 rw[pderiv_rename (show Function.Injective v from Subtype.val_injective)]
 exact hj
end
end
end
end Atlas71.Multi
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasSupport71 -/
noncomputable section
namespace Atlas71.Multi
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
open Finset MvPolynomial Koala73.Geometry Module
open scoped Classical
variable{σ τ ι K:Type} [Field K][Fintype τ][Fintype ι]
variable(e:(τ ⊕ ι) ≃ σ)
variable{A:ι→ℕ}{F:Set (σ →₀ ℕ)}{H:Set (τ →₀ ℕ)}
variable{V:Submodule K (MvPolynomial σ K)}{f:MvPolynomial σ K}
theorem exp_pair{a b:σ →₀ ℕ}(h:keep e a=keep e b)(g:omitExp e a= omitExp e b):
  a=b:=by
 ext j
 obtain⟨i,rfl⟩:=e.surjective j
 cases i with
 | inl i=>exact DFunLike.congr_fun h i
 | inr i=>exact DFunLike.congr_fun g i
theorem generic_coeff(f:MvPolynomial σ K)(a:τ →₀ ℕ):
  (generic e K f).coeff a=coeffMap K ι
   (∑d∈f.support,if keep e d=a then monomial (omitExp e d) (f.coeff d) else 0):=by
 rw[map_sum]
 conv=>lhs;rw[as_sum f,map_sum,coeff_sum]
 apply sum_congr rfl
 intro d hd
 rw[generic_monomial,coeff_monomial]
 by_cases he:keep e d=a
 · simp[he]
 · simp[he,Ne.symm he]
theorem keep_support (f : MvPolynomial σ K) :
    (generic e K f).support = f.support.image (keep e) := by
  ext a
  rw [MvPolynomial.mem_support_iff,generic_coeff,map_ne_zero_iff _ (show Function.Injective (coeffMap K ι)
    from IsFractionRing.injective _ _),Finset.mem_image]
  constructor
  · intro h
    by_contra! he
    apply h
    exact sum_eq_zero fun d hd => if_neg (he _ hd)
  rintro ⟨d,hd,rfl⟩ h
  have hz := congrArg (fun g : MvPolynomial ι K => g.coeff (omitExp e d)) h
  rw [coeff_sum,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,sum_eq_single_of_mem d hd,if_pos rfl,coeff_monomial,if_pos rfl] at hz
  · exact mem_support_iff.mp hd hz
  intro a ha hne
  split
  next he => rw [coeff_monomial];split
             · next h' => exact (hne (exp_pair e he (by first | exact h' | exact h'.symm))).elim
             · rfl
  next => rw [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
theorem wt_generic(w:(τ →₀ ℕ)→ℕ)(f:MvPolynomial σ K):
  wt w (generic e K f)=wt (fun d=>w (keep e d)) f:=by
 rw[wt,keep_support,Finset.sup_image]
 rfl
theorem generic_weight_partial(w:(τ →₀ ℕ)→ℕ)
  (h:∀x y,w (x+y)=w x+w y)(i:σ):
  wt w (generic e K (pderiv i f))≤wt w (generic e K f):=by
 rw[wt_generic,wt_generic]
 refine Finset.sup_le fun d hd=> ?_
 have hh:=Finset.le_sup (f:=fun a=>w (keep e a)) (support_partial hd)
 have he:∀x y,keep e (x+y)=keep e x+keep e y:=by
  intros;ext;simp
 rw[he,h] at hh
 exact le_trans (Nat.le_add_right _ _) hh
theorem generic_deriv{κ:Type}(E:(Fin 3 ⊕ κ) ≃ τ)(i:σ)(f:MvPolynomial σ K):
  generic e K (pderiv i f)∈envelope E (generic e K f):=
 (box_mem E).mpr ⟨generic_weight_partial _ _ (jetF_add E) i,
  generic_weight_partial _ _ (idxF_add E) i,fun j=>generic_weight_partial _ _ (seedF_add E j) i⟩
end
section
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable{σ K L τ F:Type} [Field K][Field L][Algebra K L][Field F][Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable{w:σ→ℕ}{s t:ℕ}
variable{f g:MvPolynomial σ K}{x y:MvPolynomial τ F}
variable{I:Ideal (MvPolynomial σ K)}{J:Ideal (MvPolynomial τ F)}
variable{δ:MvPolynomial σ K →ₐ[K] L}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{ρ:MvPolynomial σ K →+* MvPolynomial σ L}
variable[Fintype σ]{N:Net K σ}
section
local notation "M" => idealOfVars σ L
local notation "XW" => weightedVars L w
/- AtlasSlope71 -/
section
def slope(δ:A →ₐ[K] L)(w:σ→ℕ)(f:A):Germ:=
 ∑ i, C (δ (pderiv i f)) * «X» i ^ w i
theorem slope_add(δ:A →ₐ[K] L)(w:σ→ℕ)(f g:A):
  slope δ w (f+g)=slope δ w f+slope δ w g:=by
 simp only[slope,map_add,add_mul,sum_add_distrib]
theorem slope_mul_X(δ:A →ₐ[K] L)(w:σ→ℕ)(f:A)(j:σ):
  slope δ w (f * «X» j) = C (δ («X» j)) * slope δ w f + C (δ f) * «X» j ^ w j := by
 unfold slope
 simp only[pderiv_mul,map_add,map_mul,add_mul,sum_add_distrib]
 rw[mul_sum]
 have hs : ∑ i, C (δ f) * C (δ (pderiv i («X» j))) * «X» i ^ w i = C (δ f) * «X» j ^ w j := by
  rw[sum_eq_single j]
  · simp
  · intro i _ hi;simp[pderiv_X_of_ne (Ne.symm hi)]
  · simp
 rw[hs]
 congr 1
 apply sum_congr rfl
 intro i hi
 ring
theorem linear_error(δ:A →ₐ[K] L)(hw:∀i,0<w i)(f:A):
  branch δ w f-C (δ f)-slope δ w f∈M*XW:=by
 induction f using MvPolynomial.induction_on with
 | C c=>
  rw[branch_C,show δ (C c)=algebraMap K L c from δ.commutes _]
  simp[slope]
 | add f g hf hg=>
  rw[map_add,map_add,map_add,slope_add]
  convert Ideal.add_mem _ hf hg using 1
  ring
 | mul_X f i hf=>
  have ha:branch δ w f-C (δ f)∈M:=by
   rw[←pow_one M,←thick_at_zero,thick_one,map_sub,aeval_C,branch_eval _ hw]
   exact sub_self _
  have hb : («X» i : Germ)^w i ∈ XW := Ideal.subset_span ⟨i,rfl⟩
  have hc:=Ideal.mul_mem_mul ha hb
  rw[map_mul,map_mul,map_mul,slope_mul_X,branch_X]
  convert Ideal.add_mem _ (Ideal.mul_mem_left _ (C (δ («X» i))) hf) hc using 1
  ring
theorem linear_mem(δ:A →ₐ[K] L)(hw:∀i,0<w i)(h:δ f=0)(hf:f∈I):
  slope δ w f∈I.map (branch δ w)⊔M*XW:=by
 have hh:=linear_error δ hw f
 rw[h,map_zero,sub_zero] at hh
 have ht:branch δ w f∈I.map (branch δ w)⊔M*XW:=
  Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf)
 simpa using Ideal.sub_mem _ ht (Ideal.mem_sup_right hh)
end
section
variable{Q:Ideal (MvPolynomial σ L)}{i j:σ}{u:Finset σ}
/- AtlasEliminate71 -/
section
def Solves(δ:A →ₐ[K] L)(w:σ→ℕ)(u:Finset σ):=
 ∀Q:Ideal Germ,(RingHom.ker δ).map (branch δ w)≤Q→M*weightedVars L w≤Q →
  (∀i∈u,MvPolynomial.X i^w i∈Q)→weightedVars L w≤Q
omit [Fintype σ] in
theorem solve_scale{a:L}{z:Germ}(ha:a≠0)(hz:C a*z∈Q):z∈Q:=by
 have h:=Q.mul_mem_left (C a⁻¹) hz
 rwa[←mul_assoc,←map_mul,inv_mul_cancel₀ ha,map_one,one_mul] at h
omit [Fintype σ] in
theorem sum_component{v:σ→Germ}(hi:i∈u)
  (h: ∑j∈u,v j∈Q)(ht:∀j∈u,j≠i→v j∈Q):v i∈Q:=by
 rw[←add_sum_erase _ _ hi] at h
 have hn: ∑j∈u.erase i,v j∈Q:=
  Ideal.sum_mem _ (fun j hj=>ht j (mem_erase.mp hj).2 (mem_erase.mp hj).1)
 simpa using Q.sub_mem h hn
theorem slope_in(hw:∀i,0<w i)(hf:f∈RingHom.ker δ)
  (h:(RingHom.ker δ).map (branch δ w)≤Q)(hm:M*XW≤Q):
  slope δ w f∈Q:=sup_le h hm (linear_mem δ hw hf hf)
theorem solves_all(δ:A →ₐ[K] L)(w:σ→ℕ):
  Solves δ w univ:=by
 intro Q _ _ h
 rw[weightedVars]
 apply Ideal.span_le.mpr
 rintro _ ⟨i,rfl⟩
 exact h _ (mem_univ i)
theorem Solves.remove(S:Solves δ w u)(hw:∀i,0<w i)
  (hf:f∈RingHom.ker δ)(h₁:pderiv i f∉RingHom.ker δ)
  (h₂:∀j∉u,pderiv j f=0):Solves δ w (u.erase i):=by
 intro Q h hm hq
 apply S Q h hm
 intro j hj
 by_cases he:j=i
 · subst j
   refine solve_scale (show δ (pderiv i f)≠0 from h₁)
    (sum_component (mem_univ i) (slope_in hw hf h hm) ?_)
   intro k _ hk
   by_cases hv:k∈u
   · exact Q.mul_mem_left _ (hq k (mem_erase.mpr ⟨hk,hv⟩))
   · simp[h₂ k hv]
 exact hq _ (mem_erase.mpr ⟨he,hj⟩)
theorem solves_one(hw:∀i,0<w i)
  (hf:f∈RingHom.ker δ)(h₁:pderiv i f∉RingHom.ker δ):
  Solves δ w (univ.erase i):=
 (solves_all δ w).remove hw hf h₁ (by simp)
theorem slope_pair(hw:∀i,0<w i)(hf:f∈RingHom.ker δ)
  (h:(RingHom.ker δ).map (branch δ w)≤Q)(hm:M*XW≤Q)(hne:i≠j)
  (hq:∀k∈(univ.erase i).erase j,MvPolynomial.X k^w k∈Q):
  C (δ (pderiv i f))*MvPolynomial.X i^w i+C (δ (pderiv j f))*MvPolynomial.X j^w j∈Q:=by
 let v:=fun k=>C (δ (pderiv k f))*MvPolynomial.X k^w k
 have hz: ∑k,v k∈Q:=slope_in hw hf h hm
 rw[←add_sum_erase _ _ (mem_univ i),←add_sum_erase _ _
  (mem_erase.mpr ⟨hne.symm,mem_univ _⟩),←add_assoc] at hz
 have hn: ∑k∈(univ.erase i).erase j,v k∈Q:=
  Ideal.sum_mem _ (fun k hk=>Q.mul_mem_left _ (hq k hk))
 simpa[v] using Q.sub_mem hz hn
theorem solves_two(hw:∀i,0<w i)(hf:f∈RingHom.ker δ)(hg:g∈RingHom.ker δ)
  (hne:i≠j)(hdet:pderiv i f*pderiv j g-pderiv j f*pderiv i g∉RingHom.ker δ):
  Solves δ w ((univ.erase i).erase j):=by
 intro Q h hm hq
 have h₁:=slope_pair hw hf h hm hne hq
 have h₂:=slope_pair hw hg h hm hne hq
 let d:=δ (pderiv i f)*δ (pderiv j g)-δ (pderiv j f)*δ (pderiv i g)
 have hd:d≠0:=by
  rw[RingHom.mem_ker,map_sub,map_mul,map_mul] at hdet
  exact hdet
 rw[weightedVars]
 apply Ideal.span_le.mpr
 rintro _ ⟨k,rfl⟩
 by_cases hi:k=i
 · subst k
   apply solve_scale hd
   dsimp only[d]
   rw[map_sub,map_mul,map_mul]
   convert Q.sub_mem (Q.mul_mem_left (C (δ (pderiv j g))) h₁)
    (Q.mul_mem_left (C (δ (pderiv j f))) h₂) using 1
   ring
 by_cases hj:k=j
 · subst k
   apply solve_scale hd
   dsimp only[d]
   rw[map_sub,map_mul,map_mul]
   convert Q.sub_mem (Q.mul_mem_left (C (δ (pderiv i f))) h₂)
    (Q.mul_mem_left (C (δ (pderiv i g))) h₁) using 1
   ring
 exact hq k (mem_erase.mpr ⟨hj,mem_erase.mpr ⟨hi,mem_univ _⟩⟩)
end
/- AtlasFill71 -/
section
variable{b:ℕ}
def normalProduct(w:σ→ℕ)(u:Finset σ):= ∏i,if i∈u then 1 else w i
theorem normalProduct_erase(w:σ→ℕ)(hi:i∈u):
  normalProduct w (u.erase i)=normalProduct w u*w i:=by
 have h:∀j,(if j∈u.erase i then 1 else w j) =
   (if j∈u then 1 else w j)*(if j=i then w i else 1):=by
  intro j;by_cases he:j=i
  · subst j;simp[hi]
  · simp[he]
 simp only[normalProduct,h,prod_mul_distrib]
 simp
theorem Solves.limit(h:Solves δ w u)(hw:∀i,0<w i):
  ∀m,localSize ((RingHom.ker δ).map (branch δ w)) 0 m ≤
   normalProduct w u*(m+u.card).choose u.card:=by
 apply transverse
 apply h
 · exact le_sup_of_le_left le_sup_left
 · exact le_sup_right
 · intro i hi
   have hn : («X» i : Germ) ∈ via ((RingHom.ker δ).map (branch δ w)) u :=
    Ideal.mem_sup_right (Ideal.subset_span ⟨i,hi,rfl⟩)
   exact Ideal.mem_sup_left (Ideal.pow_mem_of_mem _ hn _ (hw i))
theorem Solves.complete[IsAlgClosed K](p:ℕ)[Fact p.Prime][CharP K p]
  (h:Solves δ w u)(hw:∀i,0<w i)
  (hb:∀i∈u,w i≤b)(hd:dim (RingHom.ker δ)≤u.card):
  ∃v,Solves δ w v∧v.card=dim (RingHom.ker δ) ∧
   normalProduct w v≤normalProduct w u*b^(u.card-dim (RingHom.ker δ)):=by
 induction u using Finset.strongInductionOn with
 | _ u ih=>
  rcases hd.eq_or_lt with he|he
  · exact⟨u,h,he.symm,by rw[he,Nat.sub_self,pow_zero,mul_one]⟩
  obtain⟨f,hf,i,hi,h₁,h₂⟩:=next_coord p (RingHom.ker_isPrime δ) u he
  have hc:=card_erase_of_mem hi
  obtain⟨v,hv,hh,hm⟩:=ih (u.erase i) (erase_ssubset hi) (h.remove hw hf h₁ h₂)
   (fun j hj=>hb j (mem_erase.mp hj).2) (by omega)
  refine⟨v,hv,hh,hm.trans ?_⟩
  rw[normalProduct_erase w hi,show u.card-dim (RingHom.ker δ) =
   (u.erase i).card-dim (RingHom.ker δ)+1 by omega,pow_succ',←mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hb i hi))
end
end
end
/- AtlasTerrain71 -/
section
variable[Finite τ]{n b r:ℕ}
omit [Fintype σ] in
theorem tangent_bot(σ K:Type)[Field K]:
  tangent (⊥ : Ideal (MvPolynomial σ K))= ⊥ := by
 apply bot_unique
 intro f h
 apply Ideal.mem_bot.mpr
 ext d
 have hm:homogeneousComponent d.degree f ∈
   (⊥ : Ideal (MvPolynomial σ K))⊔idealOfVars σ K^(d.degree+1):=h _
 rw[bot_sup_eq] at hm
 have hh:=(mem_pow_idealOfVars_iff' _ _).mp hm d (by omega)
 rw[coeff_homogeneousComponent,if_pos rfl] at hh
 exact hh
theorem local_bot(h:Fintype.card σ=n):
  localCost (⊥ : Ideal A) n=1:=by
 rw[localCost,tangent_bot,←h,←dim_zero_ideal K σ,cost_at_dim,affineDegree_bot]
theorem chart_bot(hπ:Function.Injective π)(ρ:A →+* Germ):
  chartIdeal π.toRingHom ρ ⊥ = ⊥ := by
 have h:Ideal.comap π.toRingHom (⊥ : Ideal B)= ⊥ := by
  ext a
  rw[Ideal.mem_comap,Ideal.mem_bot,Ideal.mem_bot]
  exact map_eq_zero_iff _ hπ
 rw[chartIdeal,h,Ideal.map_bot]
theorem test_formula(hc:ChartAt π.toRingHom ρ J)(hp:J.IsPrime)
  (hd:dim (tangent (chartIdeal π.toRingHom ρ J))≤dim J+r)(I:Ideal B):
  (hc.test hp r hd).mass n I=localCost (chartIdeal π.toRingHom ρ I) (n+r):=rfl
theorem test_initial(hc:ChartAt π.toRingHom ρ J)(hp:J.IsPrime)
  (hd:dim (tangent (chartIdeal π.toRingHom ρ J))≤dim J+r)
  (hπ:Function.Injective π)(h:Fintype.card σ=n+r):
  (hc.test hp r hd).mass n ⊥ = 1:=by
 rw[test_formula,chart_bot hπ,local_bot h]
end
end
/- AtlasCollect71 -/
section
open Finset Koala73.Geometry
open scoped Classical
variable{σ k ι:Type} [Field k][Finite σ]
local notation "R" => MvPolynomial σ k
variable{I P:Ideal (MvPolynomial σ k)}
variable{D:Submodule k (MvPolynomial σ k)}
variable{n:ℕ}{S:List (Ideal (MvPolynomial σ k))}
variable{U:Finset ι}{T:ι→JetTest σ k}
variable{v b:ι→ℚ}{g:Ideal (MvPolynomial σ k)→ℚ}
theorem flat_single(hi:P.IsPrime)(hn:dim P=n)(hg:0≤g P)
  (hd:∀i∈U,dim (T i).center=n)
  (hinj:Set.InjOn (fun i=>(T i).center) U)
  (hc:∀i∈U,v i*(T i).mass n (T i).center≤g (T i).center):
  ∑i∈U,v i*(T i).mass n P≤g P:=by
 by_cases hx:∃i∈U,(T i).center=P
 · obtain⟨i,hi',rfl⟩:=hx
   rw[sum_eq_single_of_mem i hi']
   · exact hc i hi'
   intro j hj hne
   have ha:¬ (T i).center≤(T j).center:=
    fun h=>hne (hinj hj hi' (prime_eq_of_dim hi (T j).prime.ne_top h
     (by rw[hd j hj,hn])).symm)
   rw[(T j).away ha,mul_zero]
 push Not at hx
 rw[sum_eq_zero]
 · exact hg
 intro i h
 have ha:¬ P≤(T i).center:=fun ht=>
  hx i h (prime_eq_of_dim hi (T i).prime.ne_top ht (by rw[hd i h,hn])).symm
 rw[(T i).away ha,mul_zero]
theorem list_bound{m:ι→Ideal R→ℚ}
  (h:∀P∈S, ∑i∈U,v i*m i P≤g P):
  (∑i∈U,v i*(S.map (m i)).sum)≤(S.map g).sum:=by
 induction S with
 | nil=>simp
 | cons P S ih=>
  simp only[List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib]
  exact add_le_add (h P (by simp)) (ih (fun Q hQ=>h Q (by simp[hQ])))
theorem flat_bound
  (hs:∀P∈S,P.IsPrime∧dim P=n)(hg:∀P∈S,0≤g P)
  (hd:∀i∈U,dim (T i).center=n)
  (hinj:Set.InjOn (fun i=>(T i).center) U)
  (hc:∀i∈U,v i*(T i).mass n (T i).center≤g (T i).center):
  (∑i∈U,v i*(S.map ((T i).mass n)).sum)≤(S.map g).sum:=
 list_bound (m:=fun i=>(T i).mass n) fun P hP=>
  flat_single (hs P hP).1 (hs P hP).2 (hg P hP) hd hinj hc
variable[Infinite k]
theorem collect(hD:Good D)(hs:∀P∈S,P.IsPrime∧dim P=n)
  (hd:∀i∈U,dim (T i).center=n)
  (hinj:Set.InjOn (fun i=>(T i).center) U)
  (hc:∀i∈U,v i*(T i).mass n (T i).center≤deg (T i).center D)
  (hm:∀i∈U,b i≤v i*(S.map ((T i).mass n)).sum):
  (∑i∈U,b i)≤fee D S:=
 (sum_le_sum hm).trans (flat_bound (g:=fun P=>deg P D) hs
  (fun P _=>deg_nonneg hD P) hd hinj hc)
end
/- AtlasProbe71 -/
section
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable{σ K L τ F:Type} [Field K][Field L][Algebra K L][Field F][Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable{w:σ→ℕ}{s t:ℕ}
variable{f g:MvPolynomial σ K}{x y:MvPolynomial τ F}
variable{I:Ideal (MvPolynomial σ K)}{J:Ideal (MvPolynomial τ F)}
variable{δ:MvPolynomial σ K →ₐ[K] L}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{ρ:MvPolynomial σ K →+* MvPolynomial σ L}
variable[Fintype σ]{N:Net K σ}
variable[Finite τ]{n b r:ℕ}
variable{c p:ℕ}{u:Finset σ}
def geomPoint(P:Ideal A)[P.IsPrime]:A →ₐ[K] FractionRing (A ⧸ P):=
 (IsScalarTower.toAlgHom K (A ⧸ P) _).comp (Ideal.Quotient.mkₐ K P)
theorem ker_geomPoint(P:Ideal A)[P.IsPrime]:RingHom.ker (geomPoint P)=P:=by
 ext f
 rw[RingHom.mem_ker]
 change algebraMap (A ⧸ P) (FractionRing (A ⧸ P)) (Ideal.Quotient.mk P f)=0↔_
 rw[map_eq_zero_iff _ (IsFractionRing.injective _ _),Ideal.Quotient.eq_zero_iff_mem]
theorem orderAt_partial(δ:A →ₐ[K] L)(w:σ→ℕ)(hf:f≠0){i:σ}
  (hi:pderiv i f≠0):
  orderAt δ w f-w i≤orderAt δ w (pderiv i f):=by
 rw[orderAt_iff hi,original,←pderiv_map]
 exact((orderAt_iff (δ:=δ) (w:=w) hf).mp le_rfl).partial i
theorem through_char(K L:Type)[Field K][Field L][Algebra K L](p:ℕ)
  [CharP K p]:CharP L p:=by
 refine⟨fun m=> ?_⟩
 rw[←CharP.cast_eq_zero_iff K p m,←map_eq_zero_iff (algebraMap K L)
  (algebraMap K L).injective,map_natCast]
def van(N:Net K σ)(I:Ideal A)(f:A):ℕ:=
 if h:I.IsPrime then orderAt (geomPoint I) N.w f else 0
theorem van_eq(N:Net K σ)(hp:I.IsPrime)(f:A):
  van N I f= orderAt (geomPoint I) N.w f:=dif_pos hp
theorem van_mul(N:Net K σ)(I:Ideal A)(hf:f≠0)(hg:g≠0):
  van N I (f*g)=van N I f+van N I g:=by
 by_cases hp:I.IsPrime
 · simp only[van_eq N hp,orderAt_mul _ _ hf hg]
 · simp[van,hp]
theorem van_pos(N:Net K σ)(hp:I.IsPrime)(hf:f≠0):
  0<van N I f↔f∈I:=by
 rw[van_eq N hp,branch_pos N.bound hf,←RingHom.mem_ker,ker_geomPoint]
theorem van_partial(N:Net K σ)(hp:I.IsPrime)(hf:f≠0){i:σ}
  (hi:pderiv i f≠0):van N I f-N.w i≤van N I (pderiv i f):=by
 rw[van_eq N hp,van_eq N hp]
 exact orderAt_partial _ _ hf hi
structure Probe(N:Net K σ) (π:A →ₐ[K] B) (J:Ideal B) (n b:ℕ) where
 T:JetTest τ F
 center:T.center=J
 initial:T.mass n ⊥ = 1
 bound:T.mass (dim J) J≤b
 direct:∀f≠0,T.order (π f) (van N (J.comap π) f)
 vanish:∀x t,T.order x t→0<t→x∈J
 level:∀t≤N.T, ∀x∈enlarge (liftSystem F π (N.V t)),T.order x (t-N.top (J.comap π))
 removed:∀t≤N.T, ∀(x y:B) (f:A),π f=x*y→f≠0 →
  ∀g∈discount (enlarge (liftSystem F π (N.V t))) x,
   T.order g (t-N.top (J.comap π)-van N (J.comap π) f)
theorem get_probe[IsAlgClosed K][Fact p.Prime][CharP K p]
  (hπ:Restriction π)(hj:J.IsPrime)(ha:N.Valid p)
  (hs:letI:=hj.comap π;Solves (geomPoint (J.comap π)) N.w u)
  (hb:∀i∈u,N.w i≤c)(hd:dim (J.comap π)≤u.card)
  (hn:dim J+r=dim (J.comap π))(hn':Fintype.card σ=n+r)
  (hm:normalProduct N.w u*c^(u.card-dim (J.comap π))≤b):
  Nonempty (Probe N π J n b):=by
 letI:=hj.comap π
 let δ:=geomPoint (J.comap π)
 have he:RingHom.ker δ=J.comap π:=ker_geomPoint _
 have hc:=hπ.chart N.bound hj he
 obtain⟨v,hv,hvd,hvb⟩:=Solves.complete p hs N.bound hb (by rw[ker_geomPoint];exact hd)
 have hu:=hv.limit N.bound
 rw[ker_geomPoint] at hvd hvb
 rw[ker_geomPoint,hvd,←hn] at hu
 obtain⟨h₁,h₂⟩:=local_cmp _ hu
 have hx:dim (tangent (chartIdeal π.toRingHom (branch δ N.w) J))≤dim J+r:=h₁
 letI:=through_char K (FractionRing (A ⧸ J.comap π)) p
 refine⟨hc.test hj r hx,rfl,test_initial hc hj hx hπ.1 hn',?_,?_,?_,?_,?_⟩
 · rw[test_formula];exact h₂.trans (Nat.cast_le.mpr (hvb.trans hm))
 · intro f hf
   rw[van_eq N (hj.comap π)]
   exact chart_direct π.toRingHom ((branch_cost N.bound hf).mpr le_rfl)
 · intro x t h ht
   exact chart_above hc hj h ht
 · intro t ht x hx'
   have hh:=N.branch_hull hc ha ht (Ideal.subset_span hx')
   rw[he] at hh
   exact hh
 · intro t ht x y f he' hf g hg
   rw[van_eq N (hj.comap π)]
   have hh:=N.branch_discount hπ hc ha ht hf he' (Ideal.subset_span hg)
   rw[he] at hh
   exact hh
end
end Atlas71.Multi
end
/- AtlasTariff71 -/
noncomputable section
namespace Atlas71.Multi
set_option backward.isDefEq.respectTransparency false
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
universe uK
variable{σ ι K:Type uK} [Field K][Fintype σ]
local notation "R" => MvPolynomial σ K
variable{M N:Submodule K (MvPolynomial σ K)}{f g:MvPolynomial σ K}
variable(E:(Fin 3 ⊕ ι) ≃ σ){D w m:ℕ}{A:ι→ℕ}
variable[Fintype ι][Infinite K]{L:Type uK} [Field L][Algebra K L]
variable{φ:MvPolynomial σ K →ₐ[K] L}{n:ℕ}
theorem price_coeff (A : ι → ℕ) (hf : f ≠ 0) (hd : Fintype.card σ = n+1) :
    Coeff (fun i => col (Ideal.span {f}) (paddedBox E K A^i)) n
      (symbol (⊥ : Ideal R) (envelope E f :: List.replicate n (paddedBox E K A))) := by
  have hd' : dim (⊥ : Ideal R) ≤ n+1 := by rw [dim_zero_ideal,hd]
  have hx := (NZ.bot hf).cut_dim hd'
  rw [bot_sup_eq] at hx
  have he := (box_sharp E (D:=88024) (m:=14448) (by decide) (fun i => A i + 1) hf).symbol
    (padded_ample E K A) (padded_good E K A) (envelope_good E f) hd'
  rw [he]
  exact pure_symbol _ (padded_good E K A) (padded_ample E K A) hx
theorem price_double(A:ι→ℕ)(hf:f≠0)(hd:Fintype.card σ=n+1):
  price E (paddedBox E K A) n (f^2)=2*price E (paddedBox E K A) n f:=by
 have hB:=padded_good E K A
 apply le_antisymm
 · have hs:=(price_coeff E A (pow_ne_zero 2 hf) hd).compare
    (scale_coeff (price_coeff E A hf hd) 2) (by
     refine⟨0,?_⟩
     intro i _
     have:=(hB.pow i).2
     have hh:=(box_sharp E (D:=88024) (m:=14448) (by decide)
      (fun i=>A i+1) hf).trim (envelope_good E f).1 i
     simpa using col_power (A:=(paddedBox E K A)^i) f hh 2)
   unfold price mixed
   exact_mod_cast hs
 rw[two_mul,pow_two]
 exact price_add E _ hB (by rw[dim_zero_ideal,hd]) hf hf
omit [Infinite K] [Fintype ι] in
theorem shrink(hf:f≠0)(hd:wt (jetF E) f≤D)(hw:wt (idxF E) f≤w)
  (ha:∀i,wt (seedF E i) f≤A i):
  f*g∈boxSpace E K D w A↔g∈boxSpace E K (D-wt (jetF E) f)
   (w-wt (idxF E) f) (fun i=>A i-wt (seedF E i) f):=by
 by_cases hg:g=0
 · simp[hg]
 have he (u:(σ →₀ ℕ)→ℕ) (hu:∀x y,u (x+y)=u x+u y)
   (t:ℕ)(hh:wt u f≤t):wt u (f*g)≤t↔wt u g≤t-wt u f:=by
  unfold wt at *
  rw[sup_weight_mul_field _ hu hf hg];omega
 rw[box_mem E,box_mem E,he _ (jetF_add E) _ hd,he _ (idxF_add E) _ hw]
 simp only[he _ (seedF_add E _) _ (ha _)]
omit [Infinite K] in
theorem shrink_col(hf:f≠0)(hd:wt (jetF E) f≤D)(hw:wt (idxF E) f≤w)
  (ha:∀i,wt (seedF E i) f≤A i):
  col (Ideal.span {f}) (boxSpace E K D w A)=(finrank K (boxSpace E K D w A):ℤ) -
   finrank K (boxSpace E K (D-wt (jetF E) f) (w-wt (idxF E) f)
   (fun i=>A i-wt (seedF E i) f)):=by
 have:=(box_good E K D w A).2
 have:=(box_good E K (D-wt (jetF E) f) (w-wt (idxF E) f)
  (fun i=>A i-wt (seedF E i) f)).2
 have hh:=col_diff (A:=boxSpace E K (D-wt (jetF E) f) (w-wt (idxF E) f)
  (fun i=>A i-wt (seedF E i) f)) (B:=boxSpace E K D w A) (NZ.bot hf)
  (fun _=>(shrink E hf hd hw ha).mpr) (by
   simp only[Submodule.restrictScalars_bot,bot_sup_eq]
   exact fun _=>(shrink E hf hd hw ha).mp)
 rwa[bot_sup_eq,col_bot,col_bot] at hh
omit [Infinite K] in
theorem box_rank_one(hd:2*m≤D)(A:ι→ℕ):
  finrank K (boxSpace E K D (2*m) A)=(m+1)^2*(D-m+1) * ∏i,(A i+1):=by
 have hp:=boxSpace_rank E K hd A 1
 rw[pow_one] at hp
 simpa only[one_mul] using hp
def tariffPoly(A:ι→ℕ)(x y:ℕ)(z:ι→ℕ)(q:ℕ):ℤ:=
 (q*14448+1:ℤ)^2*(q*73576+1)*(∏i,((q:ℤ)*((A i:ℤ)+1)+1)) -
  ((q:ℤ)*14448+1-y)^2*((q:ℤ)*73576+1-2*x+y)*(∏i,((q:ℤ)*((A i:ℤ)+1)+1-2*z i))
omit [Infinite K] in
theorem tariff_formula(A:ι→ℕ)(hf:f≠0):
  ∃k, ∀q≥k,col (Ideal.span {f^2}) (paddedBox E K A^q) =
   tariffPoly A (wt (jetF E) f) (wt (idxF E) f) (fun i=>wt (seedF E i) f) q:=by
 let x:=wt (jetF E) f
 let y:=wt (idxF E) f
 let z:=fun i=>wt (seedF E i) f
 refine⟨2*x+y+2*univ.sup z,?_⟩
 intro q hq
 have hs (i:ι):2*z i≤q*(A i+1):=by
  have hx:z i≤univ.sup z:=Finset.le_sup (f:=z) (mem_univ i)
  rw[Nat.mul_succ];omega
 have hd:2*(q*14448-y)≤q*88024-2*x:=by omega
 have hw:q*28896-2*y=2*(q*14448-y):=by omega
 rw[paddedBox,box_power_eq E (m:=14448) (by decide)]
 rw[shrink_col E (pow_ne_zero 2 hf) (by rw[wt_pow (jetF_add E) hf];change 2*x≤_;omega)
  (by rw[wt_pow (idxF_add E) hf];change 2*y≤_;omega)
  (fun i=>by rw[wt_pow (seedF_add E i) hf];exact hs i)]
 rw[wt_pow (jetF_add E) hf,wt_pow (idxF_add E) hf,
  show(fun i=>q*(A i+1)-wt (seedF E i) (f^2))=(fun i=>q*(A i+1)-2*z i) by
   funext i;rw[wt_pow (seedF_add E i) hf]]
 change (finrank K (boxSpace E K (q*88024) (q*28896) (fun i=>q*(A i+1))):ℤ) -
  finrank K (boxSpace E K (q*88024-2*x) (q*28896-2*y) (fun i=>q*(A i+1)-2*z i)) =
  tariffPoly A x y z q
 rw[hw,box_rank_one E hd,show q*28896=2*(q*14448) by omega,box_rank_one E (by omega),
  show q*88024-q*14448=q*73576 by rw[←Nat.mul_sub]]
 have hv:q*14448-y≤q*88024-2*x:=by omega
 have hs':∀i,((q*(A i+1)-2*z i+1:ℕ):ℤ)=(q:ℤ)*((A i:ℤ)+1)+1-2*z i:=by
  intro i;rw[Nat.cast_add,Nat.cast_sub (hs i)];push_cast;ring
 unfold tariffPoly
 simp only[Nat.cast_sub hv,Nat.cast_sub (show y≤q*14448 by omega),
  Nat.cast_sub (show 2*x≤q*88024 by omega),Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,
  hs',Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
 ring
end Atlas71.Multi
end
section
set_option maxHeartbeats 1250000
/- AtlasMarginal71 -/
section
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial
open scoped Classical Pointwise
variable{K E L ι σ:Type} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι]
variable{A B:Submodule K L}{d e:G ι}
variable{V:ι→ Submodule K L}{θ:MvPolynomial ι K →ₐ[K] E}{x y:L}
def Ratios(θ:MvPolynomial ι K →ₐ[K] E):= ∀x:E, ∃p q,θ q≠0∧θ p/θ q=x
theorem Clears.scaled(hm:Ratios θ)(hx:Clears (seed θ L) B x)
  (r:E):Clears (seed θ L) B (r•x):=by
 obtain⟨d,c,hc,hc0,hcx⟩:=hx
 obtain⟨a,b,hb,rfl⟩:=hm r
 obtain⟨u,hu⟩:=seed_mem (L:=L) θ a
 obtain⟨v,hv⟩:=seed_mem (L:=L) θ b
 have h0:algebraMap E L (θ b)≠0:=(map_ne_zero_iff _ (algebraMap E L).injective).mpr hb
 have ht:=fun i=>(seed_good (L:=L) θ i).1
 refine⟨(u⊔v)+d,_,cell_mul (piece_mono ht (le_sup_right:v≤u⊔v) hv) hc,
  mul_ne_zero h0 hc0,?_⟩
 rw[Algebra.smul_def,map_div₀,mul_mul_mul_comm,mul_div_cancel₀ _ h0]
 exact sheet_mul (piece_mono ht (le_sup_left:u≤u⊔v) hu) hcx
theorem marginal_mem (hm : Ratios θ) (hx : x ∈ «over» E B) :
  Clears (seed θ L) B x:=by
 induction hx using Submodule.span_induction with
 | mem y hy=>exact Clears.base hy
 | zero=>exact Clears.base (B.zero_mem)
 | add _ _ _ _ h₁ h₂=>exact h₁.add h₂
 | smul r _ _ h=>exact h.scaled hm r
theorem marginal_clear (hm : Ratios θ) [Module.Finite K A] (h : «over» E A ≤ «over» E B) :
  ∃e, ∃c:L,c≠0∧ ∀x∈A,c*x∈sheet (seed θ L) B e:=by
 obtain⟨s,hs,eq⟩:=Submodule.fg_def.mp (Submodule.FG.of_finite (N:=A))
 obtain⟨e,c,_,hc,hh⟩:=clear_set s hs (fun x hx=>
  marginal_mem hm (h (over_mem E (show x∈A from eq ▸ Submodule.subset_span hx))))
 have hi:A≤(sheet (seed θ L) B e).comap (LinearMap.mulLeft K c):=by
  rw[←eq]
  exact Submodule.span_le.mpr (fun _ hx=>hh _ hx)
 exact⟨e,c,hc,fun _ hx=>hi hx⟩
variable{κ:Type} [Fintype κ]{U:κ→ Submodule K (MvPolynomial ι K)}
variable{l:List κ}{a b:ℤ}
def pull(θ:MvPolynomial ι K →ₐ[K] E)(L:Type)[Field L][Algebra K L]
  [Algebra E L][IsScalarTower K E L](U:κ→ Submodule K (MvPolynomial ι K)):=
 fun i=>(U i).map (castTo θ L).toLinearMap
theorem pull_clear (hm : Ratios θ) (hu : Valid U) [Module.Finite K A] (h : «over» E A ≤ «over» E B) :
  ∃e, ∃c:L,c≠0∧ ∀x∈A,c*x∈sheet (pull θ L U) B e:=by
 obtain⟨e,c,hc,hh⟩:=marginal_clear hm h
 obtain⟨k,hk⟩:=hu.2 _ (cube_good K e).2
 rw[product_pow] at hk
 refine⟨fun _=>k,c,hc,fun x hx=> ?_⟩
 have hv:=hh x hx
 rw[sheet,seed_piece] at hv
 have ht:=Submodule.map_mono (f:=(castTo θ L).toLinearMap) hk
 rw[map_piece] at ht
 exact(mul_le_mul_left ht B) hv
theorem marginal_compare[Infinite K](hm:Ratios θ)(hu:Valid U)[Module.Finite K A]
  [Module.Finite K B] (h : «over» E A ≤ «over» E B)
  (ha:High (fun d=>steps l (size (pull θ L U) A) d=a))
  (hb:High (fun d=>steps l (size (pull θ L U) B) d=b)):a≤b:=by
 have:∀i,Module.Finite K (pull θ L U i):=by
  intro i;have:=(hu.1 i).2;unfold pull;infer_instance
 obtain⟨e,c,hc,ht⟩:=pull_clear hm hu h
 obtain⟨r,hr⟩:=hb
 obtain⟨d,⟨hh,ht'⟩,hu'⟩:=((ha.both (size_le hc ht l)).both
  (show High (fun d=>r≤d) from ⟨r,fun _ h=>h⟩)).use
 rw[hh,hr (d+e) (fun i=>(hu' i).trans (Nat.le_add_right _ _))] at ht'
 exact ht'
omit [Fintype κ] in
theorem steps_scale(l:List κ)(f:G κ→ℤ)(a:ℤ)(d:G κ):
  steps l (fun t=>a*f t) d=a*steps l f d:=by
 induction l generalizing f with
 | nil=>rfl
 | cons i l ih=>
  rw[steps,steps,show step i (fun t=>a*f t)=fun t=>a*step i f t from by
   funext t;rw[step,step,mul_sub],ih]
theorem sample_tensor(hu:Valid U){γ:Type} [Fintype γ]{y:γ→ L}
  (hy:LinearIndependent E y)(θ:MvPolynomial ι K →ₐ[K] E):
  size (pull θ L U) (Submodule.span K (Set.range y)) =
   fun d=>(Fintype.card γ:ℤ)*col (RingHom.ker θ) (piece U d):=by
 funext d
 have:∀i,Module.Finite K (U i):=fun i=>(hu.1 i).2
 have:=finite_piece U d
 let M:=(piece U d).map θ.toLinearMap
 have he:piece (pull θ L U) d=M.map (IsScalarTower.toAlgHom K E L).toLinearMap:=by
  unfold M pull
  rw[←map_piece,←Submodule.map_comp];rfl
 have:Module.Finite K M:=by unfold M;infer_instance
 rw[size,sheet,he,tensor_rank M hy,col_ker θ,Nat.cast_mul]
theorem marginal_eq[Infinite K](hm:Ratios θ)(hu:Valid U)[Module.Finite K A]
  (ha:High (fun d=>steps l (size (pull θ L U) A) d=a))
  (hb:High (fun d=>steps l (fun d=>col (RingHom.ker θ) (piece U d)) d=b)):
  a = (finrank E («over» E A):ℤ) * b := by
 let v := Module.finBasis E («over» E A)
 let y:=fun i=>(v i).val
 let B:=Submodule.span K (Set.range y)
 have hB:Module.Finite K B:=Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
 have hs : «over» E B = «over» E A := by
  unfold B
  rw [«over»,Submodule.span_span_of_tower]
  exact basis_span («over» E A) v
 have hy:LinearIndependent E y:=v.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr
  («over» E A).injective_subtype)
 have hh:High (fun d=>steps l (size (pull θ L U) B) d =
   (finrank E («over» E A):ℤ) * b) := by
  refine hb.mp (fun d hd=> ?_)
  unfold B
  rw[sample_tensor hu hy,Fintype.card_fin,steps_scale,hd]
 exact le_antisymm (marginal_compare hm hu hs.ge ha hh) (marginal_compare hm hu hs.le hh ha)
end Atlas71.Multi
end
end
section
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
/- AtlasHorizontal71 -/
section
variable{K E L ι σ κ:Type} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι][Fintype κ][Finite σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable{A:Submodule K (MvPolynomial ι K)}{U:κ→ Submodule K (MvPolynomial ι K)}
variable{l:List (Submodule K (MvPolynomial ι K))}
variable{θ:MvPolynomial ι K →ₐ[K] E}{δ:MvPolynomial σ K →ₐ[K] L}
variable{π:MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable{I:Ideal (MvPolynomial ι K)}{J:Ideal (MvPolynomial σ K)}
def carry(π:R →ₐ[K] S)(A:Submodule K R):=A.map π.toLinearMap
theorem carry_good(π:R →ₐ[K] S)(h:Good A):Good (carry π A):=by
 have:=h.2
 exact⟨⟨1,h.1,map_one π⟩,by unfold carry;infer_instance⟩
theorem expand_valid(π:R →ₐ[K] S)(h:Valid U):
  Valid (extend (carry π ∘ U) (standard σ K)):=by
 have h₀:∀i,Good (extend (carry π ∘ U) (standard σ K) i):=by
  rintro (_|i)
  · exact standard_good _ _
  · exact carry_good π (h.1 i)
 exact⟨h₀,(standard_ample σ K).inc (product_le (fun i=>(h₀ i).1) none)⟩
theorem carried_size(h:δ.comp π=castTo θ L)(hu:Valid U)
  (B:Submodule K S)[Module.Finite K B]:
  (fun d=>col (RingHom.ker δ) (sheet (carry π ∘ U) B d)) =
   size (pull θ L U) (B.map δ.toLinearMap):=by
 funext d
 have:∀i,Module.Finite K ((carry π ∘ U) i):=fun i=>(carry_good π (hu.1 i)).2
 rw[col_ker δ,size,sheet,sheet,Submodule.map_mul,map_piece]
 have he:(fun i=>((carry π ∘ U) i).map δ.toLinearMap)=pull θ L U:=by
  funext i;rw[Function.comp_apply,carry,←Submodule.map_comp,pull,←h];rfl
 rw[he]
variable[Infinite K]
theorem high_count(h:δ.comp π=castTo θ L)(hu:Valid U)
  (t:List κ)(hd:dim (RingHom.ker δ)≤t.length):
  ∃k:ℕ, ∀m≥k,High (fun d=>steps t
   (size (pull θ L U) ((standard σ K^m:Submodule K S).map δ.toLinearMap)) d =
    symbol (RingHom.ker δ) (t.map (carry π ∘ U))):=by
 have hv:∀D∈t.map (carry π ∘ U), ∃i,extend (carry π ∘ U) (standard σ K) i=D:=by
  intro D hD;obtain⟨i,_,rfl⟩:=List.mem_map.mp hD;exact⟨some i,rfl⟩
 obtain⟨k,hk⟩:=High.uniform (symbol_fixed (expand_valid π hu) hv
  (I:=RingHom.ker δ) (by simpa using hd))
 refine⟨k,fun m hm=> ?_⟩
 have:=((standard_good σ K).pow m).2
 rw[←carried_size h hu,moves_steps]
 refine⟨fun _=>k,fun d hd'=> ?_⟩
 let e:G (Option κ):=fun o=>o.elim m d
 have hh:=hk e (by rintro (_|i);exact hm;exact hd' i)
 rw[piece_extend] at hh
 exact hh
def extensionSize(E:Type)[Field E][Algebra E L](δ:S →ₐ[K] L)(m:ℕ):=
 finrank E («over» E ((standard σ K ^ m : Submodule K S).map δ.toLinearMap))
theorem extension_pos(E:Type)[Field E][Algebra K E][Algebra E L]
  [IsScalarTower K E L](δ:S →ₐ[K] L)(m:ℕ):
  0<extensionSize E δ m:=by
 have:=((standard_good σ K).pow m).2
 have h : (1:L) ∈ «over» E ((standard σ K ^ m : Submodule K S).map δ.toLinearMap) :=
  over_mem E ⟨1,((standard_good σ K).pow m).1,map_one δ⟩
 have hh : Nontrivial («over» E ((standard σ K ^ m : Submodule K S).map δ.toLinearMap)) :=
  ⟨⟨⟨1,h⟩,0,fun he=>one_ne_zero (congrArg Subtype.val he)⟩⟩
 exact Module.finrank_pos
theorem horizontal(hm:Ratios θ)(h:δ.comp π=castTo θ L)
  (hl:ProperList l)(hd:dim (RingHom.ker δ)≤l.length)
  (hq:dim (RingHom.ker θ)≤l.length):
  ∃k:ℕ, ∀m≥k,mixed (RingHom.ker δ) (l.map (carry π)) =
   (extensionSize E δ m:ℚ)*mixed (RingHom.ker θ) l:=by
 let U:=canon l
 have hu:=canon_valid hl
 obtain⟨t,ht⟩:=list_at (W:=U) (t:=l) (fun _ h=>canon_mem h)
 have hd':dim (RingHom.ker δ)≤t.length:=hd.trans_eq ((congrArg List.length ht.symm).trans (List.length_map U))
 obtain⟨k,hk⟩:=high_count h hu t hd'
 have hb:High (fun d=>steps t (fun d=>col (RingHom.ker θ) (piece U d)) d =
   symbol (RingHom.ker θ) l):=by
  rw[moves_piece,ht]
  exact symbol_fixed hu (fun _ h=>canon_mem h) hq
 refine⟨k,fun m hm'=> ?_⟩
 have:=((standard_good σ K).pow m).2
 have hh:=marginal_eq hm hu (hk m hm') hb
 rw[←List.map_map,ht] at hh
 unfold mixed extensionSize
 rw[hh,Int.cast_mul,Int.cast_natCast]
theorem plane_projection(hm:Ratios θ)(h:δ.comp π=castTo θ L)
  (hd:dim (RingHom.ker δ)=dim (RingHom.ker θ)):
  ∃d:ℕ,0<d∧ ∀l:List (Submodule K R),ProperList l →
   dim (RingHom.ker θ)≤l.length →
   mixed (RingHom.ker δ) (l.map (carry π))=(d:ℚ)*mixed (RingHom.ker θ) l:=by
 let I:=RingHom.ker θ
 let p:=List.replicate (dim I) (standard ι K)
 have hp:ProperList p:=ProperList.replicate (standard_good _ _) _
 have hq:dim (RingHom.ker θ)≤p.length:=(List.length_replicate ..).ge
 have hpos:0< mixed I p:=deg_positive (RingHom.ker_isPrime θ).ne_top
  (standard_good _ _) (standard_ample _ _)
 obtain⟨r,hr⟩:=horizontal hm h hp (hd.le.trans hq) hq
 refine⟨extensionSize E δ r,extension_pos _ _ _,?_⟩
 intro l hl hd'
 obtain⟨s,hs⟩:=horizontal hm h hl (hd.le.trans hd') hd'
 have he:=(hr (r+s) (by omega)).symm.trans (hr r le_rfl)
 rw[hs (r+s) (by omega),mul_right_cancel₀ hpos.ne' he]
end
/- AtlasCarried71 -/
section
variable{K E L ι σ κ:Type} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι][Fintype κ][Fintype σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable{A:Submodule K (MvPolynomial ι K)}{U:κ→ Submodule K (MvPolynomial ι K)}
variable{l:List (Submodule K (MvPolynomial ι K))}
variable{θ:MvPolynomial ι K →ₐ[K] E}{δ:MvPolynomial σ K →ₐ[K] L}
variable{π:MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable{I:Ideal (MvPolynomial ι K)}{J:Ideal (MvPolynomial σ K)}
open scoped nonZeroDivisors
theorem geom_ratios(I:Ideal R)[I.IsPrime]:Ratios (geomPoint I):=by
 intro x
 obtain⟨u,v,hv,hu⟩:=IsFractionRing.div_surjective (R ⧸ I) x
 obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective u
 obtain⟨b,rfl⟩:=Ideal.Quotient.mk_surjective v
 exact⟨a,b,(map_ne_zero_iff (algebraMap (R ⧸ I) (FractionRing (R ⧸ I)))
  (IsFractionRing.injective _ _)).mpr
  (mem_nonZeroDivisors_iff_ne_zero.mp hv),hu⟩
theorem projection_degree[Infinite K](hj:J.IsPrime)
  (π:R →ₐ[K] S)(hd:dim J=dim (J.comap π)):
  ∃d:ℕ,0<d∧ ∀l:List (Submodule K R),ProperList l →
   dim (J.comap π)≤l.length →
   mixed J (l.map (carry π))=(d:ℚ)*mixed (J.comap π) l:=by
 let I:=J.comap π
 let:I.IsPrime:=hj.comap π
 let L:=FractionRing (S ⧸ J)
 let E:=FractionRing (R ⧸ I)
 let ψ:=(geomPoint J).comp π
 have he:RingHom.ker ψ=I:=congrArg (fun Q:Ideal S=>Q.comap π) (ker_geomPoint J)
 let g:=Ideal.Quotient.liftₐ I ψ (fun x hx=>show x∈RingHom.ker ψ by rw[he];exact hx)
 have hg:Function.Injective g:=by
  apply(injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw[←he];exact hx)
 let u:E →ₐ[K] L:=IsFractionRing.liftAlgHom hg
 let:Algebra E L:=u.toRingHom.toAlgebra
 let:IsScalarTower K E L:=IsScalarTower.of_algebraMap_eq fun x=>(u.commutes x).symm
 have h:(geomPoint J).comp π=castTo (geomPoint I) L:=by
  apply AlgHom.ext
  intro x
  change ψ x=u (algebraMap (R ⧸ I) E (Ideal.Quotient.mk I x))
  rw[show u=IsFractionRing.liftAlgHom hg from rfl,IsFractionRing.liftAlgHom_apply,
   IsFractionRing.lift_algebraMap]
  rfl
 have hh:=plane_projection (geom_ratios I) h (by rw[ker_geomPoint,ker_geomPoint];exact hd)
 rw[ker_geomPoint,ker_geomPoint] at hh
 exact hh
end
end Atlas71.Multi
end
end
section
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
section
open Finset Module MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable{K:Type} [Field K]
local notation "P4" => MvPolynomial (Fin 4) K
local notation "D4" => G (Fin 4)
variable{d e:G (Fin 4)}{a:Fin 4 →₀ ℕ}{f g:MvPolynomial (Fin 4) K}
/- AtlasTrap71 -/
section
def trapezoid(d:D4):={x:Fin 4 →₀ ℕ |
  x 0+x 1≤d 0+d 1∧x 1≤d 1∧x 2≤d 2∧x 3≤d 3}
def trap(K:Type)[Field K](d:D4):=restrictSupport K (trapezoid d)
def trapIndex(d:D4):=
 Σ j:Fin (d 1+1),Fin (d 0+d 1-j.val+1)×Fin (d 2+1)×Fin (d 3+1)
instance trap_finite (d:D4):Fintype (trapIndex d):=by unfold trapIndex;infer_instance
def trapEquiv(d:D4):trapezoid d ≃ trapIndex d where
 toFun:=fun ⟨x,hx⟩=>⟨⟨x 1,Nat.lt_succ_iff.mpr hx.2.1⟩,
  ⟨x 0,Nat.lt_succ_iff.mpr (Nat.le_sub_of_add_le hx.1)⟩,
  ⟨x 2,Nat.lt_succ_iff.mpr hx.2.2.1⟩,⟨x 3,Nat.lt_succ_iff.mpr hx.2.2.2⟩⟩
 invFun:=fun ⟨⟨j,hj⟩,⟨i,hi⟩,⟨a,ha⟩,⟨b,hb⟩⟩=>
  ⟨Finsupp.equivFunOnFinite.symm ![i,j,a,b],by
   change i+j≤d 0+d 1∧j≤d 1∧a≤d 2∧b≤d 3
   change i<d 0+d 1-j+1 at hi
   omega⟩
 left_inv:=fun x=>Subtype.ext (by ext i;fin_cases i<;>rfl)
 right_inv:=by rintro ⟨⟨j,hj⟩,⟨i,hi⟩,⟨a,ha⟩,⟨b,hb⟩⟩;rfl
theorem trap_good(K:Type)[Field K](d:D4):Good (trap K d):=by
 let:=Fintype.ofEquiv _ (trapEquiv d).symm
 exact⟨by simp[trap,mem_restrictSupport_iff,trapezoid],
  Module.Finite.of_basis (basisRestrictSupport K _)⟩
theorem trap_sum(u v:ℕ):
  2*(∑i∈range (v+1),(u+v-i+1))=(v+1)*(2*u+v+2):=by
 have ht:(∑i∈range (v+1),(u+v-i+1)) + ∑i∈range (v+1),i=(v+1)*(u+v+1):=by
  rw[←sum_add_distrib]
  exact(sum_congr rfl (g:=fun _=>u+v+1)
   (fun i hi=>by have:=mem_range.mp hi;omega)).trans (by simp)
 have hx:=Finset.sum_range_id_mul_two (v+1)
 rw[Nat.add_sub_cancel] at hx
 nlinarith
theorem trap_rank(K:Type)[Field K](d:D4):
  2*finrank K (trap K d)=(d 1+1)*(2*d 0+d 1+2)*(d 2+1)*(d 3+1):=by
 let:=Fintype.ofEquiv _ (trapEquiv d).symm
 rw[trap,finrank_eq_card_basis (basisRestrictSupport K _),Fintype.card_congr (trapEquiv d)]
 change 2*Fintype.card (Σ j:Fin (d 1+1),Fin (d 0+d 1-j.val+1)×Fin (d 2+1) ×
  Fin (d 3+1))=_
 rw[Fintype.card_sigma]
 simp only[Fintype.card_prod,Fintype.card_fin]
 rw[←sum_mul,←Finset.sum_range (fun i=>d 0+d 1-i+1),←mul_assoc,trap_sum]
 ring
theorem trap_add(K:Type)[Field K](d e:D4):
  trap K (d+e)=trap K d*trap K e:=by
 have he:trapezoid (d+e)=trapezoid d+trapezoid e:=by
  ext x
  simp only[trapezoid,Set.mem_ofPred_eq,Pi.add_apply,Set.mem_add]
  constructor
  · intro hx
    let j:=min (x 1) (d 1)
    let i:=min (x 0) (d 0+d 1-j)
    let y:Fin 4 →₀ ℕ:=Finsupp.equivFunOnFinite.symm
     ![i,j,min (x 2) (d 2),min (x 3) (d 3)]
    have hy:y≤x:=by
     intro t;fin_cases t<;>exact min_le_left _ _
    refine⟨y,?_,x-y,?_,add_tsub_cancel_of_le hy⟩
    · change i+j≤d 0+d 1∧j≤d 1∧min (x 2) (d 2)≤d 2∧min (x 3) (d 3)≤d 3
      unfold i j;omega
    · change x 0-i+(x 1-j)≤e 0+e 1∧x 1-j≤e 1∧x 2-min (x 2) (d 2)≤e 2 ∧
       x 3-min (x 3) (d 3)≤e 3
      unfold i j;omega
  · rintro ⟨u,hu,v,hv,rfl⟩
    simp only[Finsupp.add_apply];omega
 rw[trap,he,restrictSupport_add];rfl
theorem trap_zero(K:Type)[Field K]:trap K (0:D4)=1:=by
 have he:trapezoid (0:D4)=0:=by
  ext x
  constructor
  · intro h
    change x 0+x 1≤0+0∧x 1≤0∧x 2≤0∧x 3≤0 at h
    change x=0
    ext i;rw[Finsupp.zero_apply];fin_cases i
    · change x 0=0;omega
    · change x 1=0;omega
    · change x 2=0;omega
    · change x 3=0;omega
  · rintro rfl;exact⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
 rw[trap,he]
 simp
def trapDirs(K:Type)[Field K](i:Fin 4):=trap K (unitAt i)
theorem trap_piece(K:Type)[Field K](d:D4):
  piece (trapDirs K) d=trap K d:=by
 have hh (s:Finset (Fin 4)):
   piece (trapDirs K) (∑i∈s,d i•unitAt i)=trap K (∑i∈s,d i•unitAt i):=by
  induction s using Finset.induction_on with
  | empty=>rw[sum_empty,piece_zero,trap_zero]
  | @insert i s hi ih=>
   rw[sum_insert hi,piece_add,trap_add,ih]
   congr 1
   generalize d i=a
   induction a with
   | zero=>rw[zero_smul,piece_zero,trap_zero]
   | succ a ih=>rw[succ_nsmul,piece_add,trap_add,ih,piece_unit];rfl
 simpa only[unit_sum] using hh univ
theorem trap_valid(K:Type)[Field K]:Valid (trapDirs K):=by
 have hh:∀i,Good (trapDirs K i):=fun _=>trap_good _ _
 refine⟨hh,ample_coords (product_unit fun i=>(hh i).1) ?_⟩
 intro i
 rw[product,trap_piece,MvPolynomial.X]
 apply(monomial_mem_restrictSupport K).mpr
 left
 fin_cases i<;>simp[trapezoid]
end
/- AtlasTrapRank71 -/
section
def trapWeight(i:Fin 4)(a:Fin 4 →₀ ℕ):=if i=0 then a 0+a 1 else a i
def tops(f:P4)(i:Fin 4):=wt (trapWeight i) f
theorem trapWeight_add(i:Fin 4)(a b:Fin 4 →₀ ℕ):
  trapWeight i (a+b)=trapWeight i a+trapWeight i b:=by
 unfold trapWeight;split<;>simp only[Finsupp.add_apply]<;>omega
theorem tops_mul(hf:f≠0)(hg:g≠0)(i:Fin 4):
  tops (f*g) i=tops f i+tops g i:=sup_weight_mul_field _ (trapWeight_add i) hf hg
theorem trap_mem:f∈trap K d↔tops f 0≤d 0+d 1∧tops f 1≤d 1 ∧
  tops f 2≤d 2∧tops f 3≤d 3:=by
 rw[trap,mem_restrictSupport_iff]
 have h (a:Fin 4 →₀ ℕ):a∈trapezoid d↔trapWeight 0 a≤d 0+d 1 ∧
   trapWeight 1 a≤d 1∧trapWeight 2 a≤d 2∧trapWeight 3 a≤d 3:=by
  simp[trapWeight,trapezoid]
 constructor
 · intro hx
   exact⟨Finset.sup_le fun a ha=>((h a).mp (hx ha)).1,
    Finset.sup_le fun a ha=>((h a).mp (hx ha)).2.1,
    Finset.sup_le fun a ha=>((h a).mp (hx ha)).2.2.1,
    Finset.sup_le fun a ha=>((h a).mp (hx ha)).2.2.2⟩
 · rintro ⟨h₁,h₂,h₃,h₄⟩ a ha
   exact(h a).mpr ⟨(le_sup (f:=trapWeight 0) ha).trans h₁,
    (le_sup (f:=trapWeight 1) ha).trans h₂,
    (le_sup (f:=trapWeight 2) ha).trans h₃,(le_sup (f:=trapWeight 3) ha).trans h₄⟩
def lowerTrap(f:P4)(d:D4):D4:=
 ![d 0-tops f 0+tops f 1,d 1-tops f 1,d 2-tops f 2,d 3-tops f 3]
theorem trap_trim(hf:f≠0)(hd:tops f≤d):
  f*g∈trap K d↔g∈trap K (lowerTrap f d):=by
 by_cases hg:g=0
 · simp[hg]
 have h₀:tops f 0≤d 0:=hd 0
 have h₁:tops f 1≤d 1:=hd 1
 have h₂:tops f 2≤d 2:=hd 2
 have h₃:tops f 3≤d 3:=hd 3
 rw[trap_mem,trap_mem]
 simp only[tops_mul hf hg,show lowerTrap f d 0=d 0-tops f 0+tops f 1 from rfl,
  show lowerTrap f d 1=d 1-tops f 1 from rfl,
  show lowerTrap f d 2=d 2-tops f 2 from rfl,
  show lowerTrap f d 3=d 3-tops f 3 from rfl]
 omega
theorem trap_col(hf:f≠0)(hd:tops f≤d):
  col (Ideal.span {f}) (trap K d)=(finrank K (trap K d):ℤ) -
   finrank K (trap K (lowerTrap f d)):=by
 have:=(trap_good K d).2
 have:=(trap_good K (lowerTrap f d)).2
 have hh:=col_diff (A:=trap K (lowerTrap f d)) (B:=trap K d) (NZ.bot hf)
  (fun _=>(trap_trim hf hd).mpr) (by
   simp only[Submodule.restrictScalars_bot,bot_sup_eq]
   exact fun _=>(trap_trim hf hd).mp)
 rwa[bot_sup_eq,col_bot,col_bot] at hh
def trapSize(d:D4):ℤ:=
 ((d 1:ℤ)+1)*(2*(d 0:ℤ)+d 1+2)*(d 2+1)*(d 3+1)
def trapCost(e d:D4):ℤ:=
 trapSize d-((d 1:ℤ)-e 1+1)*(2*((d 0:ℤ)-e 0+e 1)+(d 1-e 1:ℤ)+2)*
  ((d 2:ℤ)-e 2+1)*((d 3:ℤ)-e 3+1)
theorem trap_eval(K:Type)[Field K](d:D4):
  2*(finrank K (trap K d):ℤ)=trapSize d:=by
 unfold trapSize
 exact_mod_cast trap_rank K d
theorem trap_cost(hf:f≠0)(hd:tops f≤d):
  2*col (Ideal.span {f}) (piece (trapDirs K) d)=trapCost (tops f) d:=by
 rw[trap_piece,trap_col hf hd,mul_sub,trap_eval,trap_eval,trapCost]
 congr 1
 unfold trapSize
 rw[show lowerTrap f d 0=d 0-tops f 0+tops f 1 from rfl,
  show lowerTrap f d 1=d 1-tops f 1 from rfl,
  show lowerTrap f d 2=d 2-tops f 2 from rfl,
  show lowerTrap f d 3=d 3-tops f 3 from rfl,
  Nat.cast_add,Nat.cast_sub (hd 0),Nat.cast_sub (hd 1),
  Nat.cast_sub (hd 2),Nat.cast_sub (hd 3)]
end
/- AtlasTrapSteps71 -/
section
theorem trap_symbol[Infinite K](l:List (Fin 4))(hf:f≠0)(hl:l.length=3)
  (k:ℕ)(h:∀d,steps l (trapCost (tops f)) d=2*k):
  mixed (Ideal.span {f}) (l.map (trapDirs K))=k:=by
 have hh:dim (Ideal.span {f})≤3:=by
  have ht:=(NZ.bot hf).cut_dim (n:=3) (by rw[dim_zero_ideal,Fintype.card_fin])
  rwa[bot_sup_eq] at ht
 unfold mixed
 suffices symbol (Ideal.span {f}) (l.map (trapDirs K))=k by rw[this,Int.cast_natCast]
 refine symbol_value (trap_valid K) (fun D hD=> ?_) (by simpa[hl] using hh) ?_
 · obtain⟨i,_,rfl⟩:=List.mem_map.mp hD;exact⟨i,rfl⟩
 refine⟨tops f,fun d hd=> ?_⟩
 have he:=steps_eq (f:=fun x=>(2:ℤ)*col (Ideal.span {f}) (piece (trapDirs K) x))
  (g:=trapCost (tops f)) l (fun _ hx=>trap_cost hf hx) d hd
 rw[steps_scale,moves_piece,h] at he
 exact mul_left_cancel₀ (by norm_num:(2:ℤ)≠0) he
theorem trap_step1(e d:D4):steps [0,2,3] (trapCost e) d=2*e 1:=by
 simp[steps,step,trapCost,trapSize,unitAt]
 ring
theorem trap_step0(e d:D4):steps [1,2,3] (trapCost e) d=2*e 0:=by
 simp[steps,step,trapCost,trapSize,unitAt]
 ring
theorem trap_step3(e d:D4):steps [1,1,2] (trapCost e) d=2*e 3:=by
 simp[steps,step,trapCost,trapSize,unitAt]
 ring
theorem trap_step2(e d:D4):steps [1,1,3] (trapCost e) d=2*e 2:=by
 simp[steps,step,trapCost,trapSize,unitAt]
 ring
end
end
/- AtlasGeomBase71 -/
section
open Module MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable{σ τ K L ι:Type} [Field K][Field L][Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial σ L
variable{I:Ideal (MvPolynomial σ K)}{b:Basis ι K L}
variable{x:σ→K}{s:Finset ι}{a:ι→MvPolynomial σ K}
theorem expand(b:Basis ι K L)(f:B):
  ∃s:Finset ι, ∃a:ι→ A,f= ∑i∈s,C (b i)*original L (a i):=by
 let s:=f.support.biUnion fun d=>(b.repr (f.coeff d)).support
 let a:=fun i=> ∑d∈f.support,monomial d ((b.repr (f.coeff d)) i)
 refine⟨s,a,?_⟩
 simp only[a,map_sum,Finset.mul_sum]
 rw[sum_comm]
 conv=>lhs;rw[as_sum f]
 refine sum_congr rfl fun d hd=> ?_
 have he:(∑i∈s,(b.repr (f.coeff d)) i•b i)=f.coeff d:=by
  refine(Finset.sum_subset (show(b.repr (f.coeff d)).support⊆s from
   fun _ hi=>mem_biUnion.mpr ⟨d,hd,hi⟩) ?_).symm.trans (b.linearCombination_repr _)
  intro i _ hi
  rw[Finsupp.notMem_support_iff.mp hi,zero_smul]
 conv=>lhs;rw[←he,map_sum]
 refine sum_congr rfl fun i _=> ?_
 rw[original,map_monomial,C_mul_monomial,Algebra.smul_def,mul_comm]
def ascend(L:Type)[Field L][Algebra K L](x:σ→K):=
 fun i=>algebraMap K L (x i)
theorem ascend_eval(L:Type)[Field L][Algebra K L](x:σ→K)(g:A):
  aeval (ascend L x) (original L g)=algebraMap K L (aeval x g):=by
 induction g using MvPolynomial.induction_on with
 | C c=>simp[original]
 | add f g hf hg=>simp only[map_add,hf,hg]
 | mul_X f i hf=>rw[map_mul,map_mul,hf,map_mul,map_mul];simp[original,ascend]
theorem expand_point:
  aeval (ascend L x) (∑i∈s,C (b i)*original L (a i))=0↔
   ∀i∈s,aeval x (a i)=0:=by
 have he:aeval (ascend L x) (∑i∈s,C (b i)*original L (a i)) =
   ∑i∈s,aeval x (a i)•b i:=by
  rw[map_sum]
  apply sum_congr rfl
  intro i hi
  rw[map_mul,ascend_eval,aeval_C,Algebra.smul_def,mul_comm]
  rfl
 rw[he]
 exact⟨fun h=>linearIndependent_iff'.mp b.linearIndependent s (fun i=>aeval x (a i)) h,
  fun h=>sum_eq_zero fun i hi=>by rw[h i hi,zero_smul]⟩
def overIdeal(L:Type)[Field L][Algebra K L](I:Ideal A):Ideal (MvPolynomial σ L):=
 Ideal.map (original L) I
theorem over_zero(h:(∑i∈s,C (b i)*original L (a i))∈overIdeal L I)
  (hx:x∈zeroLocus K I):∀i∈s,aeval x (a i)=0:=by
 have he:overIdeal L I≤RingHom.ker (aeval (ascend L x):B →ₐ[L] L):=by
  apply Ideal.map_le_iff_le_comap.mpr
  intro g hg
  rw[Ideal.mem_comap,RingHom.mem_ker,ascend_eval,hx g hg,map_zero]
 exact expand_point.mp (he h)
variable[Finite σ][IsAlgClosed K]
theorem in_over(hp:I.IsPrime):
  (∑i∈s,C (b i)*original L (a i))∈overIdeal L I↔ ∀i∈s,a i∈I:=by
 constructor
 · intro h i hi
   rw[←IsPrime.vanishingIdeal_zeroLocus (K:=K) I]
   exact fun x hx=>over_zero h hx i hi
 intro h
 exact Ideal.sum_mem _ fun i hi=>Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h i hi))
theorem over_prime(L:Type)[Field L][Algebra K L](hp:I.IsPrime):
  (overIdeal L I).IsPrime:=by
 let b:=Module.Free.chooseBasis K L
 have hv:∀x∈zeroLocus K I,overIdeal L I≤RingHom.ker
   (aeval (ascend L x):MvPolynomial σ L →ₐ[L] L):=by
  intro x hx
  apply Ideal.map_le_iff_le_comap.mpr
  intro g hg
  rw[Ideal.mem_comap,RingHom.mem_ker,ascend_eval,hx g hg,map_zero]
 refine⟨?_,?_⟩
 · intro he
   apply hp.ne_top
   rw[←IsPrime.vanishingIdeal_zeroLocus (K:=K) I]
   apply(Ideal.eq_top_iff_one _).mpr
   intro x hx
   have h₁:=hv x hx (show(1:MvPolynomial σ L)∈overIdeal L I by rw[he];exact Submodule.mem_top)
   rw[RingHom.mem_ker,map_one] at h₁
   exact(one_ne_zero h₁).elim
 intro f g h
 obtain⟨s,a,rfl⟩:=expand b f
 obtain⟨t,c,rfl⟩:=expand b g
 rw[in_over hp,in_over hp]
 by_contra! he
 obtain⟨⟨i,hi,ha⟩,⟨j,hj,hc⟩⟩:=he
 have ht:a i*c j∈I:=by
  rw[←IsPrime.vanishingIdeal_zeroLocus (K:=K) I]
  intro x hx
  have hh:=hv x hx h
  rw[RingHom.mem_ker,map_mul,mul_eq_zero,expand_point,expand_point] at hh
  rw[map_mul,mul_eq_zero]
  exact hh.imp (fun t=>t i hi) (fun t=>t j hj)
 exact(hp.mem_or_mem ht).elim ha hc
end
end Atlas71.Multi
end
end
end
end
end
