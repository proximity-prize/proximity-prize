-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart175
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace dRp.adI
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 510000
set_option maxRecDepth 14000
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR kfk d0b kfX kbG kfL ke9 kfW)
open dZX.dZY (dZ1 fuu kbT ftH hasse2 kdH kdI kdJ kdL kdK ftU ft0 ftM ftL ft7 kc7 kc6 kgc kco kfT kb1 kdn)
open dRo.dRr (ftm ftI ftK ftx fup fuq fur khc)
open dRo.dRq
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
variable{h g n:ℕ}{D:dZ0 h}{Crt:dZR D}{i:Fin 2}{P:dZ1}
lemma mBB(i:Fin 2)(a:ℕ)(P:dZ1):
  src i (kgc i a P)=(a+1)•kgc i (a+1) P:=by
 rw[←kdO]
 apply MvPolynomial.ext;intro e
 apply Polynomial.ext;intro b
 apply MvPolynomial.ext;intro s
 change ftM (kgc i 1 (kgc i a P)) e b s =
  ftM ((a+1)•kgc i (a+1) P) e b s
 rw[←Nat.cast_smul_eq_nsmul L,dZX.dZY.ftO,
  kco,kfT,Nat.choose_one_right]
 change _*ftM (kgc i a P) e b (s+Finsupp.single i 1)=_
 rw[kco,kfT,kco,kfT,
  Finsupp.add_apply,Finsupp.single_eq_same,add_assoc s,←Finsupp.single_add,
  add_comm 1 a,←add_assoc,←mul_assoc,←mul_assoc,←Nat.cast_mul,←Nat.cast_mul]
 have hk:=Nat.choose_mul_succ_eq (s i+a) a
 rw[show s i+a+1-a=s i+1 by omega,mul_comm _ (s i+a+1),
  Nat.add_one_mul_choose_eq] at hk
 rw[show s i+1+a=s i+a+1 by omega,mul_comm (s i+1),←hk,mul_comm _ (a+1)]
lemma mBz(i:Fin 2)(a:ℕ)(P:dZ1):
  src i (a•P)=a•src i P:=by
 induction a with
 | zero=>simp
 | succ a ih=>rw[succ_nsmul,(src i).map_add,ih,succ_nsmul]
lemma kdR(i:Fin 2)(a:ℕ)(P:dZ1):
  (src i)^[a] P=a.factorial•kgc i a P:=by
 induction a with
 | zero=>simp[fux]
 | succ a ih=>
  rw[Function.iterate_succ_apply',ih,mBz,mBB,smul_smul,
   Nat.factorial_succ,mul_comm]
lemma khl.ke2(hv:P∈ful Crt i n g)
  {a:ℕ}(ha:a≤g):
  khl (D.block i) (fuC i Crt) n ((src i)^[a] P):=by
 have hq:=fuz Crt i n g hv
 have h0:MvPolynomial.C ((block (D.block i))^n)∣shift (D.block i)
   (fuC i Crt) (kgc i a P):=hq a ha
 rw[map_pow] at h0
 rw[khl,kdR,map_nsmul,nsmul_eq_mul]
 exact dvd_mul_of_dvd_right h0 _
lemma mBu(hv:P∈ful Crt 0 n g)
  {a:ℕ}(ha:a≤g)(b l j:ℕ):
  khl (D.block 0) (fuC 0 Crt) (n-3*l) (mixed l j (mixed a b P)):=by
 rw[mixed,(kfZ 1 0).iterate_iterate j l,mixed,←Function.iterate_add_apply,
  (kfZ 1 0).iterate_iterate (j+b) a P]
 exact(khl.ke2 (kd3 hv (j+b)) ha).mBi (D.monic 0).ne_zero 0 l
lemma mBA(hv:P∈ful Crt 1 n g)
  {b:ℕ}(hb:b≤g)(a l j:ℕ):
  khl (D.block 1) (fuC 1 Crt) (n-3*j) (mixed l j (mixed a b P)):=by
 rw[mixed,mixed,(kfZ 0 1).iterate_iterate l b,←Function.iterate_add_apply (src 0) l a P]
 exact(khl.ke2 (kd3 hv (l+a)) hb).mBi (D.monic 1).ne_zero 1 j
end
end
section
set_option maxHeartbeats 1380000
set_option maxRecDepth 14000
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR kfk d0b kfX kbG kfL ke9 kfW)
open dZX.dZY (dZ1 fuu kbT ftH hasse2 kdH kdI kdJ kdL kdK ftU ft0 ftM ftL ft7 kc7 kc6 kgc kco kfT kb1 kdn)
open dRo.dRr (ftm ftI ftK ftx fup fuq fur khc)
open dRo.dRq
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open dZX.dZY (mjp)
abbrev atL(P:dZ1) (z:K) (sℓ:Polynomial L):Polynomial L:=
 MvPolynomial.eval₂Hom (Polynomial.mapRingHom (kc7 z)) ![sℓ,sℓ.derivative,hasse2 sℓ] P
theorem mBs{word:I→ L}{m:ℕ}{P:dZ1}(hP:P∈ft7 word m)
  (z:K)(S:Polynomial L)(k:I)(hhit:(S).eval (d0b k)=word k):
  (Polynomial.X-Polynomial.C (d0b k))^m∣atL P z S:=by
 let x:=d0b k
 let r:=word k
 let sL:=S
 let t:Polynomial L:=Polynomial.X-Polynomial.C x
 let η:Polynomial L:=sL-Polynomial.C r-t*sL.derivative+t^2*hasse2 sL
 have hη:t^3∣η:=mjp sL x r hhit
 let baseEv:Polynomial ftJ →+* Polynomial L:=
  Polynomial.eval₂RingHom (Polynomial.C.comp (kc7 z)) t
 let evPhys:dZ1 →+* Polynomial L:=
  MvPolynomial.eval₂Hom baseEv ![η,sL.derivative,hasse2 sL]
 have hcomp:evPhys (ftL x r P)=atL P z S:=by
  have hbase_comp:∀q:Polynomial ftJ,
    baseEv (Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L ftJ (Polynomial ftJ))
     (Polynomial.X (R:=ftJ)+Polynomial.C (MvPolynomial.C x))
     (fun _=>Commute.all _ _) q)=q.map (kc7 z):=by
   intro q
   induction q using Polynomial.induction_on' with
   | add p₁ p₂ hp₁ hp₂=>simp only[map_add,Polynomial.map_add,hp₁,hp₂]
   | monomial n c=>
    rw[Polynomial.eval₂AlgHom_apply,Polynomial.eval₂_monomial]
    change baseEv (Polynomial.C c*(Polynomial.X+Polynomial.C (MvPolynomial.C x))^n) =
     (Polynomial.monomial n c).map (kc7 z)
    simp only[map_mul,map_pow,map_add,baseEv,Polynomial.coe_eval₂RingHom,
     Polynomial.eval₂_C,Polynomial.eval₂_X,RingHom.comp_apply,Polynomial.map_monomial,t]
    have hce:kc7 z (MvPolynomial.C x)=x:=by simp[kc7]
    rw[hce,sub_add_cancel,Polynomial.C_mul_X_pow_eq_monomial]
  have hhom:evPhys.comp (ftL x r).toRingHom =
    MvPolynomial.eval₂Hom (Polynomial.mapRingHom (kc7 z))
     ![sL,sL.derivative,hasse2 sL]:=by
   apply MvPolynomial.ringHom_ext
   · intro q
     have h1:ftL x r (MvPolynomial.C q) =
       MvPolynomial.C (Polynomial.eval₂AlgHom (IsScalarTower.toAlgHom L ftJ (Polynomial ftJ))
        (Polynomial.X (R:=ftJ)+Polynomial.C (MvPolynomial.C x))
        (fun _=>Commute.all _ _) q):=by
      simp only[ftL,AlgHom.coe_comp,Function.comp_apply,MvPolynomial.mapAlgHom_apply,
       MvPolynomial.map_C,AlgHom.coe_restrictScalars',MvPolynomial.aeval_C,
       Algebra.algebraMap_eq_smul_one,MvPolynomial.smul_eq_C_mul,mul_one]
      rfl
     change evPhys (ftL x r (MvPolynomial.C q))=_
     rw[h1]
     simp only[evPhys,MvPolynomial.eval₂Hom_C,Polynomial.coe_mapRingHom]
     exact hbase_comp q
   · intro j
     fin_cases j
     · have h1:ftL x r (MvPolynomial.X 0) =
         MvPolynomial.C (Polynomial.C (MvPolynomial.C r))+MvPolynomial.X 0 +
          MvPolynomial.C (Polynomial.X (R:=ftJ))*MvPolynomial.X 1 -
          MvPolynomial.C ((Polynomial.X (R:=ftJ))^2)*MvPolynomial.X 2:=by
        simp[ftL]
       simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero]
       change evPhys (ftL x r (MvPolynomial.X 0))=sL
       rw[h1]
       simp only[evPhys,map_sub,map_add,map_mul,map_pow,MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X',Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
        Matrix.cons_val_two,Matrix.tail_cons,baseEv,Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C,Polynomial.eval₂_X,RingHom.comp_apply,η]
       have hcr:kc7 z (MvPolynomial.C r)=r:=by simp[kc7]
       rw[hcr];ring
     · simp[ftL,evPhys]
     · simp[ftL,evPhys]
  exact RingHom.congr_fun hhom P
 rw[←hcomp]
 let Q:=ftL x r P
 change t^m∣evPhys Q
 rw[Q.as_sum,map_sum]
 apply Finset.dvd_sum
 intro e _
 change t^m∣MvPolynomial.eval₂Hom baseEv ![η,sL.derivative,hasse2 sL] (MvPolynomial.monomial e (Q.coeff e))
 rw[MvPolynomial.eval₂Hom_monomial]
 have he:baseEv (Q.coeff e)= ∑a∈(Q.coeff e).support,
   Polynomial.C (kc7 z ((Q.coeff e).coeff a))*t^a:=by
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
    simpa[ftM,Q] using hP k e a u hlt
   simp[hzero]
 · have hge:m≤a+3*e 0:=by omega
   have hprod:t^(3*e 0)∣e.prod (fun j n=>(![η,sL.derivative,hasse2 sL] j)^n):=by
    rw[Finsupp.prod_fintype _ _ (by intro j;simp),Fin.prod_univ_three]
    simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
     Matrix.cons_val_two,Matrix.tail_cons]
    rw[pow_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hη (e 0)) _) _
   have hmul:t^(a+3*e 0) ∣
     Polynomial.C (kc7 z ((Q.coeff e).coeff a))*t^a *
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
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR kfk d0b kfX kbG kfL ke9 kfW)
open dZX.dZY (dZ1 fuu kbT ftH hasse2 kdH kdI kdJ kdL kdK ftU ft0 ftM ftL ft7 kc7 kc6 kgc kco kfT kb1 kdn)
open dRo.dRr (ftm ftI ftK ftx fup fuq fur khc)
open dRo.dRq
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open dZV (lEy Row jet dZZ j4k)
open kbI (line hOl kcp ke6)
variable{τ:ℕ}
private def mBp(τ:ℕ)(F:Polynomial (Polynomial lEy))(b:ℕ):Prop:=
 ∀j,(F.coeff j).natDegree≤b+τ*j
private theorem mBw{F G:Polynomial (Polynomial lEy)}{a b:ℕ}
  (hF:mBp τ F a)(hG:mBp τ G b):mBp τ (F*G) (a+b):=by
 intro j
 rw[Polynomial.coeff_mul]
 apply natDegree_sum_le_of_forall_le
 intro ij hij
 have hsum:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
 refine natDegree_mul_le.trans ((Nat.add_le_add (hF ij.1) (hG ij.2)).trans ?_)
 rw[←hsum,Nat.mul_add]
 omega
private theorem mBv(f:Polynomial lEy){a:ℕ}(hf:f.natDegree≤a):
  mBp τ (Polynomial.C f) a:=by
 intro j
 by_cases h:j=0
 · simpa[h] using hf
 · simp[Polynomial.coeff_C,h]
private theorem mBy{ι:Type*}(A:Finset ι)
  (f:ι→ Polynomial (Polynomial lEy))(b:ι→ℕ)(hf:∀i∈A,mBp τ (f i) (b i)):
  mBp τ (∏i∈A,f i) (∑i∈A,b i):=by
 classical
 induction A using Finset.induction_on with
 | empty=>simpa using mBv (τ:=τ) (1:Polynomial lEy) (a:=0) (by simp)
 | insert i A hi ih=>
  rw[Finset.prod_insert hi,Finset.sum_insert hi]
  exact mBw (hf i (Finset.mem_insert_self _ _))
   (ih fun k hk=>hf k (Finset.mem_insert_of_mem hk))
private theorem mBx{f:Polynomial (Polynomial lEy)}{b:ℕ}
  (hf:mBp τ f b)(n:ℕ):mBp τ (f^n) (b*n):=by
 induction n with
 | zero=>simpa using mBv (τ:=τ) (1:Polynomial lEy) (a:=0) (by simp)
 | succ n ih=>
  rw[pow_succ,Nat.mul_succ]
  exact mBw ih hf
theorem dNU{k:ℕ}(hk:2≤k)(Q:Row 3)(T U:Polynomial lEy)(t:ℕ)
  (hQ:∀a∈Q.support,(Q.coeff a).natDegree + ∑i∈a.support,(k-i.val)*a i≤t)(hT:T.natDegree≤k)(hU:U.natDegree≤k+τ)
  (j:ℕ): ((line Q T U).coeff j).natDegree≤t+τ*j:=by
 let b (i:Fin 3):ℕ:=k-i.val
 let F (i:Fin 3):Polynomial (Polynomial lEy):=
  Polynomial.C (dZV.jet T i)+Polynomial.C (dZV.jet U i)*Polynomial.X
 have hF (i:Fin 3):mBp τ (F i) (b i):=by
  intro j0
  have ht: (dZV.jet T i).natDegree≤b i:=
   (natDegree_hasseDeriv_le T i.val).trans (Nat.sub_le_sub_right hT _)
  have hu: (dZV.jet U i).natDegree≤b i+τ:=by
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
 have hterm:=mBw (mBv (Q.coeff a) le_rfl)
  (mBy a.support (fun i=>F i^a i) (fun i=>b i*a i)
   (fun i _=>mBx (hF i) (a i))) j
 exact hterm.trans (Nat.add_le_add_right (hQ a ha) _)
end
end
section
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR kfk d0b kfX kbG kfL ke9 kfW)
open dZX.dZY (dZ1 fuu kbT ftH hasse2 kdH kdI kdJ kdL kdK ftU ft0 ftM ftL ft7 kc7 kc6 kgc kco kfT kb1 kdn)
open dRo.dRr (ftm ftI ftK ftx fup fuq fur khc)
open dRo.dRq
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open dZV (lEy Row jet dZZ j4k)
open kbI (line hOl kcp ke6)
lemma mBr(F:Polynomial (Polynomial L)){q:Polynomial L}(hq:q≠0)
  (h:∀c:L,q∣F.eval (Polynomial.C c))(j:ℕ):q∣F.coeff j:=by
 by_cases h0:F.coeff j=0
 · rw[h0];exact dvd_zero _
 rw[IsAlgClosed.dvd_iff_roots_le_roots hq h0,Multiset.le_iff_count]
 intro x
 rw[Polynomial.count_roots,Polynomial.count_roots,Polynomial.le_rootMultiplicity_iff h0]
 exact kcp F x _ (fun c=>(Polynomial.pow_rootMultiplicity_dvd q x).trans (h c)) j
abbrev specialize(P:dZ1) (z:K):Row 3:=
 MvPolynomial.map (Polynomial.mapRingHom (kc7 z)) P
lemma mBq(P:dZ1)(z:K)(T:Polynomial L):
  j4k (specialize P z) T=atL P z T:=by
 change MvPolynomial.eval (jet T) (MvPolynomial.map _ P)=_
 rw[MvPolynomial.eval_map]
 have jets:jet T (n:=3)= ![T,T.derivative,hasse2 T]:=by
  funext i
  fin_cases i<;>simp[jet,hasse2,Polynomial.hasseDeriv_one]
 rw[jets]
 rfl
lemma aNp(k:ℕ)(hk:2≤k)(e:Fin 3 →₀ ℕ):
  (∑i∈e.support,(k-i.val)*e i)+ft0 e=ftU e*k:=by
 change e.sum (fun i a=>(k-i.val)*a)+_=_
 rw[Finsupp.sum_fintype _ _ (by intro i;simp),Fin.sum_univ_three]
 simp only[Fin.val_zero,Fin.val_one,Fin.val_two,Nat.sub_zero,ft0,ftU]
 have h1:=Nat.sub_add_cancel (show 1≤k by omega)
 have h2:=Nat.sub_add_cancel hk
 nlinarith [congrArg (fun x=>x*e 1) h1,congrArg (fun x=>x*e 2) h2]
end
end
section
set_option maxHeartbeats 530000
set_option maxRecDepth 14000
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR kfk d0b kfX kbG kfL ke9 kfW)
open dZX.dZY (dZ1 fuu kbT ftH hasse2 kdH kdI kdJ kdL kdK ftU ft0 ftM ftL ft7 kc7 kc6 kgc kco kfT kb1 kdn)
open dRo.dRr (ftm ftI ftK ftx fup fuq fur khc)
open dRo.dRq
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open dZV (lEy Row jet dZZ j4k)
open kbI (line hOl kcp ke6)
variable{D w t u A₀ A₁ k W m τ:ℕ}{P:dZ1}
lemma mBt(hP:P∈fub D w t u A₀ A₁ k W)(hk:2≤k)
  (z:K)(e:Fin 3 →₀ ℕ)(he:e∈(specialize P z).support):
  ((specialize P z).coeff e).natDegree + ∑i∈e.support,(k-i.val)*e i≤W-1:=by
 rw[MvPolynomial.mem_support_iff,specialize,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom] at he
 rw[specialize,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom]
 set d0:=((P.coeff e).map (kc7 z)).natDegree
 have hnz:((P.coeff e).map (kc7 z)).coeff d0≠0:=
  Polynomial.leadingCoeff_ne_zero.mpr he
 rw[Polynomial.coeff_map] at hnz
 have hne:(P.coeff e).coeff d0≠0:=fun h=>hnz (by rw[h,map_zero])
 have hmem_s:((P.coeff e).coeff d0).support.Nonempty:=MvPolynomial.support_nonempty.mpr hne
 obtain⟨s,hs⟩:=hmem_s
 have hel:fuD D w t u A₀ A₁ k W e d0 s:=by
  by_contra hnot;exact MvPolynomial.mem_support_iff.mp hs (hP e d0 s hnot)
 have hb:=hel.2.2
 have hs:=aNp k hk e
 omega
lemma dNV(hP:P∈fub D w t u A₀ A₁ k W)(hk:2≤k)
  (hW:0<W)(z:K){T U:Polynomial L}(hT:T.natDegree≤k)
  (hU:U.natDegree≤k+τ)(j:ℕ):
  ((line (specialize P z) T U).coeff j).natDegree<W+τ*j:=by
 have hq:=dNU hk _ T U (W-1) (mBt hP hk z) hT hU j
 omega
lemma kex(hP:P∈fub D w t u A₀ A₁ k W)(a b:ℕ):
  mixed a b P∈fub D w t u A₀ A₁ k W:=by
 have dGy (i:Fin 2) (m:ℕ) (Q:dZ1)
   (hq:Q∈fub D w t u A₀ A₁ k W):
   (src i)^[m] Q∈fub D w t u A₀ A₁ k W:=by
  induction m with
  | zero=>exact hq
  | succ m ih=>
   rw[Function.iterate_succ_apply', ←kdO]
   exact mvu _ _ ih
 exact dGy 1 b _ (dGy 0 a _ hP)
lemma keC{word:I→ L}(hP:P∈ft7 word m)(a b:ℕ):
  mixed a b P∈ft7 word m:=by
 have dGy (i:Fin 2) (r:ℕ) (Q:dZ1) (hq:Q∈ft7 word m):
   (src i)^[r] Q∈ft7 word m:=by
  induction r with
  | zero=>exact hq
  | succ m ih=>
   rw[Function.iterate_succ_apply', ←kdO]
   exact mvo _ _ _ _ ih
 exact dGy 1 b _ (dGy 0 a _ hP)
end
end
section
set_option maxHeartbeats 650000
set_option maxRecDepth 14000
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR kfk d0b kfX kbG kfL ke9 kfW)
open dZX.dZY (dZ1 fuu kbT ftH hasse2 kdH kdI kdJ kdL kdK ftU ft0 ftM ftL ft7 kc7 kc6 kgc kco kfT kb1 kdn)
open dRo.dRr (ftm ftI ftK ftx fup fuq fur khc)
open dRo.dRq
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open dZV (lEy Row jet dZZ j4k)
open kbI (line hOl kcp ke6)
variable{D w t u A₀ A₁ k W m τ:ℕ}{P:dZ1}
open ieG (akH kei beZ keh)
variable{word:I→ L}{S T:ℕ}{z:K}{f:Polynomial K}
theorem a6O(hP:P∈fub D w t u A₀ A₁ k W)(hk:2≤k)
  (hW:0<W)(hp:P∈ft7 word S)(hdeg:(a7X f).natDegree≤k)
  (akt:Finset I)(hcard:T≤akt.card)
  (hhits:∀j∈akt,(a7X f).eval (d0b j)=word j)
  {H B:Polynomial L}(hH:H≠0)(hB:B≠0)(hnode:∀j,B.eval (d0b j)≠0)
  (hPole:∀F,H∣F-a7X f→B∣atL P z F)
  (hsize:T+H.natDegree+2≤k+τ)
  (ad3:W+τ*m≤S*T+B.natDegree):
  dZZ (specialize P z) (a7X f) (m+1):=by
 obtain⟨A,hsub,hcardA⟩:=Finset.exists_subset_card_eq hcard
 let R:=akH d0b A
 have hR:R≠0:=(beZ d0b A).ne_zero
 apply ke6 _ _ (R*H) (mul_ne_zero hR hH)
 intro V hV j hj
 let U:=R*H*V
 let F:=line (specialize P z) (a7X f) U
 have hU:U.natDegree≤k+τ:=by
  have hlen:R.natDegree=T:=(kei _ _).trans hcardA
  exact Polynomial.natDegree_mul_le.trans (by
   rw[Polynomial.natDegree_mul hR hH,hlen]
   omega)
 have hA (i:I) (hi:i∈A):
   (Polynomial.X-Polynomial.C (d0b i))^S∣F.coeff j:=by
  apply kcp F _ _
  intro c
  rw[show F=_ from rfl,hOl,mBq]
  apply mBs hp
  have hzero:R.eval (d0b i)=0:=keh d0b A i hi
  simp only[Polynomial.eval_add,Polynomial.eval_smul,U,Polynomial.eval_mul,hzero,zero_mul,
   smul_zero,add_zero]
  exact hhits i (hsub hi)
 have hpole:B∣F.coeff j:=by
  apply mBr F hB
  intro c
  rw[show F=_ from rfl,hOl,mBq]
  apply hPole
  rw[add_sub_cancel_left,Algebra.smul_def]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
 change F.coeff j=0
 by_contra hne
 have hjm:j≤ m:=Nat.le_of_lt_succ hj
 have hlt:(F.coeff j).natDegree<S*T+B.natDegree:=
  (dNV hP hk hW z hdeg hU j).trans_le
   ((Nat.add_le_add_left (Nat.mul_le_mul_left τ hjm) W).trans ad3)
 obtain⟨q,hq⟩:=hpole
 have hnq:q≠0:=fun e=>hne (by rw[hq,e,mul_zero])
 rw[hq,Polynomial.natDegree_mul hB hnq] at hlt
 have hinj:Function.Injective d0b:=(algebraMap K L).injective.comp node.injective
 apply hnq
 apply kW4.kXm A d0b hinj S
 · intro i hi
   have cop:IsCoprime (Polynomial.X-Polynomial.C (d0b i)) B:=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
     rw[Polynomial.dvd_iff_isRoot];exact hnode i)
   exact cop.pow_left.dvd_of_dvd_mul_left (hq ▸ hA i hi)
 · rw[hcardA];omega
end
end
end dRp.adI
