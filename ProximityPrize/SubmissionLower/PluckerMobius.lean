import ProximityPrize.SubmissionLower.LegacyPart166
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option autoImplicit false
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
namespace dRo.dRq
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Polynomial MvPolynomial Finset
open dRo.dRr (ftm fup ftk ft4 ft6 ftP)
open dZX.dZY (kbT ftH hasse2 kdH kdI kdJ kdL)
open dZW (ke9)
open kbE (Seed kbN Exponent residue)
open scoped Polynomial BigOperators
def kgb{R:Type} [CommSemiring R](P:kbT R)
  (e:Fin 3 →₀ ℕ)(a:ℕ)(u:Exponent):R:=
 ((P.coeff e).coeff a).coeff u
def fuv{F:Type} [Field F](H:Polynomial F)(lift:Polynomial (kbN F)):
  kbT F →ₐ[F] ftH (kbN F):=
 let h:Polynomial (kbN F):=H.map (algebraMap F (kbN F))
 { toRingHom:=MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap (Seed F) (kbN F))))
    (fun j:Fin 3=>
     ![MvPolynomial.C h*MvPolynomial.X 0+MvPolynomial.C lift,
      MvPolynomial.C h*MvPolynomial.X 1+MvPolynomial.C h.derivative*MvPolynomial.X 0 +
       MvPolynomial.C lift.derivative,
      MvPolynomial.C h*MvPolynomial.X 2+MvPolynomial.C h.derivative*MvPolynomial.X 1 +
       MvPolynomial.C (hasse2 h)*MvPolynomial.X 0+MvPolynomial.C (hasse2 lift)] j)
   commutes':=fun c=>by
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C (Polynomial.C (MvPolynomial.C c)))=_
    rw[MvPolynomial.eval₂Hom_C,RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.map_C]
    change MvPolynomial.C (Polynomial.C (algebraMap (Seed F) (kbN F) (MvPolynomial.C c))) =
     MvPolynomial.C (Polynomial.C (algebraMap F (kbN F) c))
    rw[IsScalarTower.algebraMap_apply F (Seed F) (kbN F),MvPolynomial.algebraMap_eq] }
section LocalHasseY
variable{F:Type} [Field F]
def kdM(r:ℕ):ftk F →ₗ[F] ftk F where
 toFun P:= ∑e∈P.support,
  if r≤e 0 then
   ((e 0).choose r:F)•MvPolynomial.monomial (e-Finsupp.single 0 r) (P.coeff e)
  else 0
 map_add' P Q:=by
  classical
  let f (X0:ftk F) (e:Fin 3 →₀ ℕ):ftk F:=
   if r≤e 0 then ((e 0).choose r:F)•MvPolynomial.monomial (e-Finsupp.single 0 r) (X0.coeff e) else 0
  have h0 (X0:ftk F) (e:Fin 3 →₀ ℕ) (he:e∉X0.support):f X0 e=0:=by
   simp[f,MvPolynomial.notMem_support_iff.mp he]
  have hsub1:(P+Q).support⊆P.support ∪ Q.support:=MvPolynomial.support_add
  change ∑e∈(P+Q).support,f (P+Q) e=(∑e∈P.support,f P e) + ∑e∈Q.support,f Q e
  rw[Finset.sum_subset hsub1 (fun e _ hnot=>h0 _ e hnot),
   Finset.sum_subset Finset.subset_union_left (fun e _ hnot=>h0 _ e hnot),
   Finset.sum_subset Finset.subset_union_right (fun e _ hnot=>h0 _ e hnot),
   ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro e _
  simp only[f]
  split_ifs<;>simp[MvPolynomial.coeff_add,map_add,smul_add]
 map_smul' c P:=by
  classical
  let f (X0:ftk F) (e:Fin 3 →₀ ℕ):ftk F:=
   if r≤e 0 then ((e 0).choose r:F)•MvPolynomial.monomial (e-Finsupp.single 0 r) (X0.coeff e) else 0
  have hsub:(c•P).support⊆P.support:=MvPolynomial.support_smul
  change ∑e∈(c•P).support,f (c•P) e=c • ∑e∈P.support,f P e
  rw[Finset.sum_subset hsub (fun e _ hnot=>by
     have h0:(c•P).coeff e=0:=MvPolynomial.notMem_support_iff.mp hnot
     simp only[f,h0,map_zero,smul_zero,ite_self]),
   Finset.smul_sum]
  apply Finset.sum_congr rfl;intro e _
  simp only[f]
  split_ifs
  · rw[MvPolynomial.coeff_smul, ←MvPolynomial.smul_monomial,smul_comm]
  · simp
lemma kdN(r:ℕ)(e:Fin 3 →₀ ℕ)(p:Polynomial F):
  kdM r (MvPolynomial.monomial e p) =
   if r≤e 0 then ((e 0).choose r:F)•MvPolynomial.monomial (e-Finsupp.single 0 r) p else 0:=by
 classical
 by_cases hp:p=0
 · subst hp;simp[kdM]
 · change ∑d∈(MvPolynomial.monomial e p).support,_=_
   rw[MvPolynomial.support_monomial,if_neg hp,Finset.sum_singleton,MvPolynomial.coeff_monomial,
    if_pos rfl]
theorem eval₂_add_hasseY{R:Type*} [CommRing R][Algebra F R]
  (base:Polynomial F →+* R)(hbase:∀c:F,base (Polynomial.C c)=algebraMap F R c)
  (y Δ z v:R)(D:ℕ)(P:ftk F)(hP:∀e∈P.support,e 0≤D):
  MvPolynomial.eval₂Hom base ![y+Δ,z,v] P =
   ∑r∈Finset.range (D+1),
    Δ^r*MvPolynomial.eval₂Hom base ![y,z,v] (kdM r P):=by
 classical
 conv_lhs=>rw[P.as_sum,map_sum]
 have hterm (e:Fin 3 →₀ ℕ) (he:e∈P.support):
   MvPolynomial.eval₂Hom base ![y+Δ,z,v] (MvPolynomial.monomial e (P.coeff e)) =
    ∑r∈Finset.range (D+1),
     Δ^r*MvPolynomial.eval₂Hom base ![y,z,v] (kdM r (MvPolynomial.monomial e (P.coeff e))):=by
  have heD:e 0≤D:=hP e he
  have heval (y':R) (d:Fin 3 →₀ ℕ) (p:Polynomial F):
    MvPolynomial.eval₂Hom base ![y',z,v] (MvPolynomial.monomial d p) =
     base p*y'^d 0*z^d 1*v^d 2:=by
   rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (by intro j;simp),
    Fin.prod_univ_three]
   simp only[map_mul,map_pow,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
    Matrix.tail_cons]
   ring
  rw[heval (y+Δ) e (P.coeff e),add_comm y Δ,add_pow,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  rw[←Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ heD))]
  · apply Finset.sum_congr rfl;intro r hr
    rw[Finset.mem_range] at hr
    have hre:r≤e 0:=by omega
    rw[kdN,if_pos hre]
    have hsmul:((e 0).choose r:F)•MvPolynomial.monomial (e-Finsupp.single 0 r) (P.coeff e) =
      MvPolynomial.monomial (e-Finsupp.single 0 r) (Polynomial.C ((e 0).choose r:F)*P.coeff e):=by
     rw[MvPolynomial.smul_monomial,Polynomial.smul_eq_C_mul]
    rw[hsmul,heval y (e-Finsupp.single 0 r),map_mul,hbase]
    have h0:(e-Finsupp.single (0:Fin 3) r) 0=e 0-r:=by simp
    have h1:(e-Finsupp.single (0:Fin 3) r) 1=e 1:=by simp
    have h2:(e-Finsupp.single (0:Fin 3) r) 2=e 2:=by simp
    rw[h0,h1,h2,map_natCast]
    ring
  · intro r _ hnot
    rw[Finset.mem_range] at hnot
    rw[kdN,if_neg (by omega),map_zero,mul_zero]
 rw[Finset.sum_congr rfl hterm,Finset.sum_comm]
 apply Finset.sum_congr rfl;intro r _
 rw[←Finset.mul_sum, ←map_sum, ←map_sum, ←P.as_sum]
end LocalHasseY
section SimplePoleKerSec
variable{F:Type} [Field F]
def kgd(i:Fin 2)(r:ℕ):kbT F →ₗ[F] kbT F where
 toFun P:= ∑e∈P.support,MvPolynomial.monomial e
  (∑a∈(P.coeff e).support,Polynomial.monomial a (kbD.kfS (R:=F) i r ((P.coeff e).coeff a)))
 map_add' P Q:=by
  classical
  apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
  have hcoeff (X0:kbT F):
    ((∑d∈X0.support,MvPolynomial.monomial d
     (∑b∈(X0.coeff d).support,Polynomial.monomial b
      (kbD.kfS (R:=F) i r ((X0.coeff d).coeff b)))).coeff e).coeff a =
    kbD.kfS (R:=F) i r ((X0.coeff e).coeff a):=by
   rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
   by_cases he:e∈X0.support
   · rw[Finset.sum_eq_single e]
     · rw[MvPolynomial.coeff_monomial,if_pos rfl,Polynomial.finsetSum_coeff]
       by_cases ha:a∈(X0.coeff e).support
       · rw[Finset.sum_eq_single a]
         · simp
         · intro b _ hba;simp[Polynomial.coeff_monomial,hba]
         · intro h';exact(h' ha).elim
       · rw[Finset.sum_eq_zero]
         · rw[Polynomial.notMem_support_iff.mp ha,map_zero]
         · intro b hb;have hba:b≠a:=fun h=>ha (h ▸ hb)
           simp[Polynomial.coeff_monomial,hba]
     · intro d _ hde;simp[MvPolynomial.coeff_monomial,hde]
     · intro h';exact(h' he).elim
   · rw[Finset.sum_eq_zero]
     · rw[MvPolynomial.notMem_support_iff.mp he,Polynomial.coeff_zero,map_zero]
     · intro d hd;have hde:d≠e:=fun h=>he (h ▸ hd)
       simp[MvPolynomial.coeff_monomial,hde]
  rw[MvPolynomial.coeff_add,Polynomial.coeff_add,hcoeff,hcoeff,hcoeff,MvPolynomial.coeff_add,
   Polynomial.coeff_add,map_add]
 map_smul' c P:=by
  classical
  apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
  have hcoeff (X0:kbT F):
    ((∑d∈X0.support,MvPolynomial.monomial d
     (∑b∈(X0.coeff d).support,Polynomial.monomial b
      (kbD.kfS (R:=F) i r ((X0.coeff d).coeff b)))).coeff e).coeff a =
    kbD.kfS (R:=F) i r ((X0.coeff e).coeff a):=by
   rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
   by_cases he:e∈X0.support
   · rw[Finset.sum_eq_single e]
     · rw[MvPolynomial.coeff_monomial,if_pos rfl,Polynomial.finsetSum_coeff]
       by_cases ha:a∈(X0.coeff e).support
       · rw[Finset.sum_eq_single a]
         · simp
         · intro b _ hba;simp[Polynomial.coeff_monomial,hba]
         · intro h';exact(h' ha).elim
       · rw[Finset.sum_eq_zero]
         · rw[Polynomial.notMem_support_iff.mp ha,map_zero]
         · intro b hb;have hba:b≠a:=fun h=>ha (h ▸ hb)
           simp[Polynomial.coeff_monomial,hba]
     · intro d _ hde;simp[MvPolynomial.coeff_monomial,hde]
     · intro h';exact(h' he).elim
   · rw[Finset.sum_eq_zero]
     · rw[MvPolynomial.notMem_support_iff.mp he,Polynomial.coeff_zero,map_zero]
     · intro d hd;have hde:d≠e:=fun h=>he (h ▸ hd)
       simp[MvPolynomial.coeff_monomial,hde]
  rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,hcoeff (c•P),hcoeff P,
   MvPolynomial.coeff_smul,Polynomial.coeff_smul,map_smul]
  rfl
lemma kcu(i:Fin 2)(r:ℕ)(P:kbT F)(e:Fin 3 →₀ ℕ)(a:ℕ):
  ((kgd i r P).coeff e).coeff a =
   kbD.kfS (R:=F) i r ((P.coeff e).coeff a):=by
 classical
 change ((∑d∈P.support,MvPolynomial.monomial d
  (∑b∈(P.coeff d).support,Polynomial.monomial b
   (kbD.kfS (R:=F) i r ((P.coeff d).coeff b)))).coeff e).coeff a=_
 rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
 by_cases he:e∈P.support
 · rw[Finset.sum_eq_single e]
   · rw[MvPolynomial.coeff_monomial,if_pos rfl,Polynomial.finsetSum_coeff]
     by_cases ha:a∈(P.coeff e).support
     · rw[Finset.sum_eq_single a]
       · simp
       · intro b _ hba;simp[Polynomial.coeff_monomial,hba]
       · intro h';exact(h' ha).elim
     · rw[Finset.sum_eq_zero]
       · rw[Polynomial.notMem_support_iff.mp ha,map_zero]
       · intro b hb;have hba:b≠a:=fun h=>ha (h ▸ hb)
         simp[Polynomial.coeff_monomial,hba]
   · intro d _ hde;simp[MvPolynomial.coeff_monomial,hde]
   · intro h';exact(h' he).elim
 · rw[Finset.sum_eq_zero]
   · rw[MvPolynomial.notMem_support_iff.mp he,Polynomial.coeff_zero,map_zero]
   · intro d hd;have hde:d≠e:=fun h=>he (h ▸ hd)
     simp[MvPolynomial.coeff_monomial,hde]
end SimplePoleKerSec
end
end dRo.dRq
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
namespace dRo.dRq
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Polynomial MvPolynomial Finset
open dRo.dRr (ftm fup ftk ft4 ft6 ftP)
open dZX.dZY (kbT ftH hasse2 kdH kdI kdJ kdL)
open dZW (ke9)
open kbE (Seed kbN Exponent residue)
open scoped Polynomial BigOperators
section SimplePoleKerSec
variable{F:Type} [Field F]
def pI7(R:Type*)[CommRing R]:
  MvPolynomial (Fin 3) (Polynomial R) →ₐ[Polynomial R] MvPolynomial (Fin 3) (Polynomial R):=
 MvPolynomial.aeval
  ![MvPolynomial.X 2,
   MvPolynomial.X 0+MvPolynomial.C Polynomial.X*MvPolynomial.X 1,
   MvPolynomial.X 1+MvPolynomial.C Polynomial.X*MvPolynomial.X 2]
lemma kdu{R:Type*} [CommRing R](φ:F →+* R)(L:ℕ)
  (Q:ftk F)(hQ:ft6 F L (ft4 F Q)=0):
  (MvPolynomial.C (Polynomial.X^L):MvPolynomial (Fin 3) (Polynomial R)) ∣
   MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom φ))
    ![MvPolynomial.C Polynomial.X*MvPolynomial.X 0,
     MvPolynomial.X 0+MvPolynomial.C Polynomial.X*MvPolynomial.X 1,
     MvPolynomial.X 1+MvPolynomial.C Polynomial.X*MvPolynomial.X 2] Q:=by
 have hdvd_loc:(MvPolynomial.C (Polynomial.X^L):ftk F)∣ft4 F Q:=by
  rw[MvPolynomial.C_dvd_iff_dvd_coeff]
  intro e
  rw[Polynomial.X_pow_dvd_iff]
  intro d hd
  have hc:=congrArg (fun H:ftk F=>(H.coeff e).coeff d) hQ
  rw[ftP,if_pos hd] at hc
  simpa using hc
 let mapφ:ftk F →+* MvPolynomial (Fin 3) (Polynomial R):=
  MvPolynomial.map (Polynomial.mapRingHom φ)
 have hdvd_map:(MvPolynomial.C (Polynomial.X^L):MvPolynomial (Fin 3) (Polynomial R)) ∣
   pI7 R (mapφ (ft4 F Q)):=by
  obtain⟨U,hU⟩:=hdvd_loc
  refine⟨pI7 R (mapφ U), ?_⟩
  rw[hU,map_mul,map_mul]
  congr 1
  simp[mapφ,pI7]
 have hcomp:(pI7 R).toRingHom.comp (mapφ.comp (ft4 F).toRingHom) =
   MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom φ))
    ![MvPolynomial.C Polynomial.X*MvPolynomial.X 0,
     MvPolynomial.X 0+MvPolynomial.C Polynomial.X*MvPolynomial.X 1,
     MvPolynomial.X 1+MvPolynomial.C Polynomial.X*MvPolynomial.X 2]:=by
  apply MvPolynomial.ringHom_ext
  · intro p
    simp[pI7,mapφ,ft4]
  · intro j
    fin_cases j
    · simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
       MvPolynomial.eval₂Hom_X',Fin.zero_eta,Fin.isValue,Matrix.cons_val_zero,
       ft4,mapφ,pI7,MvPolynomial.aeval_X,
       map_add,map_sub,map_mul,map_pow,MvPolynomial.map_C,MvPolynomial.map_X,
       Polynomial.coe_mapRingHom,Polynomial.map_X,Polynomial.map_pow,
       MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq,Matrix.cons_val_one,
       Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
      ring
    · simp[ft4,mapφ,pI7]
    · simp[ft4,mapφ,pI7]
 rw[←RingHom.congr_fun hcomp Q]
 exact hdvd_map
def kcZ(i:Fin 2)(p:Polynomial F):Seed F:=
 Polynomial.aeval (MvPolynomial.X i) p
lemma kc0(i:Fin 2)(p:Polynomial F)(s:Fin 2 →₀ ℕ):
  (kcZ i p).coeff s=if s (ke9 i)=0 then p.coeff (s i) else 0:=by
 classical
 have hoth_ne:ke9 i≠i:=by fin_cases i<;>decide
 have hfin2_cases:∀j:Fin 2,j≠i→j=ke9 i:=by
  intro j hj;fin_cases i<;>fin_cases j<;>simp_all[ke9]
 induction p using Polynomial.induction_on' with
 | add p1 p2 h1 h2=>
  simp only[kcZ,map_add,MvPolynomial.coeff_add,Polynomial.coeff_add]
  rw[←kcZ, ←kcZ,h1,h2]
  split_ifs<;>simp
 | monomial k c=>
  rw[kcZ,Polynomial.aeval_monomial,MvPolynomial.algebraMap_eq,
   MvPolynomial.X_pow_eq_monomial,MvPolynomial.C_mul_monomial,mul_one,
   MvPolynomial.coeff_monomial,Polynomial.coeff_monomial,Finsupp.single_apply]
  by_cases ho:s (ke9 i)=0
  · rw[if_pos ho]
    by_cases hk:k=s i
    · have hseq:Finsupp.single i k=s:=by
       ext j;by_cases hji:j=i
       · rw[hji,Finsupp.single_eq_same,hk]
       · rw[hfin2_cases j hji,Finsupp.single_eq_of_ne hoth_ne,ho]
      rw[if_pos hseq,if_pos hk]
    · have hsne:Finsupp.single i k≠s:=fun h=>hk (by simpa using congrArg (fun f=>f i) h)
      rw[if_neg hsne,if_neg hk]
  · rw[if_neg ho]
    have hsne:Finsupp.single i k≠s:=by
     intro h;apply ho
     have:=congrArg (fun f:Fin 2 →₀ ℕ=>f (ke9 i)) h
     rw[Finsupp.single_eq_of_ne hoth_ne] at this;exact this.symm
    rw[if_neg hsne]
lemma kc1(i:Fin 2):Function.Injective (kcZ (F:=F) i):=by
 intro p q h
 apply Polynomial.ext;intro k
 have hc:=congrArg (fun f:Seed F=>f.coeff (Finsupp.single i k)) h
 rw[kc0,kc0] at hc
 have hne:ke9 i≠i:=by fin_cases i<;>decide
 simpa[Finsupp.single_eq_of_ne hne] using hc
/-- Factor the monomial calculation before applying the coefficient expansion. -/
theorem kdo(t:kbN F)(e:Fin 3 →₀ ℕ)
  (p:Polynomial (Seed F)):
  fuv Polynomial.X (Polynomial.C t) (MvPolynomial.monomial e p) =
   MvPolynomial.C (p.map (algebraMap (Seed F) (kbN F))) *
    (MvPolynomial.C Polynomial.X*MvPolynomial.X 0+MvPolynomial.C (Polynomial.C t))^e 0 *
    (MvPolynomial.C Polynomial.X*MvPolynomial.X 1+MvPolynomial.X 0)^e 1 *
    (MvPolynomial.C Polynomial.X*MvPolynomial.X 2+MvPolynomial.X 1)^e 2:=by
 rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (by intro j;simp),Fin.prod_univ_three]
 simp only[map_mul,map_pow]
 have hC:fuv Polynomial.X (Polynomial.C t) (MvPolynomial.C p) =
   MvPolynomial.C (p.map (algebraMap (Seed F) (kbN F))):=by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p)=_
  rw[MvPolynomial.eval₂Hom_C]
  rfl
 let h:=Polynomial.X.map (algebraMap F (kbN F))
 have hx:h=Polynomial.X:=Polynomial.map_X _
 have hX0:fuv Polynomial.X (Polynomial.C t) (MvPolynomial.X 0) =
   MvPolynomial.C Polynomial.X*MvPolynomial.X 0+MvPolynomial.C (Polynomial.C t):=by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0)=_
  rw[MvPolynomial.eval₂Hom_X']
  change MvPolynomial.C h*MvPolynomial.X 0+MvPolynomial.C (Polynomial.C t)=_
  rw[hx]
 have hX1:fuv Polynomial.X (Polynomial.C t) (MvPolynomial.X 1) =
   MvPolynomial.C Polynomial.X*MvPolynomial.X 1+MvPolynomial.X 0:=by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1)=_
  rw[MvPolynomial.eval₂Hom_X']
  change MvPolynomial.C h*MvPolynomial.X 1 +
   MvPolynomial.C h.derivative*MvPolynomial.X 0+MvPolynomial.C (Polynomial.C t).derivative=_
  rw[hx,Polynomial.derivative_X,Polynomial.derivative_C,map_one,map_zero,one_mul,add_zero]
 have hX2:fuv Polynomial.X (Polynomial.C t) (MvPolynomial.X 2) =
   MvPolynomial.C Polynomial.X*MvPolynomial.X 2+MvPolynomial.X 1:=by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2)=_
  rw[MvPolynomial.eval₂Hom_X']
  change MvPolynomial.C h*MvPolynomial.X 2 +
   MvPolynomial.C h.derivative*MvPolynomial.X 1 +
   MvPolynomial.C (hasse2 h)*MvPolynomial.X 0+MvPolynomial.C (hasse2 (Polynomial.C t))=_
  rw[hx,Polynomial.derivative_X,kdI,kdH,map_one,map_zero,
   one_mul,zero_mul,add_zero,add_zero]
 rw[hC,hX0,hX1,hX2]
 simp only[mul_assoc]
end SimplePoleKerSec
end
end dRo.dRq
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
namespace dRo.dRq
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Polynomial MvPolynomial Finset
open dRo.dRr (ftm fup ftk ft4 ft6 ftP)
open dZX.dZY (kbT ftH hasse2 kdH kdI kdJ kdL)
open dZW (ke9)
open kbE (Seed kbN Exponent residue)
open scoped Polynomial BigOperators
section LocalHasseY
variable{F:Type} [Field F]
def kf0(q j i y h:ℕ):F:=
 if i≤y then (-1:F)^(y-i)*((q-j).choose h:F)*((q-j-h).choose (y-i):F) else 0
theorem kcq(q j i a r:ℕ)(hij:i≤j)(hjq:j≤q)
  (e:Fin 3 →₀ ℕ)(d:ℕ):
  ((ft4 F (kdM r (MvPolynomial.monomial (kdT (q-j) (j-i) i)
    (Polynomial.monomial a (1:F))))).coeff e).coeff d =
   if e 0+e 1+e 2+r=q∧d=a+(q-j-r)+2*e 0+(e 2-i)∧i≤e 2 then
    ((e 0+r).choose r:F)*kf0 (F:=F) q j i (e 2) (e 0+r)
   else 0:=by
 classical
 rw[kdN]
 simp only[kdW]
 by_cases hr:r≤q-j
 · rw[if_pos hr]
   set n:=q-j-r
   have hsub_eq:kdT (q-j) (j-i) i-Finsupp.single (0:Fin 3) r=kdT n (j-i) i:=by
    ext s;fin_cases s<;>simp[kdT,n]
   have hsmul_shear (s:F) (Q:ftk F):ft4 F (s•Q)=s•ft4 F Q:=
    map_smul ((ft4 F).restrictScalars F) s Q
   rw[hsub_eq,hsmul_shear,MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul]
   have hexp:ft4 F (MvPolynomial.monomial (kdT n (j-i) i) (Polynomial.monomial a (1:F))) =
     ∑m∈Finset.range (n+1), ∑k∈Finset.range (n-m+1),
      ((-1:F)^k*(n.choose m:F)*((n-m).choose k:F)) •
       MvPolynomial.monomial (kdT m (n-m-k+(j-i)) (k+i))
        (Polynomial.monomial (a+n+2*m+k) (1:F)):=by
    have hX0:ft4 F (MvPolynomial.X 0) =
      MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
      MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2 +
      MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0:=by
     simp[ft4]
    have hX1:ft4 F (MvPolynomial.X 1)=MvPolynomial.X 1:=by simp[ft4]
    have hX2:ft4 F (MvPolynomial.X 2)=MvPolynomial.X 2:=by simp[ft4]
    have hC:ft4 F (MvPolynomial.C (Polynomial.monomial a (1:F))) =
      MvPolynomial.C (Polynomial.monomial a (1:F)):=by simp[ft4]
    rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (by intro s;simp),
     Fin.prod_univ_three]
    simp only[kdW,kdU,kdV,map_mul,map_pow]
    rw[hC,hX0,hX1,hX2]
    have hbin1:(MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
       MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2 +
       MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0)^n =
      ∑m∈Finset.range (n+1),
       ((MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0)^m *
        (MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
         MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2)^(n-m)*(n.choose m:ftk F)):=by
     rw[add_comm,add_pow]
    rw[hbin1,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro m hm
    rw[Finset.mem_range] at hm
    have hbin2:(MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
       MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2)^(n-m) =
      ∑k∈Finset.range (n-m+1),
       ((-MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2)^k *
        (MvPolynomial.C Polynomial.X*MvPolynomial.X 1)^(n-m-k)*((n-m).choose k:ftk F)):=by
     rw[sub_eq_add_neg,add_comm,add_pow]
     apply Finset.sum_congr rfl;intro k _
     have: -(MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2:ftk F) =
       -MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2:=by ring
     rw[this]
    rw[hbin2]
    simp only[Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro k hk
    rw[Finset.mem_range] at hk
    rw[MvPolynomial.smul_monomial,Polynomial.smul_monomial,smul_eq_mul,mul_one,
     MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by intro s;simp),Fin.prod_univ_three]
    simp only[kdW,kdU,kdV]
    have hneg:(-MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2:ftk F)^k =
      MvPolynomial.C (Polynomial.C ((-1:F)^k))*MvPolynomial.C (Polynomial.X^(2*k))*MvPolynomial.X 2^k:=by
     have hbase:(-MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2:ftk F) =
       MvPolynomial.C (Polynomial.C (-1:F))*MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2:=by
      rw[Polynomial.C_neg,Polynomial.C_1,map_neg,map_one];ring
     rw[hbase,mul_pow,mul_pow, ←map_pow MvPolynomial.C, ←map_pow Polynomial.C, ←map_pow MvPolynomial.C, ←pow_mul]
    have hX3:(MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0:ftk F)^m =
      MvPolynomial.C (Polynomial.X^(3*m))*MvPolynomial.X 0^m:=by
     rw[mul_pow, ←map_pow MvPolynomial.C, ←pow_mul]
    have hX1:(MvPolynomial.C Polynomial.X*MvPolynomial.X 1:ftk F)^(n-m-k) =
      MvPolynomial.C (Polynomial.X^(n-m-k))*MvPolynomial.X 1^(n-m-k):=by
     rw[mul_pow, ←map_pow MvPolynomial.C]
    have hnat1:(n.choose m:ftk F)=MvPolynomial.C (Polynomial.C (n.choose m:F)):=by simp
    have hnat2:((n-m).choose k:ftk F)=MvPolynomial.C (Polynomial.C ((n-m).choose k:F)):=by simp
    rw[hneg,hX3,hX1,hnat1,hnat2]
    have hCprod:
      (MvPolynomial.C (Polynomial.monomial a (1:F)):ftk F) *
       MvPolynomial.C (Polynomial.X^(3*m)) *
       MvPolynomial.C (Polynomial.C ((-1:F)^k)) *
       MvPolynomial.C (Polynomial.X^(2*k)) *
       MvPolynomial.C (Polynomial.X^(n-m-k)) *
       MvPolynomial.C (Polynomial.C ((n-m).choose k:F)) *
       MvPolynomial.C (Polynomial.C (n.choose m:F)) =
      (MvPolynomial.C (Polynomial.monomial (a+n+2*m+k)
       ((-1:F)^k*(n.choose m:F)*((n-m).choose k:F))):ftk F):=by
     simp only[←map_mul MvPolynomial.C]
     apply congrArg MvPolynomial.C
     rw[Polynomial.monomial_one_right_eq_X_pow, ←Polynomial.C_mul_X_pow_eq_monomial]
     have hpowX:(Polynomial.X:Polynomial F)^a*Polynomial.X^(3*m) *
       Polynomial.X^(2*k)*Polynomial.X^(n-m-k) =
       Polynomial.X^(a+n+2*m+k):=by
      simp only[←pow_add];congr 1;omega
     rw[←hpowX,map_mul,map_mul];ring
    have hZpow:(MvPolynomial.X 1:ftk F)^(n-m-k)*MvPolynomial.X 1^(j-i) =
      (MvPolynomial.X 1:ftk F)^(n-m-k+(j-i)):=(pow_add _ _ _).symm
    have hEpow:(MvPolynomial.X 2:ftk F)^k*MvPolynomial.X 2^i =
      (MvPolynomial.X 2:ftk F)^(k+i):=(pow_add _ _ _).symm
    rw[←hCprod, ←hZpow, ←hEpow];ring
   rw[hexp,MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
   by_cases hcond:e 0+e 1+e 2+r=q∧d=a+(q-j-r)+2*e 0+(e 2-i)∧i≤e 2
   · rw[if_pos hcond]
     by_cases hbound:e 0≤n∧e 2-i≤n-e 0
     · rw[Finset.sum_eq_single (e 0)]
       · rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,Finset.sum_eq_single (e 2-i)]
         · have hje:kdT (e 0) (n-e 0-(e 2-i)+(j-i)) ((e 2-i)+i)=e:=by
            ext s;fin_cases s<;>simp[kdT]<;>omega
           rw[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,if_pos hje,
            Polynomial.coeff_smul,Polynomial.coeff_monomial,Finsupp.single_apply,
            if_pos (by omega),smul_eq_mul,mul_one]
           simp only[kf0,if_pos hcond.2.2]
           have hchoose_nat:(q-j).choose r*(q-j-r).choose (e 0) =
             (q-j).choose (e 0+r)*(e 0+r).choose r:=by
            have h1:=Nat.choose_mul (n:=q-j) (k:=e 0+r) (s:=r) (by omega)
            have h2:e 0+r-r=e 0:=by omega
            rw[h2] at h1;exact h1.symm
           have hchooseF:((q-j).choose r:F)*((q-j-r).choose (e 0):F) =
             ((q-j).choose (e 0+r):F)*((e 0+r).choose r:F):=by
            have h:=congrArg (Nat.cast (R:=F)) hchoose_nat
            push_cast at h;exact h
           have hsub2:n-e 0=q-j-(e 0+r):=by omega
           rw[hsub2]
           calc ((q-j).choose r:F) *
               ((-1:F)^(e 2-i)*((q-j-r).choose (e 0):F) *
                ((q-j-(e 0+r)).choose (e 2-i):F))
             = (((q-j).choose r:F)*((q-j-r).choose (e 0):F)) *
               ((-1:F)^(e 2-i)*((q-j-(e 0+r)).choose (e 2-i):F)):=by ring
            _=(((q-j).choose (e 0+r):F)*((e 0+r).choose r:F)) *
               ((-1:F)^(e 2-i)*((q-j-(e 0+r)).choose (e 2-i):F)):=by rw[hchooseF]
            _=((e 0+r).choose r:F) *
               ((-1:F)^(e 2-i)*((q-j).choose (e 0+r):F) *
                ((q-j-(e 0+r)).choose (e 2-i):F)):=by ring
         · intro k _ hkne
           have hne:kdT (e 0) (n-e 0-k+(j-i)) (k+i)≠e:=by
            intro h;have:=congrArg (fun g:Fin 3 →₀ ℕ=>g 2) h
            simp only[kdV] at this;omega
           simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,hne]
         · intro h';exact(h' (Finset.mem_range.mpr (by omega))).elim
       · intro m _ hmne
         rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
         apply Finset.sum_eq_zero;intro k _
         have hne:kdT m (n-m-k+(j-i)) (k+i)≠e:=by
          intro h;have:=congrArg (fun g:Fin 3 →₀ ℕ=>g 0) h
          simp only[kdW] at this;exact hmne this
         simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,hne]
       · intro h';exact(h' (Finset.mem_range.mpr (by omega))).elim
     ·
      have hLHS0: ∑m∈Finset.range (n+1),
        ((∑k∈Finset.range (n-m+1),
         ((-1:F)^k*(n.choose m:F)*((n-m).choose k:F)) •
          MvPolynomial.monomial (kdT m (n-m-k+(j-i)) (k+i))
           (Polynomial.monomial (a+n+2*m+k) (1:F))).coeff e).coeff d=0:=by
       apply Finset.sum_eq_zero;intro m hm
       rw[Finset.mem_range] at hm
       rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
       apply Finset.sum_eq_zero;intro k hk
       rw[Finset.mem_range] at hk
       have hne:kdT m (n-m-k+(j-i)) (k+i)≠e:=by
        intro h
        have h0:=congrArg (fun g:Fin 3 →₀ ℕ=>g 0) h
        have h2:=congrArg (fun g:Fin 3 →₀ ℕ=>g 2) h
        simp only[kdW,kdV] at h0 h2
        omega
       simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,hne]
      rw[hLHS0,mul_zero]
      simp only[kf0,if_pos hcond.2.2]
      by_cases h1:e 0≤n
      · have h2:q-j-(e 0+r)<e 2-i:=by omega
        rw[Nat.choose_eq_zero_of_lt h2];simp
      · have h2:q-j<e 0+r:=by omega
        rw[Nat.choose_eq_zero_of_lt h2];simp
   · rw[if_neg hcond]
     rw[show(∑m∈Finset.range (n+1),
       ((∑k∈Finset.range (n-m+1),
        ((-1:F)^k*(n.choose m:F)*((n-m).choose k:F)) •
         MvPolynomial.monomial (kdT m (n-m-k+(j-i)) (k+i))
          (Polynomial.monomial (a+n+2*m+k) (1:F))).coeff e).coeff d)=0 from by
      apply Finset.sum_eq_zero;intro m hm
      rw[Finset.mem_range] at hm
      rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero;intro k hk
      rw[Finset.mem_range] at hk
      by_cases hje:kdT m (n-m-k+(j-i)) (k+i)=e
      · have h0:=congrArg (fun g:Fin 3 →₀ ℕ=>g 0) hje
        have h1:=congrArg (fun g:Fin 3 →₀ ℕ=>g 1) hje
        have h2:=congrArg (fun g:Fin 3 →₀ ℕ=>g 2) hje
        simp only[kdW,kdU,kdV] at h0 h1 h2
        have hdne:a+n+2*m+k≠d:=by intro hd;apply hcond;refine⟨by omega,by omega,by omega⟩
        simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,hje,Polynomial.coeff_smul,
         Polynomial.coeff_monomial,hdne]
      · simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,hje],mul_zero]
 · rw[if_neg hr,map_zero]
   simp only[MvPolynomial.coeff_zero,Pi.zero_apply,Polynomial.coeff_zero]
   split_ifs with hcond
   · simp only[kf0,if_pos hcond.2.2]
     rw[Nat.choose_eq_zero_of_lt (by omega:q-j<e 0+r)];simp
   · rfl
theorem mvh(w t u L g q k:ℕ):
  let kcB:=((Finset.range (min q t+1)) ×ˢ (Finset.range (u+1))).filter
   (fun ji=>ji.2≤ji.1∧ji.1+ji.2≤w∧w≤k+ji.1+ji.2∧k+ji.1+ji.2<w+L)
  ∃v:Fin (khe w t u L g q k)→(kcB→F),
   LinearIndependent F v ∧
   ∀idx:Fin (khe w t u L g q k), ∀r≤g,
    ft6 F L (ft4 F (kdM r
     (∑ji:kcB,v idx ji •
      MvPolynomial.monomial (kdT (q-ji.1.1) (ji.1.1-ji.1.2) ji.1.2)
       (Polynomial.monomial (k+ji.1.1+ji.1.2-w) (1:F)))))=0:=by
 classical
 set kcB:=((Finset.range (min q t+1)) ×ˢ (Finset.range (u+1))).filter
  (fun ji=>ji.2≤ji.1∧ji.1+ji.2≤w∧w≤k+ji.1+ji.2∧k+ji.1+ji.2<w+L)
 set rows:=((Finset.range (q+1)) ×ˢ (Finset.range (q+1))).filter
  (fun yh=>yh.1+yh.2≤q∧yh.1+q+k+2*yh.2<w+L+3*min yh.2 g)
 let Φ:(kcB→F) →ₗ[F] (rows→F):=
  { toFun:=fun c yh=> ∑ji:kcB,c ji*kf0 (F:=F) q ji.1.1 ji.1.2 yh.1.1 yh.1.2
    map_add':=fun c1 c2=>by ext yh;simp[add_mul,Finset.sum_add_distrib]
    map_smul':=fun s c=>by ext yh;simp[mul_assoc,Finset.mul_sum] }
 have hker_dim:khe w t u L g q k≤Module.finrank F (LinearMap.ker Φ):=by
  have hnull:=Φ.finrank_range_add_finrank_ker
  rw[Module.finrank_pi,Fintype.card_coe] at hnull
  have hrg:Module.finrank F (LinearMap.range Φ)≤rows.card:=by
   refine(LinearMap.range Φ).finrank_le.trans ?_
   rw[Module.finrank_pi,Fintype.card_coe]
  change kcB.card-rows.card≤Module.finrank F (LinearMap.ker Φ)
  omega
 let b:=Module.finBasis F (LinearMap.ker Φ)
 let emb:Fin (khe w t u L g q k)→Fin (Module.finrank F (LinearMap.ker Φ)):=Fin.castLE hker_dim
 let v:Fin (khe w t u L g q k)→(kcB→F):=fun idx=>(b (emb idx)).1
 refine⟨v, ?_, ?_⟩
 · have hli1:LinearIndependent F (fun idx:Fin (khe w t u L g q k)=>b (emb idx)):=
    b.linearIndependent.comp emb (Fin.castLE_injective hker_dim)
   exact hli1.map' (LinearMap.ker Φ).subtype (Submodule.ker_subtype _)
 · intro idx r hrg
   have hmem:v idx∈LinearMap.ker Φ:=(b (emb idx)).2
   have hΦ0:∀yh:rows, ∑ji:kcB,v idx ji*kf0 (F:=F) q ji.1.1 ji.1.2 yh.1.1 yh.1.2=0:=
    fun yh=>congrFun (LinearMap.mem_ker.mp hmem) yh
   apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro d
   rw[ftP]
   simp only[MvPolynomial.coeff_zero,Pi.zero_apply,Polynomial.coeff_zero]
   split_ifs with hdL
   · let shearL:ftk F →ₗ[F] ftk F:=((ft4 F).restrictScalars F).toLinearMap
     change ((shearL (kdM r (∑ji:kcB,_))).coeff e).coeff d=0
     rw[map_sum,map_sum,MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
     by_cases hact:e 0+e 1+e 2+r=q∧d+w+3*r=q+k+e 2+2*(e 0+r)
     · have hyh:(e 2,e 0+r)∈rows:=by
        simp only[rows,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
        refine⟨⟨by omega,by omega⟩,by omega,by omega⟩
       have hterm (ji:kcB):
         ((shearL (kdM r (v idx ji •
          MvPolynomial.monomial (kdT (q-ji.1.1) (ji.1.1-ji.1.2) ji.1.2)
           (Polynomial.monomial (k+ji.1.1+ji.1.2-w) (1:F))))).coeff e).coeff d =
         ((e 0+r).choose r:F)*(v idx ji*kf0 (F:=F) q ji.1.1 ji.1.2 (e 2) (e 0+r)):=by
        have hji:=ji.2
        simp only[kcB,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
        rw[map_smul,map_smul,MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul]
        change v idx ji*((ft4 F (kdM r _)).coeff e).coeff d=_
        rw[kcq q ji.1.1 ji.1.2 (k+ji.1.1+ji.1.2-w) r
          hji.2.1 (by omega) e d]
        by_cases hrj:r≤q-ji.1.1
        · by_cases hie:ji.1.2≤e 2
          · rw[if_pos ⟨hact.1,by omega,hie⟩];ring
          · rw[if_neg (fun h=>hie h.2.2),mul_zero]
            simp only[kf0,if_neg hie,mul_zero]
        · have hsc0:kf0 (F:=F) q ji.1.1 ji.1.2 (e 2) (e 0+r)=0:=by
           simp only[kf0]
           split_ifs
           · rw[Nat.choose_eq_zero_of_lt (by omega:q-ji.1.1<e 0+r)];simp
           · rfl
          rw[hsc0,mul_zero,mul_zero,mul_zero,ite_self,mul_zero]
       simp_rw [hterm, ←Finset.mul_sum]
       rw[hΦ0 ⟨(e 2,e 0+r),hyh⟩,mul_zero]
     · apply Finset.sum_eq_zero;intro ji _
       have hji:=ji.2
       simp only[kcB,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
       rw[map_smul,map_smul,MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul]
       change v idx ji*((ft4 F (kdM r _)).coeff e).coeff d=0
       rw[kcq q ji.1.1 ji.1.2 (k+ji.1.1+ji.1.2-w) r
         hji.2.1 (by omega) e d]
       by_cases hrj:r≤q-ji.1.1
       · rw[if_neg (fun hc=>hact ⟨hc.1,by omega⟩),mul_zero]
       · have hsc0:kf0 (F:=F) q ji.1.1 ji.1.2 (e 2) (e 0+r)=0:=by
          simp only[kf0]
          split_ifs
          · rw[Nat.choose_eq_zero_of_lt (by omega:q-ji.1.1<e 0+r)];simp
          · rfl
         rw[hsc0,mul_zero,ite_self,mul_zero]
   · rfl
end LocalHasseY
section SimplePoleKerSec
variable{F:Type} [Field F]
def kbP(F:Type)[Field F](i:Fin 2)(B L D w t u:ℕ):
  Submodule F (kbT F) where
 carrier:={P | ∀e a s,kgb P e a s≠0 →
  ftm D w t u e∧a<L∧s i≤B∧s (ke9 i)=0}
 zero_mem':=by intro _ _ _ h;exact(h (by simp[kgb])).elim
 add_mem':=fun {P Q} hP hQ e a s hne=>by
  by_contra hnot;apply hne
  have h1:kgb P e a s=0:=by by_contra h;exact hnot (hP e a s h)
  have h2:kgb Q e a s=0:=by by_contra h;exact hnot (hQ e a s h)
  simp only[kgb,MvPolynomial.coeff_add,Polynomial.coeff_add] at h1 h2 ⊢
  rw[h1,h2,add_zero]
 smul_mem':=fun c {P} hP e a s hne=>by
  by_contra hnot;apply hne
  have h1:kgb P e a s=0:=by by_contra h;exact hnot (hP e a s h)
  simp only[kgb,MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul] at h1 ⊢
  rw[h1,mul_zero]
set_option maxSynthPendingDepth 16 in
theorem fuo(F:Type)[Field F](i:Fin 2)(B L D w t u:ℕ):
  Module.Finite F (kbP F i B L D w t u) ∧
   Module.finrank F (kbP F i B L D w t u)=(B+1)*L*fup D w t u:=by
 classical
 have hoth_ne:ke9 i≠i:=by fin_cases i<;>decide
 have hfin2_cases:∀j:Fin 2,j≠i→j=ke9 i:=by
  intro j hj;fin_cases i<;>fin_cases j<;>simp_all[ke9]
 let idx:=(khd D w t u) ×ˢ ((Finset.range L) ×ˢ (Finset.range (B+1)))
 let basisFun:idx→kbP F i B L D w t u:=fun x=>
  ⟨MvPolynomial.monomial x.1.1 (Polynomial.monomial x.1.2.1 (MvPolynomial.monomial (Finsupp.single i x.1.2.2) (1:F))),
   fun e a s hne=>by
    have hx:=x.2
    simp only[idx,Finset.mem_product,kes,Finset.mem_range] at hx
    simp only[kgb,MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with h1
    · subst h1
      rw[Polynomial.coeff_monomial,Finsupp.single_apply] at hne
      split_ifs at hne with h2
      · subst h2
        rw[MvPolynomial.coeff_monomial] at hne
        split_ifs at hne with h3
        · subst h3
          refine⟨hx.1,hx.2.1,by simp;omega,Finsupp.single_eq_of_ne hoth_ne⟩
        · exact(hne rfl).elim
      · simp at hne
    · simp at hne⟩
 have hli:LinearIndependent F basisFun:=by
  rw[Fintype.linearIndependent_iff]
  intro c hc x
  have hval:=congrArg (fun P:kbP F i B L D w t u=>
   kgb P.1 x.1.1 x.1.2.1 (Finsupp.single i x.1.2.2)) hc
  simp only[Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_zero,kgb,
   MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,Polynomial.finsetSum_coeff,
   Polynomial.coeff_smul,smul_eq_mul,MvPolynomial.coeff_zero,Polynomial.coeff_zero] at hval
  rw[Finset.sum_eq_single x] at hval
  · simpa[basisFun] using hval
  · intro y _ hyx
    by_cases h1:y.1.1=x.1.1
    · by_cases h2:y.1.2.1=x.1.2.1
      · have h3:Finsupp.single i y.1.2.2≠Finsupp.single i x.1.2.2:=by
         intro h
         have h3':=congrArg (fun f:Fin 2 →₀ ℕ=>f i) h
         simp only[Finsupp.single_eq_same] at h3'
         exact hyx (Subtype.ext (Prod.ext h1 (Prod.ext h2 h3')))
        simp[basisFun,h1,h2,h3]
      · simp[basisFun,h1,h2]
    · simp[basisFun,h1]
  · intro h';exact(h' (Finset.mem_univ _)).elim
 have hsp:Submodule.span F (Set.range basisFun)= ⊤ := by
  rw[eq_top_iff];intro P _
  have hPsum:P= ∑e∈P.1.support, ∑a∈(P.1.coeff e).support, ∑s∈((P.1.coeff e).coeff a).support,
    if h:(e,a,s i)∈idx then (kgb P.1 e a s)•basisFun ⟨(e,a,s i),h⟩ else 0:=by
   apply Subtype.ext
   apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a;apply MvPolynomial.ext;intro s
   change kgb P.1 e a s=_
   simp only[Submodule.coe_sum]
   rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
   by_cases hnz:kgb P.1 e a s≠0
   · have hcond:=P.2 e a s hnz
     have he:e∈P.1.support:=MvPolynomial.mem_support_iff.mpr fun h=>hnz (by simp[kgb,h])
     have ha:a∈(P.1.coeff e).support:=Polynomial.mem_support_iff.mpr fun h=>hnz (by simp[kgb,h])
     have hs:s∈((P.1.coeff e).coeff a).support:=MvPolynomial.mem_support_iff.mpr hnz
     have hs_eq:Finsupp.single i (s i)=s:=by
      ext j;by_cases hji:j=i
      · rw[hji,Finsupp.single_eq_same]
      · rw[hfin2_cases j hji,Finsupp.single_eq_of_ne hoth_ne,hcond.2.2.2]
     have hmem:(e,a,s i)∈idx:=by
      simp only[idx,Finset.mem_product,kes,Finset.mem_range]
      exact⟨hcond.1,hcond.2.1,by omega⟩
     rw[Finset.sum_eq_single e]
     · rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum,
        Finset.sum_eq_single a]
       · rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum,
          Finset.sum_eq_single s]
         · rw[dif_pos hmem]
           simp[basisFun,hs_eq,kgb]
         · intro s' hs' hsne
           split_ifs with hm
           · have hs'c:=P.2 e a s' (MvPolynomial.mem_support_iff.mp hs')
             have hs'ne:Finsupp.single i (s' i)≠s:=by
              intro h;apply hsne
              ext j;by_cases hji:j=i
              · rw[hji];simpa using congrArg (fun f:Fin 2 →₀ ℕ=>f i) h
              · rw[hfin2_cases j hji,hs'c.2.2.2,hcond.2.2.2]
             simp[basisFun,hs'ne]
           · simp
         · intro h';exact(h' hs).elim
       · intro a' _ hane
         rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
         apply Finset.sum_eq_zero;intro s' _
         split_ifs<;>simp[basisFun,hane]
       · intro h';exact(h' ha).elim
     · intro e' _ hene
       rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
       apply Finset.sum_eq_zero;intro a' _
       rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
       apply Finset.sum_eq_zero;intro s' _
       split_ifs<;>simp[basisFun,hene]
     · intro h';exact(h' he).elim
   · push Not at hnz;rw[hnz]
     symm;apply Finset.sum_eq_zero;intro e' _
     rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
     apply Finset.sum_eq_zero;intro a' _
     rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
     apply Finset.sum_eq_zero;intro s' hs'
     split_ifs with hm
     · by_cases he':e'=e
       · subst he'
         by_cases ha':a'=a
         · subst ha'
           have hs'c:=P.2 e' a' s' (MvPolynomial.mem_support_iff.mp hs')
           have hs'eq:Finsupp.single i (s' i)=s':=by
            ext j;by_cases hji:j=i
            · rw[hji,Finsupp.single_eq_same]
            · rw[hfin2_cases j hji,Finsupp.single_eq_of_ne hoth_ne,hs'c.2.2.2]
           by_cases hss:s'=s
           · subst hss;simp[basisFun,hs'eq,hnz]
           · simp[basisFun,hs'eq,hss]
         · simp[basisFun,ha']
       · simp[basisFun,he']
     · simp
  rw[hPsum]
  refine Submodule.sum_mem _ fun e _=>Submodule.sum_mem _ fun a _=>
   Submodule.sum_mem _ fun s _=> ?_
  split_ifs with hm
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(e,a,s i),hm⟩,rfl⟩)
  · exact Submodule.zero_mem _
 refine⟨Module.Finite.of_basis (Module.Basis.mk hli hsp.ge), ?_⟩
 have hfr:=finrank_span_eq_card hli
 rw[hsp,finrank_top,Fintype.card_coe] at hfr
 rw[hfr]
 simp only[idx,Finset.card_product,Finset.card_range,kce]
 ring
theorem kdj(F:Type)[Field F](i:Fin 2)(B L D w t u:ℕ):
  Module.Finite F (kbP F i B L D w t u):=
 (fuo F i B L D w t u).1
def mvg(F:Type)[Field F](i:Fin 2)(B L D w t u g:ℕ)(a b c':F):
  Submodule F (kbP F i B L D w t u) where
 carrier:={P | ∀r≤g,
  (MvPolynomial.C (Polynomial.X^L):ftH (kbN F)) ∣
   fuv Polynomial.X (Polynomial.C (residue i a b c')) (kgd i r P.1)}
 zero_mem':=fun r _=>by simp
 add_mem':=fun {P Q} hP hQ r hr=>by
  change _∣fuv _ _ (kgd i r (P.1+Q.1))
  rw[map_add,map_add]
  exact dvd_add (hP r hr) (hQ r hr)
 smul_mem':=fun s {P} hP r hr=>by
  change _∣fuv _ _ (kgd i r (s•P.1))
  rw[map_smul,map_smul,Algebra.smul_def]
  exact dvd_mul_of_dvd_right (hP r hr) _
def kg9(V:ftk F)(e:Fin 3 →₀ ℕ)(a:ℕ):Polynomial F:=
 ∑d∈V.support,
  if d 1=e 1∧d 2=e 2∧e 0≤d 0 then
   Polynomial.C (((V.coeff d).coeff a)*(-1:F)^(d 0-e 0)*((d 0).choose (e 0):F)) *
    Polynomial.X^(d 0-e 0)
  else 0
lemma khb(V:ftk F)(e:Fin 3 →₀ ℕ)(a:ℕ):
  (kg9 V e a).eval 0=(V.coeff e).coeff a:=by
 classical
 unfold kg9
 change (Polynomial.evalRingHom 0) (∑d∈V.support,_)=_
 rw[map_sum]
 by_cases he:e∈V.support
 · rw[Finset.sum_eq_single e]
   · simp
   · intro d _ hde
     split_ifs with h
     · have hpos:0<d 0-e 0:=by
        by_contra h0;apply hde;ext s;fin_cases s<;>simp_all<;>omega
       simp[zero_pow (Nat.ne_of_gt hpos)]
     · simp
   · intro h';exact(h' he).elim
 · rw[MvPolynomial.notMem_support_iff.mp he,Polynomial.coeff_zero]
   apply Finset.sum_eq_zero;intro d hd
   have hde:d≠e:=fun h=>he (h ▸ hd)
   split_ifs with h
   · have hpos:0<d 0-e 0:=by
      by_contra h0;apply hde;ext s;fin_cases s<;>simp_all<;>omega
     simp[zero_pow (Nat.ne_of_gt hpos)]
   · simp
lemma kha{R:Type*} [CommRing R][Algebra F R]
  (V:ftk F)(S:Finset ((Fin 3 →₀ ℕ)×ℕ))
  (hS:∀d∈V.support, ∀a∈(V.coeff d).support, ∀m≤d 0,(kdT m (d 1) (d 2),a)∈S)
  (u y z v:R)(base:Polynomial F →+* R)(hbase:∀s:F,base (Polynomial.C s)=algebraMap F R s):
  ∑ea∈S,
   Polynomial.aeval u (kg9 V ea.1 ea.2) *
    base (Polynomial.monomial ea.2 1)*y^ea.1 0*z^ea.1 1*v^ea.1 2 =
   MvPolynomial.eval₂Hom base ![y-u,z,v] V:=by
 classical
 conv_rhs=>rw[V.as_sum,map_sum]
 have hRHS (d:Fin 3 →₀ ℕ) (hd:d∈V.support):
   MvPolynomial.eval₂Hom base ![y-u,z,v] (MvPolynomial.monomial d (V.coeff d)) =
    ∑a∈(V.coeff d).support, ∑m∈Finset.range (d 0+1),
     algebraMap F R (((V.coeff d).coeff a)*(-1:F)^(d 0-m)*((d 0).choose m:F)) *
      u^(d 0-m)*base (Polynomial.monomial a 1)*y^m*z^d 1*v^d 2:=by
  rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (by intro j;simp),Fin.prod_univ_three]
  simp only[map_mul,map_pow,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',
   Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
   Matrix.tail_cons]
  conv_lhs=>rw[(V.coeff d).as_sum_support,map_sum]
  rw[Finset.sum_mul]
  apply Finset.sum_congr rfl;intro a _
  have hmon:Polynomial.monomial a ((V.coeff d).coeff a) =
    Polynomial.C ((V.coeff d).coeff a)*Polynomial.monomial a 1:=by
   rw[Polynomial.C_mul_monomial,mul_one]
  rw[hmon,map_mul,hbase,sub_eq_add_neg,add_pow]
  simp only[Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro m _
  rw[show(-u:R)=algebraMap F R (-1:F)*u from by simp]
  rw[mul_pow, ←map_pow (algebraMap F R),map_natCast]
  ring
 rw[Finset.sum_congr rfl hRHS]
 have hLHS:
   ∑ea∈S,
    Polynomial.aeval u (kg9 V ea.1 ea.2) *
     base (Polynomial.monomial ea.2 1)*y^ea.1 0*z^ea.1 1*v^ea.1 2 =
   ∑d∈V.support, ∑ea∈S,
    if d 1=ea.1 1∧d 2=ea.1 2∧ea.1 0≤d 0 then
     algebraMap F R (((V.coeff d).coeff ea.2)*(-1:F)^(d 0-ea.1 0)*((d 0).choose (ea.1 0):F)) *
      u^(d 0-ea.1 0)*base (Polynomial.monomial ea.2 1)*y^ea.1 0*z^ea.1 1*v^ea.1 2
    else 0:=by
  simp_rw [kg9,map_sum,Finset.sum_mul]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl;intro d _
  apply Finset.sum_congr rfl;intro ea _
  split_ifs<;>simp[Polynomial.aeval_C,Polynomial.aeval_X]
 rw[hLHS]
 apply Finset.sum_congr rfl;intro d hd
 let T:=((V.coeff d).support) ×ˢ (Finset.range (d 0+1))
 let emb:(ℕ×ℕ) ↪ ((Fin 3 →₀ ℕ)×ℕ):=
  ⟨fun am=>(kdT am.2 (d 1) (d 2),am.1),by
   intro x1 x2 h
   have h1:=congrArg (fun p:(Fin 3 →₀ ℕ)×ℕ=>p.1 0) h
   have h2:=congrArg Prod.snd h
   simp only[kdW] at h1
   exact Prod.ext h2 h1⟩
 have hsub:T.map emb⊆S:=by
  intro ea hea
  rw[Finset.mem_map] at hea
  obtain⟨⟨a,m⟩,ham,rfl⟩:=hea
  simp only[T,Finset.mem_product,Finset.mem_range] at ham
  exact hS d hd a ham.1 m (by omega)
 rw[←Finset.sum_subset hsub]
 · rw[Finset.sum_map,Finset.sum_product]
   apply Finset.sum_congr rfl;intro a _
   apply Finset.sum_congr rfl;intro m hm
   rw[Finset.mem_range] at hm
   simp only[emb,Function.Embedding.coeFn_mk,kdW,kdU,kdV]
   rw[if_pos ⟨trivial,trivial,by omega⟩]
 · intro ea _ hnot
   split_ifs with h
   · by_cases ha:ea.2∈(V.coeff d).support
     · exfalso;apply hnot
       rw[Finset.mem_map]
       refine⟨(ea.2,ea.1 0),by simp[T,ha];omega, ?_⟩
       apply Prod.ext
       · ext s;fin_cases s<;>simp[emb,kdT]<;>omega
       · rfl
     · rw[Polynomial.notMem_support_iff.mp ha];simp
   · rfl
lemma kdm(V:ftk F):
  fuv Polynomial.X (0:Polynomial (kbN F))
    (MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R:=F))) V) =
   MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap F (kbN F))))
    ![MvPolynomial.C Polynomial.X*MvPolynomial.X 0,
     MvPolynomial.X 0+MvPolynomial.C Polynomial.X*MvPolynomial.X 1,
     MvPolynomial.X 1+MvPolynomial.C Polynomial.X*MvPolynomial.X 2] V:=by
 have hcomp:(fuv Polynomial.X (0:Polynomial (kbN F))).toRingHom.comp
   (MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R:=F)))) =
   MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap F (kbN F))))
    ![MvPolynomial.C Polynomial.X*MvPolynomial.X 0,
     MvPolynomial.X 0+MvPolynomial.C Polynomial.X*MvPolynomial.X 1,
     MvPolynomial.X 1+MvPolynomial.C Polynomial.X*MvPolynomial.X 2]:=by
  apply MvPolynomial.ringHom_ext
  · intro q
    simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
     MvPolynomial.map_C,Polynomial.coe_mapRingHom,MvPolynomial.eval₂Hom_C]
    change MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap (Seed F) (kbN F)))) _
     (MvPolynomial.C (q.map MvPolynomial.C))=_
    rw[MvPolynomial.eval₂Hom_C,RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.map_map]
    congr 1
  · intro j
    fin_cases j
    · simp[fuv]
    · simp[fuv];ring
    · have hz:hasse2 (0:Polynomial (kbN F))=0:=by simpa using kdH (0:kbN F)
      simp[fuv,kdI,hz];exact add_comm _ _
 exact RingHom.congr_fun hcomp V
end SimplePoleKerSec
end
end dRo.dRq
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
namespace dRo.dRq
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Polynomial MvPolynomial Finset
open dRo.dRr (ftm fup ftk ft4 ft6 ftP)
open dZX.dZY (kbT ftH hasse2 kdH kdI kdJ kdL)
open dZW (ke9)
open kbE (Seed kbN Exponent residue)
open scoped Polynomial BigOperators
section SimplePoleKerSec
variable{F:Type} [Field F]
theorem mvj(i:Fin 2)(B L D g:ℕ)(a b c':F)(hb:b≠0)
  {ι:Type*} [Fintype ι](V:ι→ftk F)
  (hVD:∀m, ∀e∈(V m).support,e 0≤D)
  (hVker:∀m, ∀r≤g,ft6 F L (ft4 F (kdM r (V m)))=0)
  (q:ι→ Polynomial F)
  (polyEntry:(Fin 3 →₀ ℕ)→ℕ→ Polynomial F)
  (hdeg:∀e a,(polyEntry e a).natDegree≤B)
  (Q:kbT F)
  (hQ_coeff:∀e aX,((Q.coeff e).coeff aX)=kcZ i (keF B a b c' (polyEntry e aX)))
  (hQ_eval:∀(R:Type)[CommRing R][Algebra F R](u:R)(y z v:R)(base:Polynomial F →+* R),
   (∀s:F,base (Polynomial.C s)=algebraMap F R s) →
   (∑e∈Q.support, ∑k∈(Q.coeff e).support,
    Polynomial.aeval u (polyEntry e k)*base (Polynomial.monomial k 1)*y^e 0*z^e 1*v^e 2) =
   ∑m:ι,Polynomial.aeval u (q m)*MvPolynomial.eval₂Hom base ![y-u,z,v] (V m)):
  ∀r≤g,
   (MvPolynomial.C (Polynomial.X^L):ftH (kbN F)) ∣
    fuv Polynomial.X (Polynomial.C (residue i a b c')) (kgd i r Q):=by
 classical
 let SF:=kbN F
 letI:Field SF:=inferInstanceAs (Field (kbN F))
 let JR:=ftH SF
 letI:CommRing JR:=inferInstanceAs (CommRing (ftH (kbN F)))
 let inc:F →+* SF:=algebraMap F SF
 let zi:SF:=algebraMap (Seed F) SF (MvPolynomial.X i)
 let u0:SF:=inc b+inc c'*zi
 have hu0:u0≠0:=by
  have hpoly:(MvPolynomial.C b+MvPolynomial.C c'*MvPolynomial.X i:Seed F)≠0:=by
   intro h
   have hv:=congrArg (MvPolynomial.eval (fun _:Fin 2=>(0:F))) h
   simp at hv;exact hb hv
  intro hz
  apply hpoly
  apply IsFractionRing.injective (Seed F) SF
  rw[map_zero];convert hz using 1
  simp only[u0,inc,zi,map_add,map_mul,IsScalarTower.algebraMap_apply F (Seed F) SF,
   MvPolynomial.algebraMap_eq]
 let ratio:SF:= -(inc c')*u0⁻¹
 let invPoly:Polynomial SF:=
  ∑k∈Finset.range (g+1),Polynomial.C (u0⁻¹*ratio^k)*Polynomial.X^k
 have hinv_mod:
   (Polynomial.C u0+Polynomial.C (inc c')*Polynomial.X)*invPoly =
    1-Polynomial.C (ratio^(g+1))*Polynomial.X^(g+1):=by
  have h1:Polynomial.C u0+Polynomial.C (inc c')*Polynomial.X =
    Polynomial.C u0*(1-Polynomial.C ratio*Polynomial.X):=by
   have hmul_u0:Polynomial.C u0*Polynomial.C ratio= -Polynomial.C (inc c'):=by
    rw[←map_mul,show u0*ratio= -(inc c') from by
     dsimp only[ratio];rw[mul_left_comm,mul_inv_cancel₀ hu0,mul_one]]
    rw[map_neg]
   calc Polynomial.C u0+Polynomial.C (inc c')*Polynomial.X
     = Polynomial.C u0-(-Polynomial.C (inc c'))*Polynomial.X:=by ring
    _=Polynomial.C u0-(Polynomial.C u0*Polynomial.C ratio)*Polynomial.X:=by rw[hmul_u0]
    _=Polynomial.C u0*(1-Polynomial.C ratio*Polynomial.X):=by ring
  have h2:invPoly=Polynomial.C u0⁻¹ * ∑k∈Finset.range (g+1),(Polynomial.C ratio*Polynomial.X)^k:=by
   unfold invPoly
   rw[Finset.mul_sum]
   apply Finset.sum_congr rfl;intro k _
   rw[map_mul,map_pow,mul_pow];ring
  rw[h1,h2]
  have hgeom:(1-Polynomial.C ratio*Polynomial.X) *
    (∑k∈Finset.range (g+1),(Polynomial.C ratio*Polynomial.X)^k) =
    1-(Polynomial.C ratio*Polynomial.X)^(g+1):=by
   calc (1-Polynomial.C ratio*Polynomial.X) * ∑k∈Finset.range (g+1),(Polynomial.C ratio*Polynomial.X)^k
     = (∑k∈Finset.range (g+1),(Polynomial.C ratio*Polynomial.X)^k) *
       (1-Polynomial.C ratio*Polynomial.X):=mul_comm _ _
    _=1-(Polynomial.C ratio*Polynomial.X)^(g+1):=geom_sum_mul_neg _ _
  calc Polynomial.C u0*(1-Polynomial.C ratio*Polynomial.X) *
      (Polynomial.C u0⁻¹ * ∑k∈Finset.range (g+1),(Polynomial.C ratio*Polynomial.X)^k)
    = (Polynomial.C u0*Polynomial.C u0⁻¹) *
      ((1-Polynomial.C ratio*Polynomial.X) * ∑k∈Finset.range (g+1),(Polynomial.C ratio*Polynomial.X)^k):=by ring
   _=1*(1-(Polynomial.C ratio*Polynomial.X)^(g+1)):=by
     rw[←map_mul,mul_inv_cancel₀ hu0,map_one,hgeom]
   _=1-Polynomial.C (ratio^(g+1))*Polynomial.X^(g+1):=by
     rw[one_mul,mul_pow, ←map_pow]
 let c0:SF:=residue i a b c'
 have hc0_eq:c0=inc a*zi*u0⁻¹:=by
  unfold c0 residue
  simp only[inc,zi,u0,div_eq_mul_inv]
  rfl
 let cEps:Polynomial SF:=
  (Polynomial.C (inc a*zi)+Polynomial.C (inc a)*Polynomial.X)*invPoly
 have hcEps0:cEps.coeff 0=c0:=by
  simp only[cEps,invPoly,Polynomial.coeff_mul,Finset.Nat.antidiagonal_zero,Finset.sum_singleton,
   Polynomial.coeff_add,Polynomial.coeff_C_zero,Polynomial.coeff_X_zero,
   mul_zero,add_zero,Polynomial.finsetSum_coeff]
  rw[Finset.sum_eq_single 0]
  · simp[hc0_eq,mul_assoc]
  · intro k _ hk;simp[Ne.symm hk]
  · intro h';exact(h' (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim
 let Δ:Polynomial SF:=Polynomial.C c0-cEps
 have hX_dvd_Δ:Polynomial.X∣Δ:=by
  rw[Polynomial.X_dvd_iff,Polynomial.coeff_sub,Polynomial.coeff_C_zero,hcEps0,sub_self]
 let sfToJR:SF →+* JR:=(MvPolynomial.C (R:=Polynomial SF)).comp Polynomial.C
 let liftJR:Polynomial SF →+* Polynomial JR:=Polynomial.mapRingHom sfToJR
 let Y0:JR:=MvPolynomial.C Polynomial.X*MvPolynomial.X 0+MvPolynomial.C (Polynomial.C c0)
 let Y1:JR:=MvPolynomial.C Polynomial.X*MvPolynomial.X 1+MvPolynomial.X 0
 let Y2:JR:=MvPolynomial.C Polynomial.X*MvPolynomial.X 2+MvPolynomial.X 1
 let kfY:Seed F →+* Polynomial SF:=
  MvPolynomial.eval₂Hom (Polynomial.C.comp inc)
   (fun j=>if j=i then Polynomial.C zi+Polynomial.X else Polynomial.C (algebraMap (Seed F) SF (MvPolynomial.X j)))
 have hseedShift_coeff (s:Seed F) (r:ℕ):
   (kfY s).coeff r=algebraMap (Seed F) SF (kbD.kfS (R:=F) i r s):=by
  have hcomp:kfY=(Polynomial.mapRingHom (algebraMap (Seed F) SF)).comp (kbD.translation i).toRingHom:=by
   apply MvPolynomial.ringHom_ext
   · intro c
     simp[kfY,kbD.translation,inc,IsScalarTower.algebraMap_apply F (Seed F) SF,
      MvPolynomial.algebraMap_eq]
   · intro j
     simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      kfY,kbD.translation,MvPolynomial.eval₂Hom_X',MvPolynomial.aeval_X,
      Polynomial.coe_mapRingHom]
     split_ifs with hji
     · subst hji;simp[zi]
     · simp
  rw[hcomp,RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.coeff_map]
  rfl
 let FQ:Polynomial JR:=
  ∑e∈Q.support, ∑k∈(Q.coeff e).support,
   liftJR (kfY ((Q.coeff e).coeff k)) *
    Polynomial.C (MvPolynomial.C (Polynomial.monomial k (1:SF))*Y0^e 0*Y1^e 1*Y2^e 2)
 have hFQ_coeff (r:ℕ):
   FQ.coeff r=fuv Polynomial.X (Polynomial.C c0) (kgd i r Q):=by
  rw[show FQ.coeff r= ∑e∈Q.support, ∑k∈(Q.coeff e).support,
    sfToJR ((kfY ((Q.coeff e).coeff k)).coeff r) *
     (MvPolynomial.C (Polynomial.monomial k (1:SF))*Y0^e 0*Y1^e 1*Y2^e 2) from by
   simp only[FQ,Polynomial.finsetSum_coeff,liftJR,Polynomial.coe_mapRingHom]
   apply Finset.sum_congr rfl;intro e _
   apply Finset.sum_congr rfl;intro k _
   rw[Polynomial.coeff_mul_C,Polynomial.coeff_map]]
  conv_rhs=>
   rw[show kgd i r Q= ∑e∈Q.support,MvPolynomial.monomial e
    (∑k∈(Q.coeff e).support,Polynomial.monomial k (kbD.kfS (R:=F) i r ((Q.coeff e).coeff k))) from rfl]
   rw[map_sum]
  apply Finset.sum_congr rfl;intro e _
  rw[kdo,Polynomial.map_sum,map_sum,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro k _
  rw[hseedShift_coeff,Polynomial.map_monomial]
  change MvPolynomial.C (Polynomial.C ((algebraMap (Seed F) SF) ((kbD.kfS i r) ((Q.coeff e).coeff k)))) *
    (MvPolynomial.C (Polynomial.monomial k (1:SF))*Y0^e 0*Y1^e 1*Y2^e 2)=_
  rw[←mul_assoc, ←mul_assoc, ←mul_assoc, ←map_mul MvPolynomial.C,Polynomial.C_mul_monomial,mul_one]
 let linDen:Polynomial SF:=Polynomial.C u0+Polynomial.C (inc c')*Polynomial.X
 have hmod_entry (p:Polynomial F) (hp:p.natDegree≤B):
   Polynomial.X^(g+1) ∣
    kfY (kcZ i (keF B a b c' p)) -
     linDen^B*Polynomial.aeval cEps (p.map (Polynomial.C.comp inc)):=by
  have hshift_eval (q:Polynomial F):
    kfY (kcZ i q)=Polynomial.aeval (Polynomial.C zi+Polynomial.X) (q.map (Polynomial.C.comp inc)):=by
   induction q using Polynomial.induction_on' with
   | add q1 q2 h1 h2=>
    rw[show kcZ i (q1+q2)=kcZ i q1+kcZ i q2 from map_add _ _ _,
     map_add,Polynomial.map_add,map_add,h1,h2]
   | monomial k s=>
    simp[kcZ,kfY,Polynomial.aeval_monomial,Polynomial.map_monomial]
  rw[hshift_eval,keF]
  have hlin_cEps:Polynomial.X^(g+1) ∣
    (Polynomial.C (inc a)*(Polynomial.C zi+Polynomial.X))-linDen*cEps:=by
   have heq:(Polynomial.C (inc a)*(Polynomial.C zi+Polynomial.X))-linDen*cEps =
     (Polynomial.C (inc a*zi)+Polynomial.C (inc a)*Polynomial.X) *
      (Polynomial.C (ratio^(g+1))*Polynomial.X^(g+1)):=by
    have hmul:linDen*cEps=(Polynomial.C (inc a*zi)+Polynomial.C (inc a)*Polynomial.X) *
      (linDen*invPoly):=by dsimp only[cEps];ring
    rw[hmul,hinv_mod]
    simp only[map_mul];ring
   rw[heq]
   exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hpow_dvd (k:ℕ):
    Polynomial.X^(g+1) ∣
     (Polynomial.C (inc a)*(Polynomial.C zi+Polynomial.X))^k-(linDen*cEps)^k:=
   dvd_trans hlin_cEps (sub_dvd_pow_sub_pow _ _ k)
  have hidSF (x:Polynomial SF):algebraMap (Polynomial SF) (Polynomial SF) x=x:=rfl
  have hL:Polynomial.aeval (Polynomial.C zi+Polynomial.X) ((keF B a b c' p).map (Polynomial.C.comp inc)) =
    ∑k∈Finset.range (B+1),
     Polynomial.C (inc (p.coeff k))*(Polynomial.C (inc a)*(Polynomial.C zi+Polynomial.X))^k *
      linDen^(B-k):=by
   unfold keF
   rw[Polynomial.map_sum,map_sum]
   apply Finset.sum_congr rfl;intro k _
   simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_C,
    Polynomial.map_X,map_mul,map_pow,map_add,Polynomial.aeval_C,Polynomial.aeval_X,
    RingHom.comp_apply,hidSF]
   have hlin_eq:Polynomial.C (inc b)+Polynomial.C (inc c')*(Polynomial.C zi+Polynomial.X)=linDen:=by
    simp only[linDen,u0,map_add,map_mul];ring
   rw[hlin_eq]
  have hR:linDen^B*Polynomial.aeval cEps (p.map (Polynomial.C.comp inc)) =
    ∑k∈Finset.range (B+1),
     Polynomial.C (inc (p.coeff k))*(linDen*cEps)^k*linDen^(B-k):=by
   conv_lhs=>rw[Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
   rw[Polynomial.map_sum,map_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro k hk
   rw[Finset.mem_range] at hk
   simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,
    map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,RingHom.comp_apply,hidSF]
   have hBk:linDen^k*linDen^(B-k)=linDen^B:=by rw[←pow_add,Nat.add_sub_cancel' (by omega)]
   have hcEps_pow:cEps^k =
     (Polynomial.C (inc a*zi)+Polynomial.C (inc a)*Polynomial.X)^k*invPoly^k:=mul_pow _ _ k
   rw[←hBk,mul_pow linDen cEps,hcEps_pow];ring
  rw[←keF,hL,hR, ←Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _=> ?_
  have:Polynomial.C (inc (p.coeff k))*(Polynomial.C (inc a)*(Polynomial.C zi+Polynomial.X))^k*linDen^(B-k) -
    Polynomial.C (inc (p.coeff k))*(linDen*cEps)^k*linDen^(B-k) =
    Polynomial.C (inc (p.coeff k))*linDen^(B-k) *
     ((Polynomial.C (inc a)*(Polynomial.C zi+Polynomial.X))^k-(linDen*cEps)^k):=by ring
  rw[this]
  exact dvd_mul_of_dvd_right (hpow_dvd k) _
 let baseJR:Polynomial F →+* Polynomial JR:=
  Polynomial.C.comp (MvPolynomial.C.comp (Polynomial.mapRingHom inc))
 let F_model:Polynomial JR:=
  liftJR (linDen^B) *
   ∑m:ι,Polynomial.aeval (liftJR cEps) ((q m).map (Polynomial.C.comp (sfToJR.comp inc))) *
    MvPolynomial.eval₂Hom baseJR ![Polynomial.C Y0-liftJR cEps,Polynomial.C Y1,Polynomial.C Y2] (V m)
 have hFQ_mod:Polynomial.X^(g+1)∣FQ-F_model:=by
  let algJR:Algebra F (Polynomial JR):=(Polynomial.C.comp (sfToJR.comp inc)).toAlgebra
  letI:Algebra F (Polynomial JR):=algJR
  have hidJR (x:Polynomial JR):algebraMap (Polynomial JR) (Polynomial JR) x=x:=rfl
  have hbaseF:∀s:F,baseJR (Polynomial.C s)=algebraMap F (Polynomial JR) s:=fun s=>by
   change Polynomial.C (MvPolynomial.C (Polynomial.map inc (Polynomial.C s))) =
    Polynomial.C (MvPolynomial.C (Polynomial.C (inc s)))
   rw[Polynomial.map_C]
  have heval:=hQ_eval (Polynomial JR) (liftJR cEps) (Polynomial.C Y0) (Polynomial.C Y1) (Polynomial.C Y2) baseJR hbaseF
  have hFmodel_eq:F_model =
    ∑e∈Q.support, ∑k∈(Q.coeff e).support,
     liftJR (linDen^B*Polynomial.aeval cEps ((polyEntry e k).map (Polynomial.C.comp inc))) *
      Polynomial.C (MvPolynomial.C (Polynomial.monomial k (1:SF))*Y0^e 0*Y1^e 1*Y2^e 2):=by
   have hidSF (x:Polynomial SF):algebraMap (Polynomial SF) (Polynomial SF) x=x:=rfl
   have haeval_lift (p:Polynomial F):
     Polynomial.aeval (liftJR cEps) p=liftJR (Polynomial.aeval cEps (p.map (Polynomial.C.comp inc))):=by
    induction p using Polynomial.induction_on' with
    | add p1 p2 h1 h2=>simp[h1,h2]
    | monomial k s=>
     simp only[Polynomial.aeval_monomial,Polynomial.map_monomial,map_mul,map_pow,
      Polynomial.aeval_C,Polynomial.aeval_X,RingHom.comp_apply,hidSF]
     have:algebraMap F (Polynomial JR) s=liftJR (Polynomial.C (inc s)):=by
      change Polynomial.C (MvPolynomial.C (Polynomial.C (inc s)))=Polynomial.map sfToJR (Polynomial.C (inc s))
      rw[Polynomial.map_C];rfl
     rw[this]
   have haeval_q (m:ι):
     Polynomial.aeval (liftJR cEps) ((q m).map (Polynomial.C.comp (sfToJR.comp inc))) =
      Polynomial.aeval (liftJR cEps) (q m):=by
    induction q m using Polynomial.induction_on' with
    | add p1 p2 h1 h2=>rw[Polynomial.map_add,map_add,map_add,h1,h2]
    | monomial k s=>
     simp only[Polynomial.map_monomial,Polynomial.aeval_monomial,map_mul,map_pow,
      Polynomial.aeval_C,Polynomial.aeval_X,RingHom.comp_apply,hidJR]
     rfl
   dsimp only[F_model]
   simp_rw [haeval_q, ←heval,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro e _
   apply Finset.sum_congr rfl;intro k _
   rw[haeval_lift,map_mul]
   have hmonk:baseJR (Polynomial.monomial k (1:F)) =
     Polynomial.C (MvPolynomial.C (Polynomial.monomial k (1:SF))):=by
    change Polynomial.C (MvPolynomial.C (Polynomial.map inc (Polynomial.monomial k (1:F))))=_
    rw[Polynomial.map_monomial,map_one]
   rw[hmonk]
   simp only[←map_pow Polynomial.C,map_mul Polynomial.C]
   ring
  rw[hFmodel_eq]
  dsimp only[FQ]
  rw[←Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun e _=> ?_
  rw[←Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _=> ?_
  rw[←sub_mul, ←map_sub,hQ_coeff e k]
  have hdvd1:=map_dvd liftJR (hmod_entry (polyEntry e k) (hdeg e k))
  have hXmap:liftJR (Polynomial.X^(g+1))=Polynomial.X^(g+1):=by
   simp[liftJR]
  rw[hXmap] at hdvd1
  exact dvd_mul_of_dvd_left hdvd1 _
 have hY0_sub:Polynomial.C Y0-liftJR cEps =
   Polynomial.C (MvPolynomial.C Polynomial.X*MvPolynomial.X 0)+liftJR Δ:=by
  have hC0:liftJR (Polynomial.C c0)=Polynomial.C (MvPolynomial.C (Polynomial.C c0)):=by
   change Polynomial.map sfToJR (Polynomial.C c0)=_
   rw[Polynomial.map_C];rfl
  have hΔ:liftJR Δ=Polynomial.C (MvPolynomial.C (Polynomial.C c0))-liftJR cEps:=by
   dsimp only[Δ];rw[map_sub,hC0]
  rw[hΔ];dsimp only[Y0];rw[map_add];ring
 have hFmodel_coeff (r:ℕ) (hr:r≤g):
   (MvPolynomial.C (Polynomial.X^L):JR)∣F_model.coeff r:=by
  have hdvd_mul (d0:JR) (A P:Polynomial JR) (hP:∀t≤g,d0∣P.coeff t):
    ∀t≤g,d0∣(A*P).coeff t:=by
   intro t ht
   rw[Polynomial.coeff_mul]
   refine Finset.dvd_sum fun x hx=> ?_
   rw[Finset.mem_antidiagonal] at hx
   exact dvd_mul_of_dvd_right (hP x.2 (by omega)) _
  dsimp only[F_model]
  refine hdvd_mul _ _ _ (fun t ht=> ?_) r hr
  rw[Polynomial.finsetSum_coeff]
  refine Finset.dvd_sum fun m _=> ?_
  refine hdvd_mul _ _ _ (fun s hs=> ?_) t ht
  let algJR:Algebra F (Polynomial JR):=(Polynomial.C.comp (sfToJR.comp inc)).toAlgebra
  letI:Algebra F (Polynomial JR):=algJR
  have hbaseF2:∀x:F,baseJR (Polynomial.C x)=algebraMap F (Polynomial JR) x:=fun x=>by
   change Polynomial.C (MvPolynomial.C (Polynomial.map inc (Polynomial.C x))) =
    Polynomial.C (MvPolynomial.C (Polynomial.C (inc x)))
   rw[Polynomial.map_C]
  rw[hY0_sub,eval₂_add_hasseY baseJR hbaseF2
   (Polynomial.C (MvPolynomial.C Polynomial.X*MvPolynomial.X 0)) (liftJR Δ)
   (Polynomial.C Y1) (Polynomial.C Y2) D (V m) (hVD m)]
  rw[Polynomial.finsetSum_coeff]
  refine Finset.dvd_sum fun j _=> ?_
  by_cases hj:j≤g
  · have hevalC:
      MvPolynomial.eval₂Hom baseJR
       ![Polynomial.C (MvPolynomial.C Polynomial.X*MvPolynomial.X 0),Polynomial.C Y1,Polynomial.C Y2]
       (kdM j (V m)) =
      Polynomial.C (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom inc))
       ![MvPolynomial.C Polynomial.X*MvPolynomial.X 0,Y1,Y2] (kdM j (V m))):=by
     have hcomp:MvPolynomial.eval₂Hom baseJR
       ![Polynomial.C (MvPolynomial.C Polynomial.X*MvPolynomial.X 0),Polynomial.C Y1,Polynomial.C Y2] =
       Polynomial.C.comp (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom inc))
        ![MvPolynomial.C Polynomial.X*MvPolynomial.X 0,Y1,Y2]):=by
      apply MvPolynomial.ringHom_ext
      · intro p
        rw[MvPolynomial.eval₂Hom_C]
        change Polynomial.C _=Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p))
        rw[MvPolynomial.eval₂Hom_C]
      · intro k
        fin_cases k
        · rw[MvPolynomial.eval₂Hom_X']
          change Polynomial.C _=Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0))
          rw[MvPolynomial.eval₂Hom_X'];rfl
        · rw[MvPolynomial.eval₂Hom_X']
          change Polynomial.C _=Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1))
          rw[MvPolynomial.eval₂Hom_X'];rfl
        · rw[MvPolynomial.eval₂Hom_X']
          change Polynomial.C _=Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2))
          rw[MvPolynomial.eval₂Hom_X'];rfl
     exact RingHom.congr_fun hcomp (kdM j (V m))
    have hY1:Y1=MvPolynomial.X 0+MvPolynomial.C Polynomial.X*MvPolynomial.X 1:=add_comm _ _
    have hY2:Y2=MvPolynomial.X 1+MvPolynomial.C Polynomial.X*MvPolynomial.X 2:=add_comm _ _
    rw[hevalC,hY1,hY2,Polynomial.coeff_mul_C]
    exact dvd_mul_of_dvd_right (kdu inc L (kdM j (V m)) (hVker m j hj)) _
  ·
   have hdvd_X:Polynomial.X^(g+1)∣(liftJR Δ)^j:=by
    have h1:Polynomial.X∣liftJR Δ:=by
     have:=map_dvd liftJR hX_dvd_Δ
     simpa[liftJR] using this
    exact dvd_trans (pow_dvd_pow Polynomial.X (by omega:g+1≤j)) (pow_dvd_pow_of_dvd h1 j)
   obtain⟨U,hU⟩:=dvd_mul_of_dvd_left hdvd_X
    (MvPolynomial.eval₂Hom baseJR
     ![Polynomial.C (MvPolynomial.C Polynomial.X*MvPolynomial.X 0),Polynomial.C Y1,Polynomial.C Y2]
     (kdM j (V m)))
   rw[hU,Polynomial.coeff_X_pow_mul',if_neg (by omega)]
   exact dvd_zero _
 intro r hr
 rw[←hFQ_coeff r]
 have hdiff0:(FQ-F_model).coeff r=0:=by
  obtain⟨U,hU⟩:=hFQ_mod
  rw[hU,Polynomial.coeff_X_pow_mul',if_neg (by omega)]
 have heq:FQ.coeff r=F_model.coeff r:=sub_eq_zero.mp (by rwa[←Polynomial.coeff_sub])
 rw[heq]
 exact hFmodel_coeff r hr
end SimplePoleKerSec
end
end dRo.dRq
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
end
