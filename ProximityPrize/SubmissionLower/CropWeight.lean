import ProximityPrize.SubmissionLower.PluckerShear
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace Koala7000.Plucker
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Polynomial MvPolynomial Finset
open Koala7000.TriNodeRank (TriSupport triCount LocalJet localShear localTrunc coeff_localTrunc)
open Koala6971.Order2 (TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul)
open K1_14_1 (otherBlock)
open K1_14_1_7 (Seed SeedFrac Exponent residue)
open scoped Polynomial BigOperators
section LocalHasseY
variable{F:Type} [Field F]
def shearCoeff(q j i y h:ℕ):F:=
 if i≤y then (-1:F)^(y-i)*((q-j).choose h:F)*((q-j-h).choose (y-i):F) else 0
theorem coeff_localShear_hasseY_monomial(q j i a r:ℕ)(hij:i≤j)(hjq:j≤q)
  (e:Fin 3 →₀ ℕ)(d:ℕ):
  ((localShear F (hasseY r (MvPolynomial.monomial (jetMon3 (q-j) (j-i) i)
    (Polynomial.monomial a (1:F))))).coeff e).coeff d =
   if e 0+e 1+e 2+r=q∧d=a+(q-j-r)+2*e 0+(e 2-i)∧i≤e 2 then
    ((e 0+r).choose r:F)*shearCoeff (F:=F) q j i (e 2) (e 0+r)
   else 0:=by
 classical
 rw[hasseY_monomial]
 simp only[jetMon3_zero]
 by_cases hr:r≤q-j
 · rw[if_pos hr]
   set n:=q-j-r
   have hsub_eq:jetMon3 (q-j) (j-i) i-Finsupp.single (0:Fin 3) r=jetMon3 n (j-i) i:=by
    ext s;fin_cases s<;>simp[jetMon3,n]
   have hsmul_shear (s:F) (Q:LocalJet F):localShear F (s•Q)=s•localShear F Q:=
    map_smul ((localShear F).restrictScalars F) s Q
   rw[hsub_eq,hsmul_shear,MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul]
   have hexp:localShear F (MvPolynomial.monomial (jetMon3 n (j-i) i) (Polynomial.monomial a (1:F))) =
     ∑m∈Finset.range (n+1), ∑k∈Finset.range (n-m+1),
      ((-1:F)^k*(n.choose m:F)*((n-m).choose k:F)) •
       MvPolynomial.monomial (jetMon3 m (n-m-k+(j-i)) (k+i))
        (Polynomial.monomial (a+n+2*m+k) (1:F)):=by
    have hX0:localShear F (MvPolynomial.X 0) =
      MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
      MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2 +
      MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0:=by
     simp[localShear]
    have hX1:localShear F (MvPolynomial.X 1)=MvPolynomial.X 1:=by simp[localShear]
    have hX2:localShear F (MvPolynomial.X 2)=MvPolynomial.X 2:=by simp[localShear]
    have hC:localShear F (MvPolynomial.C (Polynomial.monomial a (1:F))) =
      MvPolynomial.C (Polynomial.monomial a (1:F)):=by simp[localShear]
    rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (by intro s;simp),
     Fin.prod_univ_three]
    simp only[jetMon3_zero,jetMon3_one,jetMon3_two,map_mul,map_pow]
    rw[hC,hX0,hX1,hX2]
    have hbin1:(MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
       MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2 +
       MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0)^n =
      ∑m∈Finset.range (n+1),
       ((MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0)^m *
        (MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
         MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2)^(n-m)*(n.choose m:LocalJet F)):=by
     rw[add_comm,add_pow]
    rw[hbin1,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro m hm
    rw[Finset.mem_range] at hm
    have hbin2:(MvPolynomial.C Polynomial.X*MvPolynomial.X 1 -
       MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2)^(n-m) =
      ∑k∈Finset.range (n-m+1),
       ((-MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2)^k *
        (MvPolynomial.C Polynomial.X*MvPolynomial.X 1)^(n-m-k)*((n-m).choose k:LocalJet F)):=by
     rw[sub_eq_add_neg,add_comm,add_pow]
     apply Finset.sum_congr rfl;intro k _
     have: -(MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2:LocalJet F) =
       -MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2:=by ring
     rw[this]
    rw[hbin2]
    simp only[Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro k hk
    rw[Finset.mem_range] at hk
    rw[MvPolynomial.smul_monomial,Polynomial.smul_monomial,smul_eq_mul,mul_one,
     MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by intro s;simp),Fin.prod_univ_three]
    simp only[jetMon3_zero,jetMon3_one,jetMon3_two]
    have hneg:(-MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2:LocalJet F)^k =
      MvPolynomial.C (Polynomial.C ((-1:F)^k))*MvPolynomial.C (Polynomial.X^(2*k))*MvPolynomial.X 2^k:=by
     have hbase:(-MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2:LocalJet F) =
       MvPolynomial.C (Polynomial.C (-1:F))*MvPolynomial.C (Polynomial.X^2)*MvPolynomial.X 2:=by
      rw[Polynomial.C_neg,Polynomial.C_1,map_neg,map_one];ring
     rw[hbase,mul_pow,mul_pow, ←map_pow MvPolynomial.C, ←map_pow Polynomial.C, ←map_pow MvPolynomial.C, ←pow_mul]
    have hX3:(MvPolynomial.C (Polynomial.X^3)*MvPolynomial.X 0:LocalJet F)^m =
      MvPolynomial.C (Polynomial.X^(3*m))*MvPolynomial.X 0^m:=by
     rw[mul_pow, ←map_pow MvPolynomial.C, ←pow_mul]
    have hX1:(MvPolynomial.C Polynomial.X*MvPolynomial.X 1:LocalJet F)^(n-m-k) =
      MvPolynomial.C (Polynomial.X^(n-m-k))*MvPolynomial.X 1^(n-m-k):=by
     rw[mul_pow, ←map_pow MvPolynomial.C]
    have hnat1:(n.choose m:LocalJet F)=MvPolynomial.C (Polynomial.C (n.choose m:F)):=by simp
    have hnat2:((n-m).choose k:LocalJet F)=MvPolynomial.C (Polynomial.C ((n-m).choose k:F)):=by simp
    rw[hneg,hX3,hX1,hnat1,hnat2]
    have hCprod:
      (MvPolynomial.C (Polynomial.monomial a (1:F)):LocalJet F) *
       MvPolynomial.C (Polynomial.X^(3*m)) *
       MvPolynomial.C (Polynomial.C ((-1:F)^k)) *
       MvPolynomial.C (Polynomial.X^(2*k)) *
       MvPolynomial.C (Polynomial.X^(n-m-k)) *
       MvPolynomial.C (Polynomial.C ((n-m).choose k:F)) *
       MvPolynomial.C (Polynomial.C (n.choose m:F)) =
      (MvPolynomial.C (Polynomial.monomial (a+n+2*m+k)
       ((-1:F)^k*(n.choose m:F)*((n-m).choose k:F))):LocalJet F):=by
     simp only[←map_mul MvPolynomial.C]
     apply congrArg MvPolynomial.C
     rw[Polynomial.monomial_one_right_eq_X_pow, ←Polynomial.C_mul_X_pow_eq_monomial]
     have hpowX:(Polynomial.X:Polynomial F)^a*Polynomial.X^(3*m) *
       Polynomial.X^(2*k)*Polynomial.X^(n-m-k) =
       Polynomial.X^(a+n+2*m+k):=by
      simp only[←pow_add];congr 1;omega
     rw[←hpowX,map_mul,map_mul];ring
    have hZpow:(MvPolynomial.X 1:LocalJet F)^(n-m-k)*MvPolynomial.X 1^(j-i) =
      (MvPolynomial.X 1:LocalJet F)^(n-m-k+(j-i)):=(pow_add _ _ _).symm
    have hEpow:(MvPolynomial.X 2:LocalJet F)^k*MvPolynomial.X 2^i =
      (MvPolynomial.X 2:LocalJet F)^(k+i):=(pow_add _ _ _).symm
    rw[←hCprod, ←hZpow, ←hEpow];ring
   rw[hexp,MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
   by_cases hcond:e 0+e 1+e 2+r=q∧d=a+(q-j-r)+2*e 0+(e 2-i)∧i≤e 2
   · rw[if_pos hcond]
     by_cases hbound:e 0≤n∧e 2-i≤n-e 0
     · rw[Finset.sum_eq_single (e 0)]
       · rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,Finset.sum_eq_single (e 2-i)]
         · have hje:jetMon3 (e 0) (n-e 0-(e 2-i)+(j-i)) ((e 2-i)+i)=e:=by
            ext s;fin_cases s<;>simp[jetMon3]<;>omega
           rw[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,if_pos hje,
            Polynomial.coeff_smul,Polynomial.coeff_monomial,Finsupp.single_apply,
            if_pos (by omega),smul_eq_mul,mul_one]
           simp only[shearCoeff,if_pos hcond.2.2]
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
           have hne:jetMon3 (e 0) (n-e 0-k+(j-i)) (k+i)≠e:=by
            intro h;have:=congrArg (fun g:Fin 3 →₀ ℕ=>g 2) h
            simp only[jetMon3_two] at this;omega
           simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,hne]
         · intro h';exact(h' (Finset.mem_range.mpr (by omega))).elim
       · intro m _ hmne
         rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
         apply Finset.sum_eq_zero;intro k _
         have hne:jetMon3 m (n-m-k+(j-i)) (k+i)≠e:=by
          intro h;have:=congrArg (fun g:Fin 3 →₀ ℕ=>g 0) h
          simp only[jetMon3_zero] at this;exact hmne this
         simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,hne]
       · intro h';exact(h' (Finset.mem_range.mpr (by omega))).elim
     ·
      have hLHS0: ∑m∈Finset.range (n+1),
        ((∑k∈Finset.range (n-m+1),
         ((-1:F)^k*(n.choose m:F)*((n-m).choose k:F)) •
          MvPolynomial.monomial (jetMon3 m (n-m-k+(j-i)) (k+i))
           (Polynomial.monomial (a+n+2*m+k) (1:F))).coeff e).coeff d=0:=by
       apply Finset.sum_eq_zero;intro m hm
       rw[Finset.mem_range] at hm
       rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
       apply Finset.sum_eq_zero;intro k hk
       rw[Finset.mem_range] at hk
       have hne:jetMon3 m (n-m-k+(j-i)) (k+i)≠e:=by
        intro h
        have h0:=congrArg (fun g:Fin 3 →₀ ℕ=>g 0) h
        have h2:=congrArg (fun g:Fin 3 →₀ ℕ=>g 2) h
        simp only[jetMon3_zero,jetMon3_two] at h0 h2
        omega
       simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,hne]
      rw[hLHS0,mul_zero]
      simp only[shearCoeff,if_pos hcond.2.2]
      by_cases h1:e 0≤n
      · have h2:q-j-(e 0+r)<e 2-i:=by omega
        rw[Nat.choose_eq_zero_of_lt h2];simp
      · have h2:q-j<e 0+r:=by omega
        rw[Nat.choose_eq_zero_of_lt h2];simp
   · rw[if_neg hcond]
     rw[show(∑m∈Finset.range (n+1),
       ((∑k∈Finset.range (n-m+1),
        ((-1:F)^k*(n.choose m:F)*((n-m).choose k:F)) •
         MvPolynomial.monomial (jetMon3 m (n-m-k+(j-i)) (k+i))
          (Polynomial.monomial (a+n+2*m+k) (1:F))).coeff e).coeff d)=0 from by
      apply Finset.sum_eq_zero;intro m hm
      rw[Finset.mem_range] at hm
      rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero;intro k hk
      rw[Finset.mem_range] at hk
      by_cases hje:jetMon3 m (n-m-k+(j-i)) (k+i)=e
      · have h0:=congrArg (fun g:Fin 3 →₀ ℕ=>g 0) hje
        have h1:=congrArg (fun g:Fin 3 →₀ ℕ=>g 1) hje
        have h2:=congrArg (fun g:Fin 3 →₀ ℕ=>g 2) hje
        simp only[jetMon3_zero,jetMon3_one,jetMon3_two] at h0 h1 h2
        have hdne:a+n+2*m+k≠d:=by intro hd;apply hcond;refine⟨by omega,by omega,by omega⟩
        simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,hje,Polynomial.coeff_smul,
         Polynomial.coeff_monomial,hdne]
      · simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,hje],mul_zero]
 · rw[if_neg hr,map_zero]
   simp only[MvPolynomial.coeff_zero,Pi.zero_apply,Polynomial.coeff_zero]
   split_ifs with hcond
   · simp only[shearCoeff,if_pos hcond.2.2]
     rw[Nat.choose_eq_zero_of_lt (by omega:q-j<e 0+r)];simp
   · rfl
theorem exists_block_centered_kernel(w t u L g q k:ℕ):
  let cols:=((Finset.range (min q t+1)) ×ˢ (Finset.range (u+1))).filter
   (fun ji=>ji.2≤ji.1∧ji.1+ji.2≤w∧w≤k+ji.1+ji.2∧k+ji.1+ji.2<w+L)
  ∃v:Fin (uCount w t u L g q k)→(cols→F),
   LinearIndependent F v ∧
   ∀idx:Fin (uCount w t u L g q k), ∀r≤g,
    localTrunc F L (localShear F (hasseY r
     (∑ji:cols,v idx ji •
      MvPolynomial.monomial (jetMon3 (q-ji.1.1) (ji.1.1-ji.1.2) ji.1.2)
       (Polynomial.monomial (k+ji.1.1+ji.1.2-w) (1:F)))))=0:=by
 classical
 set cols:=((Finset.range (min q t+1)) ×ˢ (Finset.range (u+1))).filter
  (fun ji=>ji.2≤ji.1∧ji.1+ji.2≤w∧w≤k+ji.1+ji.2∧k+ji.1+ji.2<w+L)
 set rows:=((Finset.range (q+1)) ×ˢ (Finset.range (q+1))).filter
  (fun yh=>yh.1+yh.2≤q∧yh.1+q+k+2*yh.2<w+L+3*min yh.2 g)
 let Φ:(cols→F) →ₗ[F] (rows→F):=
  { toFun:=fun c yh=> ∑ji:cols,c ji*shearCoeff (F:=F) q ji.1.1 ji.1.2 yh.1.1 yh.1.2
    map_add':=fun c1 c2=>by ext yh;simp[add_mul,Finset.sum_add_distrib]
    map_smul':=fun s c=>by ext yh;simp[mul_assoc,Finset.mul_sum] }
 have hker_dim:uCount w t u L g q k≤Module.finrank F (LinearMap.ker Φ):=by
  have hnull:=Φ.finrank_range_add_finrank_ker
  rw[Module.finrank_pi,Fintype.card_coe] at hnull
  have hrg:Module.finrank F (LinearMap.range Φ)≤rows.card:=by
   refine(LinearMap.range Φ).finrank_le.trans ?_
   rw[Module.finrank_pi,Fintype.card_coe]
  change cols.card-rows.card≤Module.finrank F (LinearMap.ker Φ)
  omega
 let b:=Module.finBasis F (LinearMap.ker Φ)
 let emb:Fin (uCount w t u L g q k)→Fin (Module.finrank F (LinearMap.ker Φ)):=Fin.castLE hker_dim
 let v:Fin (uCount w t u L g q k)→(cols→F):=fun idx=>(b (emb idx)).1
 refine⟨v, ?_, ?_⟩
 · have hli1:LinearIndependent F (fun idx:Fin (uCount w t u L g q k)=>b (emb idx)):=
    b.linearIndependent.comp emb (Fin.castLE_injective hker_dim)
   exact hli1.map' (LinearMap.ker Φ).subtype (Submodule.ker_subtype _)
 · intro idx r hrg
   have hmem:v idx∈LinearMap.ker Φ:=(b (emb idx)).2
   have hΦ0:∀yh:rows, ∑ji:cols,v idx ji*shearCoeff (F:=F) q ji.1.1 ji.1.2 yh.1.1 yh.1.2=0:=
    fun yh=>congrFun (LinearMap.mem_ker.mp hmem) yh
   apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro d
   rw[coeff_localTrunc]
   simp only[MvPolynomial.coeff_zero,Pi.zero_apply,Polynomial.coeff_zero]
   split_ifs with hdL
   · let shearL:LocalJet F →ₗ[F] LocalJet F:=((localShear F).restrictScalars F).toLinearMap
     change ((shearL (hasseY r (∑ji:cols,_))).coeff e).coeff d=0
     rw[map_sum,map_sum,MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
     by_cases hact:e 0+e 1+e 2+r=q∧d+w+3*r=q+k+e 2+2*(e 0+r)
     · have hyh:(e 2,e 0+r)∈rows:=by
        simp only[rows,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
        refine⟨⟨by omega,by omega⟩,by omega,by omega⟩
       have hterm (ji:cols):
         ((shearL (hasseY r (v idx ji •
          MvPolynomial.monomial (jetMon3 (q-ji.1.1) (ji.1.1-ji.1.2) ji.1.2)
           (Polynomial.monomial (k+ji.1.1+ji.1.2-w) (1:F))))).coeff e).coeff d =
         ((e 0+r).choose r:F)*(v idx ji*shearCoeff (F:=F) q ji.1.1 ji.1.2 (e 2) (e 0+r)):=by
        have hji:=ji.2
        simp only[cols,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
        rw[map_smul,map_smul,MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul]
        change v idx ji*((localShear F (hasseY r _)).coeff e).coeff d=_
        rw[coeff_localShear_hasseY_monomial q ji.1.1 ji.1.2 (k+ji.1.1+ji.1.2-w) r
          hji.2.1 (by omega) e d]
        by_cases hrj:r≤q-ji.1.1
        · by_cases hie:ji.1.2≤e 2
          · rw[if_pos ⟨hact.1,by omega,hie⟩];ring
          · rw[if_neg (fun h=>hie h.2.2),mul_zero]
            simp only[shearCoeff,if_neg hie,mul_zero]
        · have hsc0:shearCoeff (F:=F) q ji.1.1 ji.1.2 (e 2) (e 0+r)=0:=by
           simp only[shearCoeff]
           split_ifs
           · rw[Nat.choose_eq_zero_of_lt (by omega:q-ji.1.1<e 0+r)];simp
           · rfl
          rw[hsc0,mul_zero,mul_zero,mul_zero,ite_self,mul_zero]
       simp_rw [hterm, ←Finset.mul_sum]
       rw[hΦ0 ⟨(e 2,e 0+r),hyh⟩,mul_zero]
     · apply Finset.sum_eq_zero;intro ji _
       have hji:=ji.2
       simp only[cols,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
       rw[map_smul,map_smul,MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul]
       change v idx ji*((localShear F (hasseY r _)).coeff e).coeff d=0
       rw[coeff_localShear_hasseY_monomial q ji.1.1 ji.1.2 (k+ji.1.1+ji.1.2-w) r
         hji.2.1 (by omega) e d]
       by_cases hrj:r≤q-ji.1.1
       · rw[if_neg (fun hc=>hact ⟨hc.1,by omega⟩),mul_zero]
       · have hsc0:shearCoeff (F:=F) q ji.1.1 ji.1.2 (e 2) (e 0+r)=0:=by
          simp only[shearCoeff]
          split_ifs
          · rw[Nat.choose_eq_zero_of_lt (by omega:q-ji.1.1<e 0+r)];simp
          · rfl
         rw[hsc0,mul_zero,ite_self,mul_zero]
   · rfl
end LocalHasseY
section SimplePoleKerSec
variable{F:Type} [Field F]
def SingleSeedSlice(F:Type)[Field F](i:Fin 2)(B L D w t u:ℕ):
  Submodule F (TrueSource2 F) where
 carrier:={P | ∀e a s,sourceCoeff2 P e a s≠0 →
  TriSupport D w t u e∧a<L∧s i≤B∧s (otherBlock i)=0}
 zero_mem':=by intro _ _ _ h;exact(h (by simp[sourceCoeff2])).elim
 add_mem':=fun {P Q} hP hQ e a s hne=>by
  by_contra hnot;apply hne
  have h1:sourceCoeff2 P e a s=0:=by by_contra h;exact hnot (hP e a s h)
  have h2:sourceCoeff2 Q e a s=0:=by by_contra h;exact hnot (hQ e a s h)
  simp only[sourceCoeff2,MvPolynomial.coeff_add,Polynomial.coeff_add] at h1 h2 ⊢
  rw[h1,h2,add_zero]
 smul_mem':=fun c {P} hP e a s hne=>by
  by_contra hnot;apply hne
  have h1:sourceCoeff2 P e a s=0:=by by_contra h;exact hnot (hP e a s h)
  simp only[sourceCoeff2,MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul] at h1 ⊢
  rw[h1,mul_zero]
set_option maxSynthPendingDepth 16 in
theorem singleSeedSlice_finite_and_finrank(F:Type)[Field F](i:Fin 2)(B L D w t u:ℕ):
  Module.Finite F (SingleSeedSlice F i B L D w t u) ∧
   Module.finrank F (SingleSeedSlice F i B L D w t u)=(B+1)*L*triCount D w t u:=by
 classical
 have hoth_ne:otherBlock i≠i:=by fin_cases i<;>decide
 have hfin2_cases:∀j:Fin 2,j≠i→j= otherBlock i:=by
  intro j hj;fin_cases i<;>fin_cases j<;>simp_all[otherBlock]
 let idx:=(triSupportFinset D w t u) ×ˢ ((Finset.range L) ×ˢ (Finset.range (B+1)))
 let basisFun:idx→ SingleSeedSlice F i B L D w t u:=fun x=>
  ⟨MvPolynomial.monomial x.1.1 (Polynomial.monomial x.1.2.1 (MvPolynomial.monomial (Finsupp.single i x.1.2.2) (1:F))),
   fun e a s hne=>by
    have hx:=x.2
    simp only[idx,Finset.mem_product,mem_triSupportFinset,Finset.mem_range] at hx
    simp only[sourceCoeff2,MvPolynomial.coeff_monomial] at hne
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
  have hval:=congrArg (fun P:SingleSeedSlice F i B L D w t u=>
   sourceCoeff2 P.1 x.1.1 x.1.2.1 (Finsupp.single i x.1.2.2)) hc
  simp only[Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_zero,sourceCoeff2,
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
    if h:(e,a,s i)∈idx then (sourceCoeff2 P.1 e a s)•basisFun ⟨(e,a,s i),h⟩ else 0:=by
   apply Subtype.ext
   apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a;apply MvPolynomial.ext;intro s
   change sourceCoeff2 P.1 e a s=_
   simp only[Submodule.coe_sum]
   rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
   by_cases hnz:sourceCoeff2 P.1 e a s≠0
   · have hcond:=P.2 e a s hnz
     have he:e∈P.1.support:=MvPolynomial.mem_support_iff.mpr fun h=>hnz (by simp[sourceCoeff2,h])
     have ha:a∈(P.1.coeff e).support:=Polynomial.mem_support_iff.mpr fun h=>hnz (by simp[sourceCoeff2,h])
     have hs:s∈((P.1.coeff e).coeff a).support:=MvPolynomial.mem_support_iff.mpr hnz
     have hs_eq:Finsupp.single i (s i)=s:=by
      ext j;by_cases hji:j=i
      · rw[hji,Finsupp.single_eq_same]
      · rw[hfin2_cases j hji,Finsupp.single_eq_of_ne hoth_ne,hcond.2.2.2]
     have hmem:(e,a,s i)∈idx:=by
      simp only[idx,Finset.mem_product,mem_triSupportFinset,Finset.mem_range]
      exact⟨hcond.1,hcond.2.1,by omega⟩
     rw[Finset.sum_eq_single e]
     · rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum,
        Finset.sum_eq_single a]
       · rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum,
          Finset.sum_eq_single s]
         · rw[dif_pos hmem]
           simp[basisFun,hs_eq,sourceCoeff2]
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
 simp only[idx,Finset.card_product,Finset.card_range,card_triSupportFinset]
 ring
theorem finite_singleSeedSlice(F:Type)[Field F](i:Fin 2)(B L D w t u:ℕ):
  Module.Finite F (SingleSeedSlice F i B L D w t u):=
 (singleSeedSlice_finite_and_finrank F i B L D w t u).1
def SimplePoleKer(F:Type)[Field F](i:Fin 2)(B L D w t u g:ℕ)(a b c':F):
  Submodule F (SingleSeedSlice F i B L D w t u) where
 carrier:={P | ∀r≤g,
  (MvPolynomial.C (Polynomial.X^L):JetPolys2 (SeedFrac F)) ∣
   forward2Gen Polynomial.X (Polynomial.C (residue i a b c')) (sourceHasse2Gen i r P.1)}
 zero_mem':=fun r _=>by simp
 add_mem':=fun {P Q} hP hQ r hr=>by
  change _∣forward2Gen _ _ (sourceHasse2Gen i r (P.1+Q.1))
  rw[map_add,map_add]
  exact dvd_add (hP r hr) (hQ r hr)
 smul_mem':=fun s {P} hP r hr=>by
  change _∣forward2Gen _ _ (sourceHasse2Gen i r (s•P.1))
  rw[map_smul,map_smul,Algebra.smul_def]
  exact dvd_mul_of_dvd_right (hP r hr) _
def translateYNegCoeff(V:LocalJet F)(e:Fin 3 →₀ ℕ)(a:ℕ):Polynomial F:=
 ∑d∈V.support,
  if d 1=e 1∧d 2=e 2∧e 0≤d 0 then
   Polynomial.C (((V.coeff d).coeff a)*(-1:F)^(d 0-e 0)*((d 0).choose (e 0):F)) *
    Polynomial.X^(d 0-e 0)
  else 0
lemma translateYNegCoeff_eval_zero(V:LocalJet F)(e:Fin 3 →₀ ℕ)(a:ℕ):
  (translateYNegCoeff V e a).eval 0=(V.coeff e).coeff a:=by
 classical
 unfold translateYNegCoeff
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
lemma translateYNegCoeff_eval_identity{R:Type*} [CommRing R][Algebra F R]
  (V:LocalJet F)(S:Finset ((Fin 3 →₀ ℕ)×ℕ))
  (hS:∀d∈V.support, ∀a∈(V.coeff d).support, ∀m≤d 0,(jetMon3 m (d 1) (d 2),a)∈S)
  (u y z v:R)(base:Polynomial F →+* R)(hbase:∀s:F,base (Polynomial.C s)=algebraMap F R s):
  ∑ea∈S,
   Polynomial.aeval u (translateYNegCoeff V ea.1 ea.2) *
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
    Polynomial.aeval u (translateYNegCoeff V ea.1 ea.2) *
     base (Polynomial.monomial ea.2 1)*y^ea.1 0*z^ea.1 1*v^ea.1 2 =
   ∑d∈V.support, ∑ea∈S,
    if d 1=ea.1 1∧d 2=ea.1 2∧ea.1 0≤d 0 then
     algebraMap F R (((V.coeff d).coeff ea.2)*(-1:F)^(d 0-ea.1 0)*((d 0).choose (ea.1 0):F)) *
      u^(d 0-ea.1 0)*base (Polynomial.monomial ea.2 1)*y^ea.1 0*z^ea.1 1*v^ea.1 2
    else 0:=by
  simp_rw [translateYNegCoeff,map_sum,Finset.sum_mul]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl;intro d _
  apply Finset.sum_congr rfl;intro ea _
  split_ifs<;>simp[Polynomial.aeval_C,Polynomial.aeval_X]
 rw[hLHS]
 apply Finset.sum_congr rfl;intro d hd
 let T:=((V.coeff d).support) ×ˢ (Finset.range (d 0+1))
 let emb:(ℕ×ℕ) ↪ ((Fin 3 →₀ ℕ)×ℕ):=
  ⟨fun am=>(jetMon3 am.2 (d 1) (d 2),am.1),by
   intro x1 x2 h
   have h1:=congrArg (fun p:(Fin 3 →₀ ℕ)×ℕ=>p.1 0) h
   have h2:=congrArg Prod.snd h
   simp only[jetMon3_zero] at h1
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
   simp only[emb,Function.Embedding.coeFn_mk,jetMon3_zero,jetMon3_one,jetMon3_two]
   rw[if_pos ⟨trivial,trivial,by omega⟩]
 · intro ea _ hnot
   split_ifs with h
   · by_cases ha:ea.2∈(V.coeff d).support
     · exfalso;apply hnot
       rw[Finset.mem_map]
       refine⟨(ea.2,ea.1 0),by simp[T,ha];omega, ?_⟩
       apply Prod.ext
       · ext s;fin_cases s<;>simp[emb,jetMon3]<;>omega
       · rfl
     · rw[Polynomial.notMem_support_iff.mp ha];simp
   · rfl
lemma forward2Gen_zero_map_localJet(V:LocalJet F):
  forward2Gen Polynomial.X (0:Polynomial (SeedFrac F))
    (MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R:=F))) V) =
   MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap F (SeedFrac F))))
    ![MvPolynomial.C Polynomial.X*MvPolynomial.X 0,
     MvPolynomial.X 0+MvPolynomial.C Polynomial.X*MvPolynomial.X 1,
     MvPolynomial.X 1+MvPolynomial.C Polynomial.X*MvPolynomial.X 2] V:=by
 have hcomp:(forward2Gen Polynomial.X (0:Polynomial (SeedFrac F))).toRingHom.comp
   (MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R:=F)))) =
   MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap F (SeedFrac F))))
    ![MvPolynomial.C Polynomial.X*MvPolynomial.X 0,
     MvPolynomial.X 0+MvPolynomial.C Polynomial.X*MvPolynomial.X 1,
     MvPolynomial.X 1+MvPolynomial.C Polynomial.X*MvPolynomial.X 2]:=by
  apply MvPolynomial.ringHom_ext
  · intro q
    simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
     MvPolynomial.map_C,Polynomial.coe_mapRingHom,MvPolynomial.eval₂Hom_C]
    change MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F)))) _
     (MvPolynomial.C (q.map MvPolynomial.C))=_
    rw[MvPolynomial.eval₂Hom_C,RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.map_map]
    congr 1
  · intro j
    fin_cases j
    · simp[forward2Gen]
    · simp[forward2Gen];ring
    · have hz:hasse2 (0:Polynomial (SeedFrac F))=0:=by simpa using hasse2_C (0:SeedFrac F)
      simp[forward2Gen,hasse2_X,hz];exact add_comm _ _
 exact RingHom.congr_fun hcomp V
end SimplePoleKerSec
end
end Koala7000.Plucker
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace Koala7000.Plucker
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Polynomial MvPolynomial Finset
open Koala7000.TriNodeRank (TriSupport triCount LocalJet localShear localTrunc coeff_localTrunc)
open Koala6971.Order2 (TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul)
open K1_14_1 (otherBlock)
open K1_14_1_7 (Seed SeedFrac Exponent residue)
open scoped Polynomial BigOperators
section SimplePoleKerSec
variable{F:Type} [Field F]
theorem mobius_centered_mem_ker(i:Fin 2)(B L D g:ℕ)(a b c':F)(hb:b≠0)
  {ι:Type*} [Fintype ι](V:ι→ LocalJet F)
  (hVD:∀m, ∀e∈(V m).support,e 0≤D)
  (hVker:∀m, ∀r≤g,localTrunc F L (localShear F (hasseY r (V m)))=0)
  (q:ι→ Polynomial F)
  (polyEntry:(Fin 3 →₀ ℕ)→ℕ→ Polynomial F)
  (hdeg:∀e a,(polyEntry e a).natDegree≤B)
  (Q:TrueSource2 F)
  (hQ_coeff:∀e aX,((Q.coeff e).coeff aX)=embedUnivarSeed i (mobiusHomog B a b c' (polyEntry e aX)))
  (hQ_eval:∀(R:Type)[CommRing R][Algebra F R](u:R)(y z v:R)(base:Polynomial F →+* R),
   (∀s:F,base (Polynomial.C s)=algebraMap F R s) →
   (∑e∈Q.support, ∑k∈(Q.coeff e).support,
    Polynomial.aeval u (polyEntry e k)*base (Polynomial.monomial k 1)*y^e 0*z^e 1*v^e 2) =
   ∑m:ι,Polynomial.aeval u (q m)*MvPolynomial.eval₂Hom base ![y-u,z,v] (V m)):
  ∀r≤g,
   (MvPolynomial.C (Polynomial.X^L):JetPolys2 (SeedFrac F)) ∣
    forward2Gen Polynomial.X (Polynomial.C (residue i a b c')) (sourceHasse2Gen i r Q):=by
 classical
 let SF:=SeedFrac F
 letI:Field SF:=inferInstanceAs (Field (SeedFrac F))
 let JR:=JetPolys2 SF
 letI:CommRing JR:=inferInstanceAs (CommRing (JetPolys2 (SeedFrac F)))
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
 let seedShift:Seed F →+* Polynomial SF:=
  MvPolynomial.eval₂Hom (Polynomial.C.comp inc)
   (fun j=>if j=i then Polynomial.C zi+Polynomial.X else Polynomial.C (algebraMap (Seed F) SF (MvPolynomial.X j)))
 have hseedShift_coeff (s:Seed F) (r:ℕ):
   (seedShift s).coeff r=algebraMap (Seed F) SF (K1_14_1_3.seedCoeff (R:=F) i r s):=by
  have hcomp:seedShift=(Polynomial.mapRingHom (algebraMap (Seed F) SF)).comp (K1_14_1_3.translation i).toRingHom:=by
   apply MvPolynomial.ringHom_ext
   · intro c
     simp[seedShift,K1_14_1_3.translation,inc,IsScalarTower.algebraMap_apply F (Seed F) SF,
      MvPolynomial.algebraMap_eq]
   · intro j
     simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      seedShift,K1_14_1_3.translation,MvPolynomial.eval₂Hom_X',MvPolynomial.aeval_X,
      Polynomial.coe_mapRingHom]
     split_ifs with hji
     · subst hji;simp[zi]
     · simp
  rw[hcomp,RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.coeff_map]
  rfl
 let FQ:Polynomial JR:=
  ∑e∈Q.support, ∑k∈(Q.coeff e).support,
   liftJR (seedShift ((Q.coeff e).coeff k)) *
    Polynomial.C (MvPolynomial.C (Polynomial.monomial k (1:SF))*Y0^e 0*Y1^e 1*Y2^e 2)
 have hFQ_coeff (r:ℕ):
   FQ.coeff r=forward2Gen Polynomial.X (Polynomial.C c0) (sourceHasse2Gen i r Q):=by
  rw[show FQ.coeff r= ∑e∈Q.support, ∑k∈(Q.coeff e).support,
    sfToJR ((seedShift ((Q.coeff e).coeff k)).coeff r) *
     (MvPolynomial.C (Polynomial.monomial k (1:SF))*Y0^e 0*Y1^e 1*Y2^e 2) from by
   simp only[FQ,Polynomial.finsetSum_coeff,liftJR,Polynomial.coe_mapRingHom]
   apply Finset.sum_congr rfl;intro e _
   apply Finset.sum_congr rfl;intro k _
   rw[Polynomial.coeff_mul_C,Polynomial.coeff_map]]
  conv_rhs=>
   rw[show sourceHasse2Gen i r Q= ∑e∈Q.support,MvPolynomial.monomial e
    (∑k∈(Q.coeff e).support,Polynomial.monomial k (K1_14_1_3.seedCoeff (R:=F) i r ((Q.coeff e).coeff k))) from rfl]
   rw[map_sum]
  apply Finset.sum_congr rfl;intro e _
  rw[forward_constant_monomial,Polynomial.map_sum,map_sum,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro k _
  rw[hseedShift_coeff,Polynomial.map_monomial]
  change MvPolynomial.C (Polynomial.C ((algebraMap (Seed F) SF) ((K1_14_1_3.seedCoeff i r) ((Q.coeff e).coeff k)))) *
    (MvPolynomial.C (Polynomial.monomial k (1:SF))*Y0^e 0*Y1^e 1*Y2^e 2)=_
  rw[←mul_assoc, ←mul_assoc, ←mul_assoc, ←map_mul MvPolynomial.C,Polynomial.C_mul_monomial,mul_one]
 let linDen:Polynomial SF:=Polynomial.C u0+Polynomial.C (inc c')*Polynomial.X
 have hmod_entry (p:Polynomial F) (hp:p.natDegree≤B):
   Polynomial.X^(g+1) ∣
    seedShift (embedUnivarSeed i (mobiusHomog B a b c' p)) -
     linDen^B*Polynomial.aeval cEps (p.map (Polynomial.C.comp inc)):=by
  have hshift_eval (q:Polynomial F):
    seedShift (embedUnivarSeed i q)=Polynomial.aeval (Polynomial.C zi+Polynomial.X) (q.map (Polynomial.C.comp inc)):=by
   induction q using Polynomial.induction_on' with
   | add q1 q2 h1 h2=>
    rw[show embedUnivarSeed i (q1+q2)=embedUnivarSeed i q1+embedUnivarSeed i q2 from map_add _ _ _,
     map_add,Polynomial.map_add,map_add,h1,h2]
   | monomial k s=>
    simp[embedUnivarSeed,seedShift,Polynomial.aeval_monomial,Polynomial.map_monomial]
  rw[hshift_eval,mobiusHomog]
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
  have hL:Polynomial.aeval (Polynomial.C zi+Polynomial.X) ((mobiusHomog B a b c' p).map (Polynomial.C.comp inc)) =
    ∑k∈Finset.range (B+1),
     Polynomial.C (inc (p.coeff k))*(Polynomial.C (inc a)*(Polynomial.C zi+Polynomial.X))^k *
      linDen^(B-k):=by
   unfold mobiusHomog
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
  rw[←mobiusHomog,hL,hR, ←Finset.sum_sub_distrib]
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
       (hasseY j (V m)) =
      Polynomial.C (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom inc))
       ![MvPolynomial.C Polynomial.X*MvPolynomial.X 0,Y1,Y2] (hasseY j (V m))):=by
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
     exact RingHom.congr_fun hcomp (hasseY j (V m))
    have hY1:Y1=MvPolynomial.X 0+MvPolynomial.C Polynomial.X*MvPolynomial.X 1:=add_comm _ _
    have hY2:Y2=MvPolynomial.X 1+MvPolynomial.C Polynomial.X*MvPolynomial.X 2:=add_comm _ _
    rw[hevalC,hY1,hY2,Polynomial.coeff_mul_C]
    exact dvd_mul_of_dvd_right (fwdX_C_dvd_of_localTrunc_zero inc L (hasseY j (V m)) (hVker m j hj)) _
  ·
   have hdvd_X:Polynomial.X^(g+1)∣(liftJR Δ)^j:=by
    have h1:Polynomial.X∣liftJR Δ:=by
     have:=map_dvd liftJR hX_dvd_Δ
     simpa[liftJR] using this
    exact dvd_trans (pow_dvd_pow Polynomial.X (by omega:g+1≤j)) (pow_dvd_pow_of_dvd h1 j)
   obtain⟨U,hU⟩:=dvd_mul_of_dvd_left hdvd_X
    (MvPolynomial.eval₂Hom baseJR
     ![Polynomial.C (MvPolynomial.C Polynomial.X*MvPolynomial.X 0),Polynomial.C Y1,Polynomial.C Y2]
     (hasseY j (V m)))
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
end Koala7000.Plucker
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace Koala7000.Plucker
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Polynomial MvPolynomial Finset
open Koala7000.TriNodeRank (TriSupport triCount LocalJet localShear localTrunc coeff_localTrunc)
open Koala6971.Order2 (TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul)
open K1_14_1 (otherBlock)
open K1_14_1_7 (Seed SeedFrac Exponent residue)
open scoped Polynomial BigOperators
section SimplePoleKerSec
variable{F:Type} [Field F]
set_option maxSynthPendingDepth 16 in
private lemma linearIndependent_simplePoleKer_iff{F:Type} [Field F]{i:Fin 2}
  {B L D w t u g:ℕ}{a b c':F}{ι:Type*} [Fintype ι]
  (v:ι→ SimplePoleKer F i B L D w t u g a b c'):
  LinearIndependent F v↔ ∀f:ι→F, ∑x:ι,f x•v x=0→ ∀x,f x=0:=
 Fintype.linearIndependent_iff
private theorem simple_pole_grade_kernel_ge(F:Type)[Field F](i:Fin 2)
  (B L D w t u g:ℕ)(a b c':F)(hb:b≠0)(k:Fin (w+L)):
  ∃(m:ℕ) (vecs:Fin m→ SimplePoleKer F i B L D w t u g a b c'),
   (B+1)*gradeU D w t u L g k.1-gradeG D w t u L g k.1≤ m ∧
   LinearIndependent F vecs ∧
   ∀idx e aX s,sourceCoeff2 (vecs idx).1.1 e aX s≠0 →
    aX+w=k.1+(e 1+2*e 2):=by
 classical
 let colsOf (q:ℕ):=
  ((Finset.range (min q t+1)) ×ˢ (Finset.range (u+1))).filter
   (fun ji=>ji.2≤ji.1∧ji.1+ji.2≤w∧w≤k.1+ji.1+ji.2∧k.1+ji.1+ji.2<w+L)
 have hblk (q:Fin (D+1)):=exists_block_centered_kernel (F:=F) w t u L g q.1 k.1
 choose vblk hvblk_li hvblk_ker using hblk
 let SigIdx:=Σ q:Fin (D+1),Fin (uCount w t u L g q.1 k.1)
 let s:=gradeU D w t u L g k.1
 have hcardSig:Fintype.card SigIdx=s:=by
  simp only[SigIdx,s,gradeU,Fintype.card_sigma,Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun q=>uCount w t u L g q k.1) (D+1)
 let eqvSig:Fin s ≃ SigIdx:=(Fintype.equivFinOfCardEq hcardSig).symm
 let V (idx:Fin s):LocalJet F:=
  let q:=(eqvSig idx).1
  let jx:=(eqvSig idx).2
  ∑ji:colsOf q.1,vblk q jx ji •
   MvPolynomial.monomial (jetMon3 (q.1-ji.1.1) (ji.1.1-ji.1.2) ji.1.2)
    (Polynomial.monomial (k.1+ji.1.1+ji.1.2-w) (1:F))
 let degV (idx:Fin s):ℕ:=(eqvSig idx).1.1
 have hV_supp (idx:Fin s) (e:Fin 3 →₀ ℕ) (aX:ℕ) (hnz:((V idx).coeff e).coeff aX≠0):
   TriSupport D w t u e∧e 0+e 1+e 2=degV idx∧aX<L∧aX+w=k.1+(e 1+2*e 2):=by
  set q:=(eqvSig idx).1
  set jx:=(eqvSig idx).2
  change ((∑ji:colsOf q.1,vblk q jx ji •
   (MvPolynomial.monomial (jetMon3 (q.1-ji.1.1) (ji.1.1-ji.1.2) ji.1.2)
    (Polynomial.monomial (k.1+ji.1.1+ji.1.2-w) (1:F)):LocalJet F)).coeff e).coeff aX≠0 at hnz
  rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff] at hnz
  obtain⟨ji,_,hji_nz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
  have hji:=ji.2
  simp only[colsOf,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
  rw[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial] at hji_nz
  split_ifs at hji_nz with heq
  · subst heq
    rw[Polynomial.coeff_smul,Polynomial.coeff_monomial,Finsupp.single_apply] at hji_nz
    split_ifs at hji_nz with haeq
    · subst haeq
      refine⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
       (try simp only[jetMon3_zero,jetMon3_one,jetMon3_two,degV])<;>omega
    · simp at hji_nz
  · simp at hji_nz
 have hV_li:LinearIndependent F V:=by
  rw[Fintype.linearIndependent_iff]
  intro c hc idx
  set q:=(eqvSig idx).1
  have hq_sum: ∑jx:Fin (uCount w t u L g q.1 k.1),c (eqvSig.symm ⟨q,jx⟩)•vblk q jx=0:=by
   ext ji
   simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
   have hji:=ji.2
   simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
   let e0:=jetMon3 (q.1-ji.1.1) (ji.1.1-ji.1.2) ji.1.2
   let a0:=k.1+ji.1.1+ji.1.2-w
   have hval:=congrArg (fun H:LocalJet F=>(H.coeff e0).coeff a0) hc
   rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,
    show((0:LocalJet F).coeff e0).coeff a0=0 from by simp] at hval
   rw[←hval]
   rw[←Equiv.sum_comp eqvSig.symm,Fintype.sum_sigma]
   rw[Finset.sum_eq_single q]
   · apply Finset.sum_congr rfl;intro jx _
     rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul]
     congr 1
     dsimp only[V]
     rw[Equiv.apply_symm_apply,MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
     rw[Finset.sum_eq_single ji]
     · simp[e0,a0]
     · intro ji' _ hjine
       have hene:jetMon3 (q.1-ji'.1.1) (ji'.1.1-ji'.1.2) ji'.1.2≠e0:=by
        intro h;apply hjine;apply Subtype.ext
        have h1:=congrArg (fun g:Fin 3 →₀ ℕ=>g 1) h
        have h2:=congrArg (fun g:Fin 3 →₀ ℕ=>g 2) h
        simp only[e0,jetMon3_one,jetMon3_two] at h1 h2
        have hji':=ji'.2
        simp only[colsOf,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji'
        exact Prod.ext (by omega) h2
       simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,hene]
     · intro h';exact(h' (Finset.mem_univ _)).elim
   · intro q' _ hqne
     apply Finset.sum_eq_zero;intro jx _
     rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul]
     have h0:((V (eqvSig.symm ⟨q',jx⟩)).coeff e0).coeff a0=0:=by
      by_contra hnz
      have hs:=hV_supp (eqvSig.symm ⟨q',jx⟩) e0 a0 hnz
      have hdeg_e0:e0 0+e0 1+e0 2=q.1:=by
       simp only[e0,jetMon3_zero,jetMon3_one,jetMon3_two];omega
      have:q'.1=q.1:=by simpa[degV,hdeg_e0] using hs.2.1.symm
      exact hqne (Fin.ext this)
     rw[h0,mul_zero]
   · intro h';exact(h' (Finset.mem_univ _)).elim
  have h0:=Fintype.linearIndependent_iff.mp (hvblk_li q) _ hq_sum (eqvSig idx).2
  rw[show(⟨q,(eqvSig idx).2⟩:SigIdx)=eqvSig idx from Sigma.eta _,Equiv.symm_apply_apply] at h0
  exact h0
 by_cases ha0:a=0
 ·
  let m:=(B+1)*s
  let eqvM:Fin m ≃ Fin (B+1)×Fin s:=(finProdFinEquiv).symm
  let toSrc (p:Fin (B+1)) (idx:Fin s):TrueSource2 F:=
   MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R:=F))) (V idx) *
    MvPolynomial.C (Polynomial.C (MvPolynomial.X i^p.1))
  have hcoeff_toSrc (p:Fin (B+1)) (idx:Fin s) (e:Fin 3 →₀ ℕ) (aX:ℕ) (sv:Fin 2 →₀ ℕ):
    sourceCoeff2 (toSrc p idx) e aX sv =
     if sv=Finsupp.single i p.1 then ((V idx).coeff e).coeff aX else 0:=by
   simp only[sourceCoeff2,toSrc,mul_comm _ (MvPolynomial.C _),MvPolynomial.coeff_C_mul,
    Polynomial.coeff_C_mul,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coeff_map,
    MvPolynomial.X_pow_eq_monomial,MvPolynomial.C_mul',
    MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,smul_eq_mul]
   by_cases h:Finsupp.single i p.1=sv
   · rw[if_pos h,if_pos h.symm,mul_one]
   · rw[if_neg h,if_neg (Ne.symm h),mul_zero]
  let vecs:Fin m→ SimplePoleKer F i B L D w t u g a b c':=fun t_idx=>
   let p:=(eqvM t_idx).1
   let idx:=(eqvM t_idx).2
   ⟨⟨toSrc p idx,fun e aX sv hnz=>by
     rw[hcoeff_toSrc] at hnz
     split_ifs at hnz with hsv
     · subst hsv
       have hs:=hV_supp idx e aX hnz
       refine⟨hs.1,hs.2.2.1,by simp;omega, ?_⟩
       fin_cases i<;>simp[otherBlock]
     · exact(hnz rfl).elim⟩,
    fun r hr=>by
     have hhasse:sourceHasse2Gen i r (toSrc p idx) =
       if r≤p.1 then
        (p.1.choose r:F)•(MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R:=F))) (V idx) *
         MvPolynomial.C (Polynomial.C (MvPolynomial.X i^(p.1-r))))
       else 0:=by
      apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro aX;apply MvPolynomial.ext;intro sv
      change (((sourceHasse2Gen i r (toSrc p idx)).coeff e).coeff aX).coeff sv=_
      rw[coeff_sourceHasse2Gen]
      have hsc:(((toSrc p idx).coeff e).coeff aX) =
        (((V idx).coeff e).coeff aX)•(MvPolynomial.X i^p.1:Seed F):=by
       apply MvPolynomial.ext;intro sv'
       change sourceCoeff2 (toSrc p idx) e aX sv'=_
       rw[hcoeff_toSrc,MvPolynomial.X_pow_eq_monomial,MvPolynomial.coeff_smul,
        MvPolynomial.coeff_monomial,smul_eq_mul]
       by_cases h:sv'=Finsupp.single i p.1
       · rw[if_pos h,if_pos h.symm,mul_one]
       · rw[if_neg h,if_neg (Ne.symm h),mul_zero]
      rw[hsc,map_smul,MvPolynomial.coeff_smul]
      have hseed_pow:K1_14_1_3.seedCoeff (R:=F) i r (MvPolynomial.X i^p.1) =
        if r≤p.1 then (p.1.choose r:F)•(MvPolynomial.X i^(p.1-r):Seed F) else 0:=by
       change (K1_14_1_3.translation i (MvPolynomial.X i^p.1)).coeff r=_
       have htr:K1_14_1_3.translation i (MvPolynomial.X i^p.1:Seed F) =
         (Polynomial.C (MvPolynomial.X i)+Polynomial.X)^p.1:=by
        simp[K1_14_1_3.translation]
       rw[htr,add_comm,add_pow,Polynomial.finsetSum_coeff]
       by_cases hrp:r≤p.1
       · rw[if_pos hrp,Finset.sum_eq_single r]
         · rw[←map_pow Polynomial.C,
            show(p.1.choose r:Polynomial (Seed F))=Polynomial.C (p.1.choose r:Seed F) from by simp,
            mul_assoc, ←map_mul,mul_comm (Polynomial.X^r),Polynomial.coeff_C_mul_X_pow,
            if_pos rfl,MvPolynomial.smul_eq_C_mul,mul_comm]
           simp
         · intro j _ hjne
           rw[←map_pow Polynomial.C,
            show(p.1.choose j:Polynomial (Seed F))=Polynomial.C (p.1.choose j:Seed F) from by simp,
            mul_assoc, ←map_mul,mul_comm (Polynomial.X^j),Polynomial.coeff_C_mul_X_pow,
            if_neg (Ne.symm hjne)]
         · intro h';exact(h' (Finset.mem_range.mpr (by omega))).elim
       · rw[if_neg hrp]
         apply Finset.sum_eq_zero;intro j hj
         rw[Finset.mem_range] at hj
         rw[←map_pow Polynomial.C,
          show(p.1.choose j:Polynomial (Seed F))=Polynomial.C (p.1.choose j:Seed F) from by simp,
          mul_assoc, ←map_mul,mul_comm (Polynomial.X^j),Polynomial.coeff_C_mul_X_pow,
          if_neg (by omega)]
      rw[hseed_pow]
      split_ifs with hrp
      · rw[MvPolynomial.coeff_smul,MvPolynomial.coeff_smul,Polynomial.coeff_smul,
         MvPolynomial.coeff_smul,mul_comm _ (MvPolynomial.C _),MvPolynomial.coeff_C_mul,
         Polynomial.coeff_C_mul,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom,
         Polynomial.coeff_map,mul_comm (MvPolynomial.X i^(p.1-r)) (MvPolynomial.C _),
         MvPolynomial.C_mul',MvPolynomial.coeff_smul,smul_eq_mul,
         smul_eq_mul,smul_eq_mul,smul_eq_mul]
        ring
      · simp
     rw[hhasse]
     split_ifs with hrp
     · rw[map_smul,map_mul,Algebra.smul_def]
       refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ?_ _) _
       have hres0:residue i a b c'=0:=by simp[ha0,residue]
       rw[hres0,map_zero,forward2Gen_zero_map_localJet]
       have h0ker:=hvblk_ker (eqvSig idx).1 (eqvSig idx).2 0 (Nat.zero_le g)
       have hhasse0:hasseY 0 (V idx)=V idx:=by
        conv_lhs=>rw[(V idx).as_sum,map_sum]
        conv_rhs=>rw[(V idx).as_sum]
        apply Finset.sum_congr rfl;intro e _
        rw[hasseY_monomial];simp[Finsupp.single_zero]
       rw[hhasse0] at h0ker
       exact fwdX_C_dvd_of_localTrunc_zero (algebraMap F (SeedFrac F)) L (V idx) h0ker
     · simp⟩
  refine⟨m,vecs,by dsimp only[m,s];omega, ?_, ?_⟩
  · rw[linearIndependent_simplePoleKer_iff]
    intro cf hc' t_idx
    set p:=(eqvM t_idx).1
    have hV0: ∑idx:Fin s,cf (eqvM.symm (p,idx))•V idx=0:=by
     apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro aX
     rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,
      show((0:LocalJet F).coeff e).coeff aX=0 from by simp]
     have hval:=congrArg (fun P:SimplePoleKer F i B L D w t u g a b c'=>
      sourceCoeff2 P.1.1 e aX (Finsupp.single i p.1)) hc'
     simp only[Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_zero,sourceCoeff2,
      MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,Polynomial.finsetSum_coeff,
      Polynomial.coeff_smul,smul_eq_mul] at hval
     rw[show(((0:TrueSource2 F).coeff e).coeff aX).coeff (Finsupp.single i p.1)=0 from by simp] at hval
     rw[←hval, ←Equiv.sum_comp eqvM.symm,Fintype.sum_prod_type]
     rw[Finset.sum_eq_single p]
     · apply Finset.sum_congr rfl;intro idx _
       rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul]
       congr 1
       change ((V idx).coeff e).coeff aX =
        sourceCoeff2 (toSrc (eqvM (eqvM.symm (p,idx))).1 (eqvM (eqvM.symm (p,idx))).2) e aX (Finsupp.single i p.1)
       rw[Equiv.apply_symm_apply,hcoeff_toSrc,if_pos rfl]
     · intro p' _ hpne
       apply Finset.sum_eq_zero;intro idx _
       change cf (eqvM.symm (p',idx)) *
        sourceCoeff2 (toSrc (eqvM (eqvM.symm (p',idx))).1 (eqvM (eqvM.symm (p',idx))).2) e aX (Finsupp.single i p.1)=0
       rw[Equiv.apply_symm_apply,hcoeff_toSrc]
       have hne:Finsupp.single i p.1≠Finsupp.single i p'.1:=fun h=>
        hpne (Fin.ext (by simpa using (congrArg (fun f:Fin 2 →₀ ℕ=>f i) h).symm))
       rw[if_neg hne,mul_zero]
     · intro h';exact(h' (Finset.mem_univ _)).elim
    have h0:=Fintype.linearIndependent_iff.mp hV_li _ hV0 (eqvM t_idx).2
    rw[show(p,(eqvM t_idx).2)=eqvM t_idx from Prod.eta _,Equiv.symm_apply_apply] at h0
    exact h0
  · intro t_idx e aX sv hnz
    change sourceCoeff2 (toSrc (eqvM t_idx).1 (eqvM t_idx).2) e aX sv≠0 at hnz
    rw[hcoeff_toSrc] at hnz
    split_ifs at hnz with hsv
    · exact(hV_supp (eqvM t_idx).2 e aX hnz).2.2.2
    · exact(hnz rfl).elim
 ·
  let GradeRows:Finset ((Fin 3 →₀ ℕ)×ℕ):=
   ((triSupportFinset D w t u) ×ˢ (Finset.range L)).filter
    (fun ea=>ea.2+w=k.1+(ea.1 1+2*ea.1 2))
  let M:Fin s→GradeRows→ Polynomial F:=fun idx r=>
   translateYNegCoeff (V idx) r.1.1 r.1.2
  have hnzM:∃σ:Fin s ↪ GradeRows,(Matrix.of fun idx j=>M idx (σ j)).det≠0:=by
   have hli0:LinearIndependent F (fun idx:Fin s=>fun r:GradeRows=>(M idx r).eval 0):=by
    rw[Fintype.linearIndependent_iff]
    intro c hc
    apply Fintype.linearIndependent_iff.mp hV_li c
    apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro aX
    rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,
     show((0:LocalJet F).coeff e).coeff aX=0 from by simp]
    by_cases hmem:(e,aX)∈GradeRows
    · have h0:=congrFun hc ⟨(e,aX),hmem⟩
      simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,M,
       translateYNegCoeff_eval_zero] at h0
      simpa[MvPolynomial.coeff_smul,Polynomial.coeff_smul] using h0
    · apply Finset.sum_eq_zero;intro idx _
      rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul]
      have h0:((V idx).coeff e).coeff aX=0:=by
       by_contra hnz
       have hs:=hV_supp idx e aX hnz
       exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨mem_triSupportFinset.mpr hs.1,Finset.mem_range.mpr hs.2.2.1⟩,hs.2.2.2⟩)
      rw[h0,mul_zero]
   obtain⟨σ,hσ⟩:=exists_det_ne_zero_of_linearIndependent _ hli0
   refine⟨σ,fun h0=>hσ ?_⟩
   have hmap:=RingHom.map_det (Polynomial.evalRingHom (0:F)) (Matrix.of fun idx j=>M idx (σ j))
   rw[h0,map_zero] at hmap
   simpa[Matrix.map] using hmap.symm
  have hM_deg (idx:Fin s) (r:GradeRows):
    (M idx r).natDegree≤degV idx-(r.1.1 0+r.1.1 1+r.1.1 2) ∧
    (degV idx<r.1.1 0+r.1.1 1+r.1.1 2→M idx r=0):=by
   unfold M translateYNegCoeff
   constructor
   · refine(Polynomial.natDegree_sum_le _ _).trans ?_
     rw[Finset.fold_max_le]
     refine⟨Nat.zero_le _,fun d hd=> ?_⟩
     dsimp only[Function.comp_apply]
     split_ifs with h
     · by_cases hnz:((V idx).coeff d).coeff r.1.2=0
       · simp[hnz]
       · have hs:=hV_supp idx d r.1.2 hnz
         have hsub:d 0-r.1.1 0=degV idx-(r.1.1 0+r.1.1 1+r.1.1 2):=by omega
         rw[hsub]
         exact(Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
     · simp
   · intro hlt
     apply Finset.sum_eq_zero;intro d hd
     split_ifs with h
     · by_cases hnz:((V idx).coeff d).coeff r.1.2=0
       · simp[hnz]
       · have hs:=hV_supp idx d r.1.2 hnz;omega
     · rfl
  have hdegM (σ:Fin s ↪ GradeRows):
    (Matrix.of fun idx j=>M idx (σ j)).det.natDegree≤gradeG D w t u L g k.1:=by
   rw[Matrix.det_apply]
   refine(Polynomial.natDegree_sum_le _ _).trans ?_
   rw[Finset.fold_max_le]
   refine⟨Nat.zero_le _,fun π _=> ?_⟩
   dsimp only[Function.comp_apply]
   rw[Units.smul_def,zsmul_eq_mul,
    show((π.sign:ℤ):Polynomial F)=Polynomial.C ((π.sign:ℤ):F) from by simp]
   refine(Polynomial.natDegree_C_mul_le _ _).trans ?_
   by_cases hvalid:∀j:Fin s,(σ j).1.1 0+(σ j).1.1 1+(σ j).1.1 2≤degV (π j)
   · have hprod_le:(∏j:Fin s,M (π j) (σ j)).natDegree ≤
       ∑j:Fin s,(degV (π j)-((σ j).1.1 0+(σ j).1.1 1+(σ j).1.1 2)):=
      (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _=>(hM_deg (π j) (σ j)).1)
     have hsum_degV: ∑j:Fin s,degV (π j)=gradeNum D w t u L g k.1:=by
      rw[Equiv.sum_comp π degV, ←Equiv.sum_comp eqvSig.symm]
      simp only[degV,Equiv.apply_symm_apply]
      rw[Fintype.sum_sigma]
      simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
      exact Fin.sum_univ_eq_sum_range (fun q=>q*uCount w t u L g q k.1) (D+1)
     have hsum_degR:greedyFill (fun q=>cCount w t u L q k.1) D s ≤
       ∑j:Fin s,((σ j).1.1 0+(σ j).1.1 1+(σ j).1.1 2):=by
      apply greedyFill_le_inj D (fun r:GradeRows=>r.1.1 0+r.1.1 1+r.1.1 2)
      · intro r
        have hr:=(Finset.mem_product.mp (Finset.mem_filter.mp r.2).1).1
        exact(mem_triSupportFinset.mp hr).1
      · intro q hqD
        let proj:GradeRows→ℕ×ℕ:=fun r=>(r.1.1 1+r.1.1 2,r.1.1 2)
        have hcard_le:(Finset.univ.filter (fun r:GradeRows=>r.1.1 0+r.1.1 1+r.1.1 2=q)).card ≤
          (colsOf q).card:=by
         refine Finset.card_le_card_of_injOn proj ?_ ?_
         · intro r hr
           simp only[Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] at hr
           have hr2:=r.2
           simp only[GradeRows,Finset.mem_filter,Finset.mem_product,mem_triSupportFinset,
            TriSupport,Finset.mem_range] at hr2
           simp only[Finset.mem_coe,colsOf,Finset.mem_filter,Finset.mem_product,
            Finset.mem_range,proj]
           refine⟨⟨by omega,by omega⟩,by omega,by omega,by omega,by omega⟩
         · intro r1 hr1 r2 hr2 hproj
           simp only[Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] at hr1 hr2
           have h1:=(Finset.mem_filter.mp r1.2).2
           have h2:=(Finset.mem_filter.mp r2.2).2
           have hp1:=congrArg Prod.fst hproj
           have hp2:=congrArg Prod.snd hproj
           dsimp only[proj] at hp1 hp2
           apply Subtype.ext;apply Prod.ext
           · ext idx';fin_cases idx'
             · change r1.1.1 0=r2.1.1 0;omega
             · change r1.1.1 1=r2.1.1 1;omega
             · change r1.1.1 2=r2.1.1 2;omega
           · omega
        exact hcard_le
     have hsub_sum: ∑j:Fin s,(degV (π j)-((σ j).1.1 0+(σ j).1.1 1+(σ j).1.1 2)) +
       ∑j:Fin s,((σ j).1.1 0+(σ j).1.1 1+(σ j).1.1 2) =
       ∑j:Fin s,degV (π j):=by
      rw[←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _=>Nat.sub_add_cancel (hvalid j)
     unfold gradeG
     dsimp only[Matrix.of_apply,s] at hprod_le hsum_degV hsum_degR hsub_sum ⊢
     omega
   · push Not at hvalid
     obtain⟨j0,hj0⟩:=hvalid
     have h0: ∏j:Fin s,M (π j) (σ j)=0:=
      Finset.prod_eq_zero (Finset.mem_univ j0) ((hM_deg (π j0) (σ j0)).2 hj0)
     simp[h0]
  obtain⟨N,hNspan,hNli,hNdeg⟩:=poly_column_reduction M hnzM hdegM
  choose cN hcN using hNspan
  let ShiftIdx:=Σ idx:Fin s,Fin (B+1-colDeg (N idx))
  let m:=Fintype.card ShiftIdx
  let eqvM:Fin m ≃ ShiftIdx:=(Fintype.equivFinOfCardEq rfl).symm
  have hm_ge:(B+1)*s-gradeG D w t u L g k.1≤ m:=by
   have h1:=nat_sub_sum_ge B (fun idx:Fin s=>colDeg (N idx))
   rw[mul_comm s (B+1)] at h1
   have hcard:m= ∑idx:Fin s,(B+1-colDeg (N idx)):=by
    simp[m,ShiftIdx,Fintype.card_sigma]
   omega
  let polyEntryOf (x:ShiftIdx) (e:Fin 3 →₀ ℕ) (aX:ℕ):Polynomial F:=
   if h:(e,aX)∈GradeRows then Polynomial.X^(x.2:ℕ)*N x.1 ⟨(e,aX),h⟩ else 0
  have hpoly_deg (x:ShiftIdx) (e:Fin 3 →₀ ℕ) (aX:ℕ):(polyEntryOf x e aX).natDegree≤B:=by
   dsimp only[polyEntryOf]
   split_ifs with h
   · have h1:=Polynomial.natDegree_mul_le (p:=Polynomial.X^(x.2:ℕ)) (q:=N x.1 ⟨(e,aX),h⟩)
     have h2:=Polynomial.natDegree_X_pow_le (R:=F) (x.2:ℕ)
     have h3:=natDegree_le_colDeg (N x.1) ⟨(e,aX),h⟩
     have h4:(x.2:ℕ)<B+1-colDeg (N x.1):=x.2.2
     omega
   · simp
  let toSrc (x:ShiftIdx):TrueSource2 F:=
   ∑r∈GradeRows,
    MvPolynomial.monomial r.1 (Polynomial.monomial r.2
     (embedUnivarSeed i (mobiusHomog B a b c' (polyEntryOf x r.1 r.2))))
  have htoSrc_coeff (x:ShiftIdx) (e:Fin 3 →₀ ℕ) (aX:ℕ):
    ((toSrc x).coeff e).coeff aX=embedUnivarSeed i (mobiusHomog B a b c' (polyEntryOf x e aX)):=by
   dsimp only[toSrc]
   rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
   by_cases h:(e,aX)∈GradeRows
   · rw[Finset.sum_eq_single (e,aX)]
     · simp
     · intro r _ hrne
       by_cases h1:r.1=e
       · have h2:r.2≠aX:=fun h2=>hrne (Prod.ext h1 h2)
         simp[MvPolynomial.coeff_monomial,h1,Polynomial.coeff_monomial,h2]
       · simp[MvPolynomial.coeff_monomial,h1]
     · intro h';exact(h' h).elim
   · rw[Finset.sum_eq_zero]
     · simp[polyEntryOf,h,mobiusHomog,embedUnivarSeed]
     · intro r hr
       have hrne:r≠(e,aX):=fun heq=>h (heq ▸ hr)
       by_cases h1:r.1=e
       · have h2:r.2≠aX:=fun h2=>hrne (Prod.ext h1 h2)
         simp[MvPolynomial.coeff_monomial,h1,Polynomial.coeff_monomial,h2]
       · simp[MvPolynomial.coeff_monomial,h1]
  have htoSrc_slice (x:ShiftIdx):toSrc x∈SingleSeedSlice F i B L D w t u:=by
   intro e aX sv hnz
   change (((toSrc x).coeff e).coeff aX).coeff sv≠0 at hnz
   rw[htoSrc_coeff,embedUnivarSeed_coeff] at hnz
   split_ifs at hnz with ho
   · have hmem:(e,aX)∈GradeRows:=by
      by_contra hnot
      simp[polyEntryOf,hnot,mobiusHomog] at hnz
     have hdeg_mob:=mobiusHomog_natDegree_le B a b c' (polyEntryOf x e aX)
     have hsv:sv i≤B:=by
      by_contra hgt;push Not at hgt
      exact hnz (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_mob hgt))
     have hgr:=Finset.mem_filter.mp hmem
     have hp:=Finset.mem_product.mp hgr.1
     exact⟨mem_triSupportFinset.mp hp.1,Finset.mem_range.mp hp.2,hsv,ho⟩
   · exact(hnz rfl).elim
  have htoSrc_ker (x:ShiftIdx):
    (⟨toSrc x,htoSrc_slice x⟩:SingleSeedSlice F i B L D w t u)∈SimplePoleKer F i B L D w t u g a b c':=by
   apply mobius_centered_mem_ker i B L D g a b c' hb V
    (fun idx e he=>by
     obtain⟨aX,haX⟩:∃aX,((V idx).coeff e).coeff aX≠0:=by
      by_contra! hall;apply MvPolynomial.mem_support_iff.mp he
      apply Polynomial.ext;intro aX;simpa using hall aX
     have hs:=hV_supp idx e aX haX
     have hD:=(eqvSig idx).1.2;dsimp only[degV] at hs;omega)
    (fun idx r hr=>hvblk_ker (eqvSig idx).1 (eqvSig idx).2 r hr)
    (fun idx=>Polynomial.X^(x.2:ℕ)*cN x.1 idx)
    (polyEntryOf x)
    (hpoly_deg x)
    (toSrc x)
    (htoSrc_coeff x)
   intro R _ _ u0 y z v base hbase
   have hsum_GR:
     ∑e∈(toSrc x).support, ∑aX∈((toSrc x).coeff e).support,
      Polynomial.aeval u0 (polyEntryOf x e aX)*base (Polynomial.monomial aX 1)*y^e 0*z^e 1*v^e 2 =
     ∑r∈GradeRows,
      Polynomial.aeval u0 (polyEntryOf x r.1 r.2)*base (Polynomial.monomial r.2 1)*y^r.1 0*z^r.1 1*v^r.1 2:=by
    let S_sup:=(toSrc x).support.biUnion fun e=>((toSrc x).coeff e).support.image fun aX=>(e,aX)
    have hsub:S_sup⊆GradeRows:=by
     intro r hr
     simp only[S_sup,Finset.mem_biUnion,Finset.mem_image] at hr
     obtain⟨e,_,aX,haX,rfl⟩:=hr
     by_contra hnot
     apply Polynomial.mem_support_iff.mp haX
     rw[htoSrc_coeff];simp[polyEntryOf,hnot,mobiusHomog,embedUnivarSeed]
    have hL: ∑e∈(toSrc x).support, ∑aX∈((toSrc x).coeff e).support,
      Polynomial.aeval u0 (polyEntryOf x e aX)*base (Polynomial.monomial aX 1)*y^e 0*z^e 1*v^e 2 =
      ∑r∈S_sup,
       Polynomial.aeval u0 (polyEntryOf x r.1 r.2)*base (Polynomial.monomial r.2 1)*y^r.1 0*z^r.1 1*v^r.1 2:=by
     unfold S_sup
     rw[Finset.sum_biUnion]
     · apply Finset.sum_congr rfl;intro e _
       rw[Finset.sum_image]
       intro a1 _ a2 _ h;exact congrArg Prod.snd h
     · intro e1 _ e2 _ hne
       change Disjoint _ _;rw[Finset.disjoint_left]
       intro r h1 h2;simp only[Finset.mem_image] at h1 h2
       obtain⟨_,_,rfl⟩:=h1;obtain⟨_,_,heq⟩:=h2
       exact hne (congrArg Prod.fst heq).symm
    rw[hL]
    refine Finset.sum_subset hsub fun r hr hnot=> ?_
    have h0:((toSrc x).coeff r.1).coeff r.2=0:=by
     by_contra hnz
     apply hnot
     simp only[S_sup,Finset.mem_biUnion,Finset.mem_image]
     exact⟨r.1,MvPolynomial.mem_support_iff.mpr fun h=>hnz (by simp[h]),
      r.2,Polynomial.mem_support_iff.mpr hnz,rfl⟩
    rw[htoSrc_coeff] at h0
    have hp0:polyEntryOf x r.1 r.2=0:=by
     have hmob0:mobiusHomog B a b c' (polyEntryOf x r.1 r.2)=mobiusHomog B a b c' 0:=by
      apply embedUnivarSeed_injective i
      rw[h0];simp[mobiusHomog,embedUnivarSeed]
     exact mobiusHomog_injective B ha0 hb c' (hpoly_deg x r.1 r.2) (by simp) hmob0
    rw[hp0,map_zero,zero_mul,zero_mul,zero_mul,zero_mul]
   rw[hsum_GR]
   have hterm (r:(Fin 3 →₀ ℕ)×ℕ) (hr:r∈GradeRows):
     Polynomial.aeval u0 (polyEntryOf x r.1 r.2)*base (Polynomial.monomial r.2 1)*y^r.1 0*z^r.1 1*v^r.1 2 =
     ∑idx:Fin s,
      Polynomial.aeval u0 (Polynomial.X^(x.2:ℕ)*cN x.1 idx) *
       (Polynomial.aeval u0 (translateYNegCoeff (V idx) r.1 r.2) *
        base (Polynomial.monomial r.2 1)*y^r.1 0*z^r.1 1*v^r.1 2):=by
    simp only[polyEntryOf,dif_pos hr,hcN x.1 ⟨r,hr⟩,Finset.mul_sum,map_sum,
     map_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro idx _;ring
   rw[Finset.sum_congr rfl hterm,Finset.sum_comm]
   apply Finset.sum_congr rfl;intro idx _
   rw[←Finset.mul_sum]
   congr 1
   apply translateYNegCoeff_eval_identity (V idx) GradeRows _ u0 y z v base hbase
   intro d hd aX haX m hm
   have hs:=hV_supp idx d aX (Polynomial.mem_support_iff.mp haX)
   simp only[GradeRows,Finset.mem_filter,Finset.mem_product,mem_triSupportFinset,
    TriSupport,Finset.mem_range,jetMon3_zero,jetMon3_one,jetMon3_two]
   have hdTri:=hs.1;unfold TriSupport at hdTri
   exact⟨⟨⟨by omega,hdTri.2.1,hdTri.2.2.1,hdTri.2.2.2⟩,hs.2.2.1⟩,hs.2.2.2⟩
  let vecs:Fin m→ SimplePoleKer F i B L D w t u g a b c':=fun t_idx=>
   ⟨⟨toSrc (eqvM t_idx),htoSrc_slice (eqvM t_idx)⟩,htoSrc_ker (eqvM t_idx)⟩
  refine⟨m,vecs,hm_ge, ?_, ?_⟩
  ·
   have hli_shift:=reduced_shifts_linearIndependent (B:=B) N hNli
   rw[linearIndependent_simplePoleKer_iff]
   intro cf hc' t_idx
   have hrel: ∑x:ShiftIdx,cf (eqvM.symm x)•(fun r:GradeRows=>Polynomial.X^(x.2:ℕ)*N x.1 r)=0:=by
    funext r
    simp only[Finset.sum_apply,Pi.smul_apply,Pi.zero_apply]
    have hdeg_sum:(∑x:ShiftIdx,cf (eqvM.symm x)•(Polynomial.X^(x.2:ℕ)*N x.1 r)).natDegree≤B:=by
     refine(Polynomial.natDegree_sum_le _ _).trans ?_
     rw[Finset.fold_max_le]
     refine⟨Nat.zero_le _,fun x _=> ?_⟩
     dsimp only[Function.comp_apply]
     have h1:=Polynomial.natDegree_smul_le (cf (eqvM.symm x)) (Polynomial.X^(x.2:ℕ)*N x.1 r)
     have h2:=hpoly_deg x r.1.1 r.1.2
     simp only[polyEntryOf,dif_pos r.2] at h2
     exact h1.trans h2
    apply mobiusHomog_injective B ha0 hb c' hdeg_sum (by simp)
    apply embedUnivarSeed_injective i
    have hval:=congrArg (fun P:SimplePoleKer F i B L D w t u g a b c'=>
     ((P.1.1.coeff r.1.1).coeff r.1.2)) hc'
    simp only[Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_zero,MvPolynomial.coeff_sum,
     MvPolynomial.coeff_smul,Polynomial.finsetSum_coeff,Polynomial.coeff_smul] at hval
    rw[show((0:TrueSource2 F).coeff r.1.1).coeff r.1.2=0 from by simp] at hval
    have hmob_sum:mobiusHomog B a b c' (∑x:ShiftIdx,cf (eqvM.symm x)•(Polynomial.X^(x.2:ℕ)*N x.1 r)) =
      ∑x:ShiftIdx,cf (eqvM.symm x)•mobiusHomog B a b c' (polyEntryOf x r.1.1 r.1.2):=by
     have hadd:∀s0:Finset ShiftIdx,
       mobiusHomog B a b c' (∑x∈s0,cf (eqvM.symm x)•(Polynomial.X^(x.2:ℕ)*N x.1 r)) =
        ∑x∈s0,cf (eqvM.symm x)•mobiusHomog B a b c' (Polynomial.X^(x.2:ℕ)*N x.1 r):=by
      intro s0;induction s0 using Finset.induction_on with
      | empty=>simp[mobiusHomog]
      | insert x s0 hx ih=>
       rw[Finset.sum_insert hx,mobiusHomog_add,mobiusHomog_smul,ih,Finset.sum_insert hx]
     rw[hadd]
     apply Finset.sum_congr rfl;intro x _;simp[polyEntryOf,dif_pos r.2]
    rw[hmob_sum,show mobiusHomog B a b c' 0=0 from by simp[mobiusHomog],
     show embedUnivarSeed i (0:Polynomial F)=0 from by simp[embedUnivarSeed],
     show embedUnivarSeed i (∑x:ShiftIdx,cf (eqvM.symm x)•mobiusHomog B a b c' (polyEntryOf x r.1.1 r.1.2)) =
      ∑x:ShiftIdx,cf (eqvM.symm x)•embedUnivarSeed i (mobiusHomog B a b c' (polyEntryOf x r.1.1 r.1.2)) from by
      simp only[embedUnivarSeed,map_sum,map_smul]]
    rw[←hval, ←Equiv.sum_comp eqvM.symm]
    apply Finset.sum_congr rfl;intro x _
    congr 1
    change embedUnivarSeed i (mobiusHomog B a b c' (polyEntryOf x r.1.1 r.1.2)) =
     ((toSrc (eqvM (eqvM.symm x))).coeff r.1.1).coeff r.1.2
    rw[Equiv.apply_symm_apply,htoSrc_coeff]
   have h0:=Fintype.linearIndependent_iff.mp hli_shift _ hrel (eqvM t_idx)
   rw[Equiv.symm_apply_apply] at h0
   exact h0
  · intro t_idx e aX sv hnz
    change (((toSrc (eqvM t_idx)).coeff e).coeff aX).coeff sv≠0 at hnz
    rw[htoSrc_coeff] at hnz
    have hmem:(e,aX)∈GradeRows:=by
     by_contra hnot;simp[polyEntryOf,hnot,mobiusHomog,embedUnivarSeed] at hnz
    exact(Finset.mem_filter.mp hmem).2
set_option maxSynthPendingDepth 16 in
theorem simple_pole_kernel_finrank_ge(F:Type)[Field F](i:Fin 2)
  (B L D w t u g:ℕ)(a b c':F)(hb:b≠0):
  (B+1)*pluckerU D w t u L g-pluckerG D w t u L g ≤
   Module.finrank F (SimplePoleKer F i B L D w t u g a b c'):=by
 classical
 choose mG vecsG hmG hliG hsuppG using fun k:Fin (w+L)=>
  simple_pole_grade_kernel_ge F i B L D w t u g a b c' hb k
 let AllIdx:=Σ k:Fin (w+L),Fin (mG k)
 let allVecs:AllIdx→ SimplePoleKer F i B L D w t u g a b c':=fun p=>vecsG p.1 p.2
 let toAmb:SimplePoleKer F i B L D w t u g a b c' →ₗ[F] TrueSource2 F:=
  (SingleSeedSlice F i B L D w t u).subtype.comp (SimplePoleKer F i B L D w t u g a b c').subtype
 have hli_amb:LinearIndependent F (toAmb ∘ allVecs):=by
  rw[Fintype.linearIndependent_iff]
  intro c hc p
  have hk0: ∑j:Fin (mG p.1),c ⟨p.1,j⟩•toAmb (vecsG p.1 j)=0:=by
   apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro aX;apply MvPolynomial.ext;intro sv
   rw[show(((∑j:Fin (mG p.1),c ⟨p.1,j⟩•toAmb (vecsG p.1 j)).coeff e).coeff aX).coeff sv =
     ∑j:Fin (mG p.1),c ⟨p.1,j⟩*sourceCoeff2 (vecsG p.1 j).1.1 e aX sv from by
    simp only[toAmb,LinearMap.comp_apply,Submodule.coe_subtype,sourceCoeff2,MvPolynomial.coeff_sum,
     MvPolynomial.coeff_smul,Polynomial.finsetSum_coeff,Polynomial.coeff_smul,smul_eq_mul]]
   rw[show(((0:TrueSource2 F).coeff e).coeff aX).coeff sv=0 from by simp]
   by_cases hgr:aX+w=p.1.1+(e 1+2*e 2)
   · have hval:=congrArg (fun P:TrueSource2 F=>sourceCoeff2 P e aX sv) hc
     rw[show sourceCoeff2 (∑q:AllIdx,c q•(toAmb ∘ allVecs) q) e aX sv =
       ∑q:AllIdx,c q*sourceCoeff2 (vecsG q.1 q.2).1.1 e aX sv from by
      simp only[sourceCoeff2,Function.comp_apply,toAmb,LinearMap.comp_apply,
       Submodule.coe_subtype,allVecs,MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,
       Polynomial.finsetSum_coeff,Polynomial.coeff_smul,smul_eq_mul]] at hval
     rw[show sourceCoeff2 (0:TrueSource2 F) e aX sv=0 from by simp[sourceCoeff2]] at hval
     rw[Fintype.sum_sigma] at hval
     rw[Finset.sum_eq_single p.1] at hval
     · exact hval
     · intro k' _ hkne
       apply Finset.sum_eq_zero;intro j _
       have h0:sourceCoeff2 (vecsG k' j).1.1 e aX sv=0:=by
        by_contra hnz
        exact hkne (Fin.ext (by have:=hsuppG k' j e aX sv hnz;omega))
       rw[h0,mul_zero]
     · intro h';exact(h' (Finset.mem_univ _)).elim
   · apply Finset.sum_eq_zero;intro j _
     have h0:sourceCoeff2 (vecsG p.1 j).1.1 e aX sv=0:=by
      by_contra hnz;exact hgr (hsuppG p.1 j e aX sv hnz)
     rw[h0,mul_zero]
  have hker_toAmb:LinearMap.ker toAmb= ⊥ := by
   rw[LinearMap.ker_eq_bot]
   intro x y h;exact Subtype.ext (Subtype.ext h)
  have hliG_amb:LinearIndependent F (fun j=>toAmb (vecsG p.1 j)):=
   (hliG p.1).map' toAmb hker_toAmb
  exact Fintype.linearIndependent_iff.mp hliG_amb (fun j=>c ⟨p.1,j⟩) hk0 p.2
 have hli_all:LinearIndependent F allVecs:=hli_amb.of_comp toAmb
 haveI:Module.Finite F (SingleSeedSlice F i B L D w t u):=
  finite_singleSeedSlice F i B L D w t u
 haveI:IsNoetherian F (SingleSeedSlice F i B L D w t u):=
  isNoetherian_of_isNoetherianRing_of_finite F _
 haveI:Module.Finite F (SimplePoleKer F i B L D w t u g a b c'):=
  Module.Finite.of_injective (SimplePoleKer F i B L D w t u g a b c').subtype Subtype.val_injective
 have hcard_le:Fintype.card AllIdx≤Module.finrank F (SimplePoleKer F i B L D w t u g a b c'):=
  hli_all.fintype_card_le_finrank
 have hsum_ge:(B+1)*pluckerU D w t u L g-pluckerG D w t u L g≤Fintype.card AllIdx:=by
  rw[Fintype.card_sigma]
  simp only[Fintype.card_fin]
  have h1: ∑k:Fin (w+L),((B+1)*gradeU D w t u L g k.1-gradeG D w t u L g k.1) ≤
    ∑k:Fin (w+L),mG k:=
   Finset.sum_le_sum fun k _=>hmG k
  have h2: ∑k:Fin (w+L),((B+1)*gradeU D w t u L g k.1) ≤
    (∑k:Fin (w+L),((B+1)*gradeU D w t u L g k.1-gradeG D w t u L g k.1)) +
    ∑k:Fin (w+L),gradeG D w t u L g k.1:=by
   rw[←Finset.sum_add_distrib]
   exact Finset.sum_le_sum fun k _=>by omega
  have hU: ∑k:Fin (w+L),((B+1)*gradeU D w t u L g k.1)=(B+1)*pluckerU D w t u L g:=by
   rw[←Finset.mul_sum,Fin.sum_univ_eq_sum_range];rfl
  have hG: ∑k:Fin (w+L),gradeG D w t u L g k.1=pluckerG D w t u L g:=by
   rw[Fin.sum_univ_eq_sum_range];rfl
  omega
 exact hsum_ge.trans hcard_le
end SimplePoleKerSec
end
end Koala7000.Plucker
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace Koala7000.Plucker
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Polynomial MvPolynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open K1_14_1_7 (Parameter GenericField Seed SeedFrac Exponent specialPoint genericPoint liftAt residue)
open K1_14_1_7_3 (BlockLift blockLift movingBlock movingBlock_spec movingBlock_degree generic_injective constGeneric genericBlock deriv_eval_ne_zero constant_eval_ne_zero generic_den generic_centre other_invol sum_other specialSeed seedEmbed seedEmbed_ne_zero)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 nai6 seedCoeff_coeff_eq nau1 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open scoped Polynomial BigOperators
def singleLift{h:ℕ}{D:PoleData h}(i:Fin 2)(Crt:CRTLift D):Polynomial SeedField:=
 (seedInField i (Crt.denominator i))⁻¹•(Crt.numerator i).map (seedInField i)
def singleBlockPoleSpace{h:ℕ}{D:PoleData h}(Crt:CRTLift D)
  (i:Fin 2)(Lpole g:ℕ):Submodule L Source2 where
 carrier:={P | ∀r≤g,
  (MvPolynomial.C (((D.block i).map (algebraMap L SeedField))^Lpole):RawSource2) ∣
   forward2Gen (D.block i) (singleLift i Crt) (sourceHasse2 i r P)}
 zero_mem':=fun r _=>by simp
 add_mem':=fun {P Q} hP hQ r hr=>by
  rw[map_add,map_add];exact dvd_add (hP r hr) (hQ r hr)
 smul_mem':=fun c {P} hP r hr=>by
  rw[map_smul,map_smul,Algebra.smul_def];exact dvd_mul_of_dvd_right (hP r hr) _
lemma sourceHasse2_eq_gen(i:Fin 2)(r:ℕ)(P:Source2):
  sourceHasse2 i r P=sourceHasse2Gen i r P:=by
 apply MvPolynomial.ext;intro e
 apply Polynomial.ext;intro a
 rw[coeff_sourceHasse2Gen]
 apply MvPolynomial.ext;intro u
 exact nai6 i r P e a u
lemma sourceHasse2_comm(i j:Fin 2)(r1 r2:ℕ)(P:Source2):
  sourceHasse2 i r1 (sourceHasse2 j r2 P)=sourceHasse2 j r2 (sourceHasse2 i r1 P):=by
 apply MvPolynomial.ext;intro e
 apply Polynomial.ext;intro a
 apply MvPolynomial.ext;intro u
 change coeffAt2 (sourceHasse2 i r1 (sourceHasse2 j r2 P)) e a u =
  coeffAt2 (sourceHasse2 j r2 (sourceHasse2 i r1 P)) e a u
 rw[nai6,nai6,seedCoeff_coeff_eq,seedCoeff_coeff_eq]
 change ((u i+r1).choose r1:L) *
   coeffAt2 (sourceHasse2 j r2 P) e a (u+Finsupp.single i r1) =
  ((u j+r2).choose r2:L) *
   coeffAt2 (sourceHasse2 i r1 P) e a (u+Finsupp.single j r2)
 rw[nai6,nai6,seedCoeff_coeff_eq,seedCoeff_coeff_eq]
 have hadd:u+Finsupp.single i r1+Finsupp.single j r2 =
   u+Finsupp.single j r2+Finsupp.single i r1:=by abel
 rw[hadd]
 by_cases hij:i=j
 · subst hij
   have h1:(u+Finsupp.single i r1) i=u i+r1:=by simp
   have h2:(u+Finsupp.single i r2) i=u i+r2:=by simp
   rw[h1,h2]
   have hbin:(u i+r1).choose r1*(u i+r1+r2).choose r2 =
     (u i+r2).choose r2*(u i+r2+r1).choose r1:=by
    have ha:=Nat.choose_mul (n:=u i+r1+r2) (k:=r1+r2) (s:=r1) (by omega)
    have hb:=Nat.choose_mul (n:=u i+r1+r2) (k:=r1+r2) (s:=r2) (by omega)
    have hc:(r1+r2).choose r1=(r1+r2).choose r2:=by
     rw[Nat.choose_symm_add]
    have h1':u i+r1+r2-r1=u i+r2:=by omega
    have h2':u i+r1+r2-r2=u i+r1:=by omega
    have h3':r1+r2-r1=r2:=by omega
    have h4':r1+r2-r2=r1:=by omega
    rw[h1',h3'] at ha
    rw[h2',h4', ←hc] at hb
    have hsame:(u i+r1+r2).choose r1*(u i+r2).choose r2 =
      (u i+r1+r2).choose r2*(u i+r1).choose r1:=ha.symm.trans hb
    have heq:u i+r2+r1=u i+r1+r2:=by omega
    rw[heq];linarith
   have hcast:(((u i+r1).choose r1*(u i+r1+r2).choose r2:ℕ):L) =
     (((u i+r2).choose r2*(u i+r2+r1).choose r1:ℕ):L):=congrArg Nat.cast hbin
   push_cast at hcast
   set cval:L:=((P.coeff e).coeff a).coeff (u+Finsupp.single i r2+Finsupp.single i r1)
   calc ((u i+r1).choose r1:L)*(((u i+r1+r2).choose r2:L)*cval)
     = (((u i+r1).choose r1:L)*((u i+r1+r2).choose r2:L))*cval:=by ring
    _=(((u i+r2).choose r2:L)*((u i+r2+r1).choose r1:L))*cval:=by rw[hcast]
    _=((u i+r2).choose r2:L)*(((u i+r2+r1).choose r1:L)*cval):=by ring
 · have h1:(u+Finsupp.single i r1) j=u j:=by
    simp[Finsupp.single_eq_of_ne (Ne.symm hij)]
   have h2:(u+Finsupp.single j r2) i=u i:=by
    simp[Finsupp.single_eq_of_ne hij]
   rw[h1,h2];ring
lemma nqD3(word:I→ L)(S:ℕ)(i:Fin 2)(r:ℕ)
  {P:Source2}(hP:P∈physical2 word S):
  sourceHasse2 i r P∈physical2 word S:=by
 intro k e a u hlt
 rw[nau1,nai6,seedCoeff_coeff_eq]
 have h0:coeffAt2 (atPhysical2 (nodeL k) (word k) P) e a (u+Finsupp.single i r)=0:=
  hP k e a (u+Finsupp.single i r) hlt
 change ((u i+r).choose r:L)*coeffAt2 (atPhysical2 (nodeL k) (word k) P) e a (u+Finsupp.single i r)=0
 rw[h0,mul_zero]
def seedOtherSlice(i:Fin 2)(m:ℕ):SeedPoly →ₗ[L] SeedPoly where
 toFun q:= ∑u∈q.support.filter (fun u=>u (otherBlock i)=m),
  MvPolynomial.monomial (u-Finsupp.single (otherBlock i) m) (q.coeff u)
 map_add' q1 q2:=by
  classical
  apply MvPolynomial.ext;intro s
  have hraw (q:SeedPoly):
    (∑u∈q.support.filter (fun u=>u (otherBlock i)=m),
     MvPolynomial.monomial (u-Finsupp.single (otherBlock i) m) (q.coeff u)).coeff s =
    if s (otherBlock i)=0 then q.coeff (s+Finsupp.single (otherBlock i) m) else 0:=by
   rw[MvPolynomial.coeff_sum]
   simp_rw [MvPolynomial.coeff_monomial]
   split_ifs with hs0
   · set u0:=s+Finsupp.single (otherBlock i) m
     have hu0_sub:u0-Finsupp.single (otherBlock i) m=s:=by
      ext j;simp only[u0,Finsupp.tsub_apply,Finsupp.add_apply,Finsupp.single_apply]
      split_ifs<;>omega
     have hu0_oth:u0 (otherBlock i)=m:=by simp[u0,hs0]
     by_cases hmem:u0∈q.support
     · rw[Finset.sum_eq_single u0]
       · rw[if_pos hu0_sub]
       · intro u hu hne
         have hu_oth:=(Finset.mem_filter.mp hu).2
         rw[if_neg];intro heq;apply hne
         ext j;have hj:=congrArg (fun f:Fin 2 →₀ ℕ=>f j) heq
         simp only[Finsupp.tsub_apply,Finsupp.single_apply] at hj
         simp only[u0,Finsupp.add_apply,Finsupp.single_apply]
         split_ifs at hj ⊢ with hji
         · subst hji;omega
         · omega
       · intro hnot;exact(hnot (Finset.mem_filter.mpr ⟨hmem,hu0_oth⟩)).elim
     · rw[Finset.sum_eq_zero,MvPolynomial.notMem_support_iff.mp hmem]
       intro u hu
       have hu_oth:=(Finset.mem_filter.mp hu).2
       rw[if_neg];intro heq
       apply hmem
       have hueq:u=u0:=by
        ext j;have hj:=congrArg (fun f:Fin 2 →₀ ℕ=>f j) heq
        simp only[Finsupp.tsub_apply,Finsupp.single_apply] at hj
        simp only[u0,Finsupp.add_apply,Finsupp.single_apply]
        split_ifs at hj ⊢ with hji
        · subst hji;omega
        · omega
       rw[←hueq];exact(Finset.mem_filter.mp hu).1
   · apply Finset.sum_eq_zero;intro u hu
     have hu_oth:=(Finset.mem_filter.mp hu).2
     rw[if_neg];intro heq
     have hj:=congrArg (fun f:Fin 2 →₀ ℕ=>f (otherBlock i)) heq
     simp[hu_oth] at hj;exact hs0 hj.symm
  rw[MvPolynomial.coeff_add,hraw,hraw,hraw,MvPolynomial.coeff_add]
  split_ifs<;>simp
 map_smul' c q:=by
  classical
  apply MvPolynomial.ext;intro s
  have hraw (q0:SeedPoly):
    (∑u∈q0.support.filter (fun u=>u (otherBlock i)=m),
     MvPolynomial.monomial (u-Finsupp.single (otherBlock i) m) (q0.coeff u)).coeff s =
    if s (otherBlock i)=0 then q0.coeff (s+Finsupp.single (otherBlock i) m) else 0:=by
   rw[MvPolynomial.coeff_sum]
   simp_rw [MvPolynomial.coeff_monomial]
   split_ifs with hs0
   · set u0:=s+Finsupp.single (otherBlock i) m
     have hu0_sub:u0-Finsupp.single (otherBlock i) m=s:=by
      ext j;simp only[u0,Finsupp.tsub_apply,Finsupp.add_apply,Finsupp.single_apply]
      split_ifs<;>omega
     have hu0_oth:u0 (otherBlock i)=m:=by simp[u0,hs0]
     by_cases hmem:u0∈q0.support
     · rw[Finset.sum_eq_single u0]
       · rw[if_pos hu0_sub]
       · intro u hu hne
         have hu_oth:=(Finset.mem_filter.mp hu).2
         rw[if_neg];intro heq;apply hne
         ext j;have hj:=congrArg (fun f:Fin 2 →₀ ℕ=>f j) heq
         simp only[Finsupp.tsub_apply,Finsupp.single_apply] at hj
         simp only[u0,Finsupp.add_apply,Finsupp.single_apply]
         split_ifs at hj ⊢ with hji
         · subst hji;omega
         · omega
       · intro hnot;exact(hnot (Finset.mem_filter.mpr ⟨hmem,hu0_oth⟩)).elim
     · rw[Finset.sum_eq_zero,MvPolynomial.notMem_support_iff.mp hmem]
       intro u hu
       have hu_oth:=(Finset.mem_filter.mp hu).2
       rw[if_neg];intro heq
       apply hmem
       have hueq:u=u0:=by
        ext j;have hj:=congrArg (fun f:Fin 2 →₀ ℕ=>f j) heq
        simp only[Finsupp.tsub_apply,Finsupp.single_apply] at hj
        simp only[u0,Finsupp.add_apply,Finsupp.single_apply]
        split_ifs at hj ⊢ with hji
        · subst hji;omega
        · omega
       rw[←hueq];exact(Finset.mem_filter.mp hu).1
   · apply Finset.sum_eq_zero;intro u hu
     have hu_oth:=(Finset.mem_filter.mp hu).2
     rw[if_neg];intro heq
     have hj:=congrArg (fun f:Fin 2 →₀ ℕ=>f (otherBlock i)) heq
     simp[hu_oth] at hj;exact hs0 hj.symm
  change (∑u∈(c•q).support.filter (fun u=>u (otherBlock i)=m),
    MvPolynomial.monomial (u-Finsupp.single (otherBlock i) m) ((c•q).coeff u)).coeff s =
   (c • ∑u∈q.support.filter (fun u=>u (otherBlock i)=m),
    MvPolynomial.monomial (u-Finsupp.single (otherBlock i) m) (q.coeff u)).coeff s
  rw[MvPolynomial.coeff_smul,hraw,hraw,MvPolynomial.coeff_smul,smul_eq_mul,smul_eq_mul]
  split_ifs<;>ring
lemma coeff_seedOtherSlice(i:Fin 2)(m:ℕ)(q:SeedPoly)(s:Exponent):
  (seedOtherSlice i m q).coeff s =
   if s (otherBlock i)=0 then q.coeff (s+Finsupp.single (otherBlock i) m) else 0:=by
 classical
 change (∑u∈q.support.filter (fun u=>u (otherBlock i)=m),
  MvPolynomial.monomial (u-Finsupp.single (otherBlock i) m) (q.coeff u)).coeff s=_
 rw[MvPolynomial.coeff_sum]
 simp_rw [MvPolynomial.coeff_monomial]
 split_ifs with hs0
 · set u0:=s+Finsupp.single (otherBlock i) m
   have hu0_sub:u0-Finsupp.single (otherBlock i) m=s:=by
    ext j;simp only[u0,Finsupp.tsub_apply,Finsupp.add_apply,Finsupp.single_apply]
    split_ifs<;>omega
   have hu0_oth:u0 (otherBlock i)=m:=by simp[u0,hs0]
   by_cases hmem:u0∈q.support
   · rw[Finset.sum_eq_single u0]
     · rw[if_pos hu0_sub]
     · intro u hu hne
       have hu_oth:=(Finset.mem_filter.mp hu).2
       rw[if_neg];intro heq;apply hne
       ext j;have hj:=congrArg (fun f:Fin 2 →₀ ℕ=>f j) heq
       simp only[Finsupp.tsub_apply,Finsupp.single_apply] at hj
       simp only[u0,Finsupp.add_apply,Finsupp.single_apply]
       split_ifs at hj ⊢ with hji
       · subst hji;omega
       · omega
     · intro hnot;exact(hnot (Finset.mem_filter.mpr ⟨hmem,hu0_oth⟩)).elim
   · rw[Finset.sum_eq_zero,MvPolynomial.notMem_support_iff.mp hmem]
     intro u hu
     have hu_oth:=(Finset.mem_filter.mp hu).2
     rw[if_neg];intro heq
     apply hmem
     have hueq:u=u0:=by
      ext j;have hj:=congrArg (fun f:Fin 2 →₀ ℕ=>f j) heq
      simp only[Finsupp.tsub_apply,Finsupp.single_apply] at hj
      simp only[u0,Finsupp.add_apply,Finsupp.single_apply]
      split_ifs at hj ⊢ with hji
      · subst hji;omega
      · omega
     rw[←hueq];exact(Finset.mem_filter.mp hu).1
 · apply Finset.sum_eq_zero;intro u hu
   have hu_oth:=(Finset.mem_filter.mp hu).2
   rw[if_neg];intro heq
   have hj:=congrArg (fun f:Fin 2 →₀ ℕ=>f (otherBlock i)) heq
   simp[hu_oth] at hj;exact hs0 hj.symm
def otherSlice(i:Fin 2)(m:ℕ):Source2 →ₗ[L] Source2:=
 Koala6971.Order2.mapSource2Coeff (Koala6971.Order2.mapPolyCoeff (seedOtherSlice i m))
lemma coeffAt2_otherSlice(i:Fin 2)(m:ℕ)(P:Source2)(e:Fin 3 →₀ ℕ)(a:ℕ)(s:Exponent):
  coeffAt2 (otherSlice i m P) e a s =
   if s (otherBlock i)=0 then coeffAt2 P e a (s+Finsupp.single (otherBlock i) m) else 0:=by
 simp only[coeffAt2,otherSlice,Koala6971.Order2.coeff_mapSource2Coeff,
  Koala6971.Order2.coeff_mapPolyCoeff,coeff_seedOtherSlice]
lemma otherSlice_sourceHasse2_other(i:Fin 2)(r m:ℕ)(P:Source2):
  otherSlice i m (sourceHasse2 (otherBlock i) r P) =
   ((m+r).choose r:L)•otherSlice i (m+r) P:=by
 apply MvPolynomial.ext;intro e
 apply Polynomial.ext;intro a
 apply MvPolynomial.ext;intro s
 change coeffAt2 (otherSlice i m (sourceHasse2 (otherBlock i) r P)) e a s =
  coeffAt2 (((m+r).choose r:L)•otherSlice i (m+r) P) e a s
 rw[Koala6971.Order2.coeffAt2_smul,coeffAt2_otherSlice,coeffAt2_otherSlice]
 split_ifs with hs0
 · rw[nai6,seedCoeff_coeff_eq]
   have h1:(s+Finsupp.single (otherBlock i) m) (otherBlock i)=m:=by simp[hs0]
   have h2:s+Finsupp.single (otherBlock i) m+Finsupp.single (otherBlock i) r =
     s+Finsupp.single (otherBlock i) (m+r):=by
    rw[add_assoc, ←Finsupp.single_add]
   rw[h1,h2];rfl
 · rw[mul_zero]
lemma source_eq_sum_otherSlice(i:Fin 2)(N:ℕ)(P:Source2)
  (hN:∀e a s,coeffAt2 P e a s≠0→s (otherBlock i)≤N):
  P= ∑m∈Finset.range (N+1),
   otherSlice i m P*MvPolynomial.C (Polynomial.C (MvPolynomial.X (otherBlock i)^m)):=by
 apply MvPolynomial.ext;intro e
 apply Polynomial.ext;intro a
 apply MvPolynomial.ext;intro s
 change coeffAt2 P e a s =
  (((∑m∈Finset.range (N+1),
   otherSlice i m P*MvPolynomial.C (Polynomial.C (MvPolynomial.X (otherBlock i)^m))).coeff e).coeff a).coeff s
 rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,MvPolynomial.coeff_sum]
 have hterm (m:ℕ):
   (((otherSlice i m P*MvPolynomial.C (Polynomial.C (MvPolynomial.X (otherBlock i)^m))).coeff e).coeff a).coeff s =
   if s (otherBlock i)=m then coeffAt2 P e a s else 0:=by
  rw[mul_comm,MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul,MvPolynomial.X_pow_eq_monomial,
   MvPolynomial.coeff_monomial_mul']
  by_cases hle:Finsupp.single (otherBlock i) m≤ s
  · rw[if_pos hle,show(((otherSlice i m P).coeff e).coeff a).coeff (s-Finsupp.single (otherBlock i) m) =
      coeffAt2 (otherSlice i m P) e a (s-Finsupp.single (otherBlock i) m) from rfl,
     coeffAt2_otherSlice,one_mul]
    have hsub_oth:(s-Finsupp.single (otherBlock i) m) (otherBlock i)=s (otherBlock i)-m:=by simp
    have hge:m≤ s (otherBlock i):=by simpa using hle (otherBlock i)
    by_cases heq:s (otherBlock i)=m
    · rw[if_pos (by omega),if_pos heq]
      congr 1;ext j
      simp only[Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply]
      split_ifs with hji
      · subst hji;omega
      · omega
    · rw[if_neg (by omega),if_neg heq]
  · rw[if_neg hle]
    have hnot:s (otherBlock i)≠m:=by
     intro heq;apply hle;rw[Finsupp.le_def];intro j
     simp only[Finsupp.single_apply]
     split_ifs with hji
     · subst hji;omega
     · exact Nat.zero_le _
    rw[if_neg hnot]
 rw[Finset.sum_congr rfl (fun m _=>hterm m)]
 by_cases hleN:s (otherBlock i)≤N
 · rw[Finset.sum_eq_single (s (otherBlock i))]
   · simp
   · intro m _ hm;rw[if_neg hm.symm]
   · intro hnot;exact(hnot (Finset.mem_range.mpr (by omega))).elim
 · rw[Finset.sum_eq_zero]
   · by_contra hnz;exact hleN (hN e a s hnz)
   · intro m hm;rw[Finset.mem_range] at hm;rw[if_neg (by omega)]
def singleBlockPoleSliceSpace{h:ℕ}{D:PoleData h}(Crt:CRTLift D)
  (i:Fin 2)(Lpole g:ℕ):Submodule L Source2 where
 carrier:={P | ∀m:ℕ,otherSlice i m P∈singleBlockPoleSpace Crt i Lpole g}
 zero_mem':=fun m=>by rw[map_zero];exact Submodule.zero_mem _
 add_mem':=fun {P Q} hP hQ m=>by rw[map_add];exact Submodule.add_mem _ (hP m) (hQ m)
 smul_mem':=fun c {P} hP m=>by rw[map_smul];exact Submodule.smul_mem _ c (hP m)
lemma sourceHasse2_other_mem_singleBlockPoleSliceSpace{h:ℕ}{D:PoleData h}(Crt:CRTLift D)
  (i:Fin 2)(Lpole g r:ℕ){P:Source2}
  (hP:P∈singleBlockPoleSliceSpace Crt i Lpole g):
  sourceHasse2 (otherBlock i) r P∈singleBlockPoleSliceSpace Crt i Lpole g:=by
 intro m
 rw[otherSlice_sourceHasse2_other]
 exact Submodule.smul_mem _ _ (hP (m+r))
lemma mem_singleBlockPoleSpace_of_sliceSpace{h:ℕ}{D:PoleData h}(Crt:CRTLift D)
  (i:Fin 2)(Lpole g:ℕ){P:Source2}
  (hP:P∈singleBlockPoleSliceSpace Crt i Lpole g):
  P∈singleBlockPoleSpace Crt i Lpole g:=by
 classical
 let N:ℕ:=P.support.sup fun e=>(P.coeff e).support.sup fun a=>
  ((P.coeff e).coeff a).support.sup fun s=>s (otherBlock i)
 have hN:∀e a s,coeffAt2 P e a s≠0→s (otherBlock i)≤N:=by
  intro e a s hnz
  have hs:s∈((P.coeff e).coeff a).support:=MvPolynomial.mem_support_iff.mpr hnz
  have ha:a∈(P.coeff e).support:=
   Polynomial.mem_support_iff.mpr (fun h=>hnz (by simp[coeffAt2,h]))
  have he:e∈P.support:=
   MvPolynomial.mem_support_iff.mpr (fun h=>hnz (by simp[coeffAt2,h]))
  exact(Finset.le_sup (f:=fun s:Exponent=>s (otherBlock i)) hs).trans
   ((Finset.le_sup (f:=fun a=>((P.coeff e).coeff a).support.sup fun s=>s (otherBlock i)) ha).trans
    (Finset.le_sup (f:=fun e=>(P.coeff e).support.sup fun a=>
     ((P.coeff e).coeff a).support.sup fun s=>s (otherBlock i)) he))
 have hsum:=source_eq_sum_otherSlice i N P hN
 intro r hr
 rw[hsum,map_sum,map_sum]
 refine Finset.dvd_sum fun m _=> ?_
 have hcomm:sourceHasse2 i r
   (otherSlice i m P*MvPolynomial.C (Polynomial.C (MvPolynomial.X (otherBlock i)^m))) =
   sourceHasse2 i r (otherSlice i m P) *
    MvPolynomial.C (Polynomial.C (MvPolynomial.X (otherBlock i)^m)):=by
  have hoth_ne:otherBlock i≠i:=by fin_cases i<;>decide
  apply MvPolynomial.ext;intro e
  apply Polynomial.ext;intro a
  apply MvPolynomial.ext;intro s
  change coeffAt2 (sourceHasse2 i r _) e a s =
   (((sourceHasse2 i r (otherSlice i m P) *
    MvPolynomial.C (Polynomial.C (MvPolynomial.X (otherBlock i)^m))).coeff e).coeff a).coeff s
  rw[nai6,seedCoeff_coeff_eq,mul_comm (otherSlice i m P),
   MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul,MvPolynomial.X_pow_eq_monomial,
   MvPolynomial.coeff_monomial_mul',mul_comm (sourceHasse2 i r (otherSlice i m P)),
   MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul,MvPolynomial.coeff_monomial_mul']
  have hiff:Finsupp.single (otherBlock i) m≤ s+Finsupp.single i r↔
    Finsupp.single (otherBlock i) m≤ s:=by
   constructor<;>intro h j
   · have hj:=h j
     by_cases hji:j= otherBlock i
     · subst hji;simpa[Finsupp.single_eq_of_ne hoth_ne] using hj
     · simp[Finsupp.single_eq_of_ne hji]
   · exact(h j).trans (by simp)
  by_cases hle:Finsupp.single (otherBlock i) m≤ s
  · rw[if_pos (hiff.mpr hle),if_pos hle,one_mul,one_mul]
    change ((s i+r).choose r:L)*_=coeffAt2 (sourceHasse2 i r (otherSlice i m P)) e a
     (s-Finsupp.single (otherBlock i) m)
    rw[nai6,seedCoeff_coeff_eq]
    have hsi:(s-Finsupp.single (otherBlock i) m) i=s i:=by
     simp[Finsupp.single_eq_of_ne hoth_ne.symm]
    have hsub:s+Finsupp.single i r-Finsupp.single (otherBlock i) m =
      s-Finsupp.single (otherBlock i) m+Finsupp.single i r:=by
     ext j
     have hjm:=hle j
     simp only[Finsupp.tsub_apply,Finsupp.add_apply,Finsupp.single_apply] at hjm ⊢
     split_ifs<;>omega
    rw[hsi,hsub]
  · rw[if_neg (fun h=>hle (hiff.mp h)),if_neg hle,mul_zero]
 rw[hcomm,map_mul]
 exact dvd_mul_of_dvd_left (hP m r hr) _
def modPolySource{R:Type} [CommRing R](M:Polynomial (Seed R))(Q:TrueSource2 R):
  TrueSource2 R:=
 ∑e∈Q.support,MvPolynomial.monomial e (Q.coeff e %ₘ M)
lemma coeff_modPolySource{R:Type} [CommRing R](M:Polynomial (Seed R))(hM:M.Monic)
  (Q:TrueSource2 R)(e:Fin 3 →₀ ℕ):
  (modPolySource M Q).coeff e=Q.coeff e %ₘ M:=by
 classical
 unfold modPolySource
 rw[MvPolynomial.coeff_sum]
 simp_rw [MvPolynomial.coeff_monomial]
 by_cases he:e∈Q.support
 · rw[Finset.sum_eq_single e]
   · rw[if_pos rfl]
   · intro d _ hde;rw[if_neg hde]
   · intro h';exact(h' he).elim
 · rw[Finset.sum_eq_zero,MvPolynomial.notMem_support_iff.mp he,Polynomial.zero_modByMonic]
   intro d hd;have hde:d≠e:=fun h=>he (h ▸ hd);rw[if_neg hde]
lemma modPolySource_add{R:Type} [CommRing R](M:Polynomial (Seed R))(hM:M.Monic)
  (P Q:TrueSource2 R):
  modPolySource M (P+Q)=modPolySource M P+modPolySource M Q:=by
 apply MvPolynomial.ext;intro e
 rw[MvPolynomial.coeff_add,coeff_modPolySource M hM,coeff_modPolySource M hM,
  coeff_modPolySource M hM,MvPolynomial.coeff_add,Polynomial.add_modByMonic]
lemma modPolySource_smul{R:Type} [CommRing R](M:Polynomial (Seed R))(hM:M.Monic)
  (c:R)(P:TrueSource2 R):
  modPolySource M (c•P)=c•modPolySource M P:=by
 rcases subsingleton_or_nontrivial R with hsub | hnt
 · haveI:Subsingleton (TrueSource2 R):=inferInstance
   exact Subsingleton.elim _ _
 · haveI:Nontrivial (Seed R):=inferInstance
   apply MvPolynomial.ext;intro e
   rw[MvPolynomial.coeff_smul,coeff_modPolySource M hM,coeff_modPolySource M hM,
    MvPolynomial.coeff_smul]
   have hsmul (f:Polynomial (Seed R)):c•f=Polynomial.C (MvPolynomial.C c)*f:=by
    apply Polynomial.ext;intro n
    rw[Polynomial.coeff_smul,Polynomial.coeff_C_mul,MvPolynomial.smul_eq_C_mul]
   rw[hsmul,hsmul]
   have hC:(Polynomial.C (MvPolynomial.C c):Polynomial (Seed R))*(P.coeff e %ₘ M) +
     M*(Polynomial.C (MvPolynomial.C c)*(P.coeff e /ₘ M)) =
     Polynomial.C (MvPolynomial.C c)*P.coeff e:=by
    have hdiv:=Polynomial.modByMonic_add_div (P.coeff e) M
    calc _=Polynomial.C (MvPolynomial.C c)*(P.coeff e %ₘ M+M*(P.coeff e /ₘ M)):=by ring
     _=Polynomial.C (MvPolynomial.C c)*P.coeff e:=by rw[hdiv]
   have hdeg:(Polynomial.C (MvPolynomial.C c)*(P.coeff e %ₘ M)).degree<M.degree:=by
    calc (Polynomial.C (MvPolynomial.C c)*(P.coeff e %ₘ M)).degree
      ≤ (Polynomial.C (MvPolynomial.C c)).degree+(P.coeff e %ₘ M).degree:=
       Polynomial.degree_mul_le _ _
     _≤0+(P.coeff e %ₘ M).degree:=
       add_le_add_left Polynomial.degree_C_le _
     _=(P.coeff e %ₘ M).degree:=zero_add _
     _<M.degree:=Polynomial.degree_modByMonic_lt _ hM
   rw[←hC,Polynomial.add_modByMonic,
    (Polynomial.modByMonic_eq_zero_iff_dvd hM).mpr (dvd_mul_right M _),add_zero,
    (Polynomial.modByMonic_eq_self_iff hM).mpr hdeg]
def mapSourceRing{R S:Type} [CommRing R][CommRing S](φ:R →+* S):
  TrueSource2 R →+* TrueSource2 S:=
 MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.map φ))
lemma coeff_mapSourceRing{R S:Type} [CommRing R][CommRing S](φ:R →+* S)
  (P:TrueSource2 R)(e:Fin 3 →₀ ℕ)(a:ℕ)(s:Exponent):
  sourceCoeff2 (mapSourceRing φ P) e a s=φ (sourceCoeff2 P e a s):=by
 simp[sourceCoeff2,mapSourceRing,MvPolynomial.coeff_map,Polynomial.coeff_map]
lemma map_modPolySource{R S:Type} [CommRing R][CommRing S](φ:R →+* S)
  (M:Polynomial (Seed R))(hM:M.Monic)(P:TrueSource2 R):
  mapSourceRing φ (modPolySource M P) =
   modPolySource (M.map (MvPolynomial.map φ)) (mapSourceRing φ P):=by
 apply MvPolynomial.ext;intro e
 have hM':(M.map (MvPolynomial.map φ)).Monic:=hM.map _
 rw[mapSourceRing,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom,coeff_modPolySource M hM,
  coeff_modPolySource _ hM',MvPolynomial.coeff_map,Polynomial.coe_mapRingHom,
  Polynomial.map_modByMonic _ hM]
def sourceHasse2Ring{R:Type} [CommRing R](i:Fin 2)(r:ℕ)(P:TrueSource2 R):
  TrueSource2 R:=
 ∑e∈P.support,MvPolynomial.monomial e
  (∑a∈(P.coeff e).support,Polynomial.monomial a
   (K1_14_1_3.seedCoeff (R:=R) i r ((P.coeff e).coeff a)))
lemma coeff_sourceHasse2Ring{R:Type} [CommRing R](i:Fin 2)(r:ℕ)(P:TrueSource2 R)
  (e:Fin 3 →₀ ℕ)(a:ℕ):
  ((sourceHasse2Ring i r P).coeff e).coeff a =
   K1_14_1_3.seedCoeff (R:=R) i r ((P.coeff e).coeff a):=by
 classical
 unfold sourceHasse2Ring
 rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
 by_cases he:e∈P.support
 · rw[Finset.sum_eq_single e]
   · rw[MvPolynomial.coeff_monomial,if_pos rfl,Polynomial.finsetSum_coeff]
     by_cases ha:a∈(P.coeff e).support
     · rw[Finset.sum_eq_single a]
       · simp
       · intro b _ hba;simp[Polynomial.coeff_monomial,hba]
       · intro h';exact(h' ha).elim
     · rw[Finset.sum_eq_zero,Polynomial.notMem_support_iff.mp ha,map_zero]
       intro b hb;simp[Polynomial.coeff_monomial,show b≠a from fun h=>ha (h ▸ hb)]
   · intro d _ hde;simp[MvPolynomial.coeff_monomial,hde]
   · intro h';exact(h' he).elim
 · rw[Finset.sum_eq_zero,MvPolynomial.notMem_support_iff.mp he,Polynomial.coeff_zero,map_zero]
   intro d hd;simp[MvPolynomial.coeff_monomial,show d≠e from fun h=>he (h ▸ hd)]
lemma map_seedCoeff{R S:Type} [CommRing R][CommRing S](φ:R →+* S)(i:Fin 2)(r:ℕ)
  (p:Seed R):
  MvPolynomial.map φ (K1_14_1_3.seedCoeff (R:=R) i r p) =
   K1_14_1_3.seedCoeff (R:=S) i r (MvPolynomial.map φ p):=by
 change MvPolynomial.map φ ((K1_14_1_3.translation i p).coeff r) =
  (K1_14_1_3.translation i (MvPolynomial.map φ p)).coeff r
 rw[←Polynomial.coeff_map]
 have h1:(K1_14_1_3.translation (R:=R) i p).map (MvPolynomial.map φ) =
   K1_14_1_3.translation (R:=S) i (MvPolynomial.map φ p):=by
  have hhom:(Polynomial.mapRingHom (MvPolynomial.map φ)).comp
     (K1_14_1_3.translation (R:=R) i).toRingHom =
    (K1_14_1_3.translation (R:=S) i).toRingHom.comp (MvPolynomial.map φ):=by
   apply MvPolynomial.ringHom_ext
   · intro c;simp[K1_14_1_3.translation]
   · intro j;by_cases h:j=i<;>simp[K1_14_1_3.translation,h]
  exact RingHom.congr_fun hhom p
 exact congrArg (fun f:Polynomial (Seed S)=>f.coeff r) h1
lemma map_sourceHasse2Ring{R S:Type} [CommRing R][CommRing S](φ:R →+* S)
  (i:Fin 2)(r:ℕ)(P:TrueSource2 R):
  mapSourceRing φ (sourceHasse2Ring i r P)=sourceHasse2Ring i r (mapSourceRing φ P):=by
 apply MvPolynomial.ext;intro e
 apply Polynomial.ext;intro a
 rw[mapSourceRing,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coeff_map,
  coeff_sourceHasse2Ring,coeff_sourceHasse2Ring,map_seedCoeff,MvPolynomial.coeff_map,
  Polynomial.coe_mapRingHom,Polynomial.coeff_map]
lemma sourceHasse2Ring_eq_gen{F:Type} [Field F](i:Fin 2)(r:ℕ)(P:TrueSource2 F):
  sourceHasse2Ring i r P=sourceHasse2Gen i r P:=by
 apply MvPolynomial.ext;intro e
 apply Polynomial.ext;intro a
 rw[coeff_sourceHasse2Ring,coeff_sourceHasse2Gen]
def clearedFwd2{R:Type} [CommRing R](Dcap:ℕ)
  (H_seed num:Polynomial (Seed R))(den:Seed R)(Q:TrueSource2 R):TrueSource2 R:=
 let dC:TrueSource2 R:=MvPolynomial.C (Polynomial.C den)
 let y0:TrueSource2 R:=dC*(MvPolynomial.C H_seed*MvPolynomial.X 0)+MvPolynomial.C num
 let y1:TrueSource2 R:=dC*(MvPolynomial.C H_seed*MvPolynomial.X 1 +
   MvPolynomial.C H_seed.derivative*MvPolynomial.X 0)+MvPolynomial.C num.derivative
 let y2:TrueSource2 R:=dC*(MvPolynomial.C H_seed*MvPolynomial.X 2 +
   MvPolynomial.C H_seed.derivative*MvPolynomial.X 1 +
   MvPolynomial.C (hasse2 H_seed)*MvPolynomial.X 0)+MvPolynomial.C (hasse2 num)
 ∑e∈Q.support,
  MvPolynomial.C (Polynomial.C (den^(Dcap-(e 0+e 1+e 2)))) *
   MvPolynomial.C (Q.coeff e)*y0^(e 0)*y1^(e 1)*y2^(e 2)
lemma map_clearedFwd2_eq{F:Type} [Field F](φ:Parameter →+* F)
  (Dcap:ℕ)(H_param:Polynomial Parameter)
  (num:Polynomial (Seed Parameter))(den:Seed Parameter)
  (hden:MvPolynomial.map φ den≠0)
  (Q:TrueSource2 Parameter)(hQ:∀e∈Q.support,e 0+e 1+e 2≤Dcap):
  MvPolynomial.map (Polynomial.mapRingHom (seedEmbed φ))
    (clearedFwd2 Dcap (H_param.map MvPolynomial.C) num den Q) =
   MvPolynomial.C (Polynomial.C (seedEmbed φ den^Dcap)) *
    forward2Gen (H_param.map φ) (liftAt φ num den) (mapSourceRing φ Q):=by
 set dF:SeedFrac F:=seedEmbed φ den
 have hdF_ne:dF≠0:=seedEmbed_ne_zero φ hden
 set H_F:Polynomial (SeedFrac F):=(H_param.map φ).map (algebraMap F (SeedFrac F))
 have hH_map:(H_param.map MvPolynomial.C).map (seedEmbed φ)=H_F:=by
  dsimp only[H_F]
  rw[Polynomial.map_map,Polynomial.map_map]
  congr 1;apply RingHom.ext;intro x
  simp only[RingHom.comp_apply,seedEmbed,MvPolynomial.map_C]
  rw[IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F),MvPolynomial.algebraMap_eq]
 have hnum_map:num.map (seedEmbed φ)=Polynomial.C dF*liftAt φ num den:=by
  rw[liftAt,Polynomial.smul_eq_C_mul, ←mul_assoc, ←map_mul]
  change num.map (seedEmbed φ)=Polynomial.C (dF*dF⁻¹)*num.map (seedEmbed φ)
  rw[mul_inv_cancel₀ hdF_ne,map_one,one_mul]
 have hnum_deriv:num.derivative.map (seedEmbed φ) =
   Polynomial.C dF*(liftAt φ num den).derivative:=by
  rw[←Polynomial.derivative_map,hnum_map,Polynomial.derivative_C_mul]
 have hnum_hasse2:(hasse2 num).map (seedEmbed φ) =
   Polynomial.C dF*hasse2 (liftAt φ num den):=by
  rw[←hasse2_map,hnum_map,hasse2_mul,hasse2_C,Polynomial.derivative_C,
   zero_mul,zero_mul,add_zero,add_zero]
 set f0:JetPolys2 (SeedFrac F):=
  MvPolynomial.C H_F*MvPolynomial.X 0+MvPolynomial.C (liftAt φ num den)
 set f1:JetPolys2 (SeedFrac F):=
  MvPolynomial.C H_F*MvPolynomial.X 1+MvPolynomial.C H_F.derivative*MvPolynomial.X 0 +
   MvPolynomial.C (liftAt φ num den).derivative
 set f2:JetPolys2 (SeedFrac F):=
  MvPolynomial.C H_F*MvPolynomial.X 2+MvPolynomial.C H_F.derivative*MvPolynomial.X 1 +
   MvPolynomial.C (hasse2 H_F)*MvPolynomial.X 0+MvPolynomial.C (hasse2 (liftAt φ num den))
 have hmap_as_sum:mapSourceRing φ Q =
   ∑e∈Q.support,MvPolynomial.monomial e ((Q.coeff e).map (MvPolynomial.map φ)):=by
  conv_lhs=>rw[Q.as_sum]
  rw[map_sum]
  apply Finset.sum_congr rfl;intro e _
  simp[mapSourceRing]
 rw[hmap_as_sum,map_sum,Finset.mul_sum]
 unfold clearedFwd2
 rw[map_sum]
 apply Finset.sum_congr rfl;intro e he
 have hq:e 0+e 1+e 2≤Dcap:=hQ e he
 have hy0:MvPolynomial.map (Polynomial.mapRingHom (seedEmbed φ))
   (MvPolynomial.C (Polynomial.C den)*(MvPolynomial.C (H_param.map MvPolynomial.C)*MvPolynomial.X 0) +
    MvPolynomial.C num)=MvPolynomial.C (Polynomial.C dF)*f0:=by
  simp only[map_add,map_mul,MvPolynomial.map_C,MvPolynomial.map_X,Polynomial.coe_mapRingHom,
   Polynomial.map_C,hH_map,hnum_map,f0,dF]
  ring
 have hy1:MvPolynomial.map (Polynomial.mapRingHom (seedEmbed φ))
   (MvPolynomial.C (Polynomial.C den)*(MvPolynomial.C (H_param.map MvPolynomial.C)*MvPolynomial.X 1 +
    MvPolynomial.C (H_param.map MvPolynomial.C).derivative*MvPolynomial.X 0) +
    MvPolynomial.C num.derivative)=MvPolynomial.C (Polynomial.C dF)*f1:=by
  simp only[map_add,map_mul,MvPolynomial.map_C,MvPolynomial.map_X,Polynomial.coe_mapRingHom,
   Polynomial.map_C, ←Polynomial.derivative_map,hH_map,hnum_deriv,f1,dF]
  ring
 have hy2:MvPolynomial.map (Polynomial.mapRingHom (seedEmbed φ))
   (MvPolynomial.C (Polynomial.C den)*(MvPolynomial.C (H_param.map MvPolynomial.C)*MvPolynomial.X 2 +
    MvPolynomial.C (H_param.map MvPolynomial.C).derivative*MvPolynomial.X 1 +
    MvPolynomial.C (hasse2 (H_param.map MvPolynomial.C))*MvPolynomial.X 0) +
    MvPolynomial.C (hasse2 num))=MvPolynomial.C (Polynomial.C dF)*f2:=by
  simp only[map_add,map_mul,MvPolynomial.map_C,MvPolynomial.map_X,Polynomial.coe_mapRingHom,
   Polynomial.map_C, ←Polynomial.derivative_map, ←hasse2_map,hH_map,hnum_hasse2,f2,dF]
  ring
 have hrhs_mon:forward2Gen (H_param.map φ) (liftAt φ num den)
   (MvPolynomial.monomial e ((Q.coeff e).map (MvPolynomial.map φ))) =
   MvPolynomial.C ((Q.coeff e).map (seedEmbed φ))*f0^(e 0)*f1^(e 1)*f2^(e 2):=by
  rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (by intro j;simp),
   Fin.prod_univ_three,map_mul,map_mul,map_pow,map_pow,map_pow]
  have hC:forward2Gen (H_param.map φ) (liftAt φ num den)
    (MvPolynomial.C ((Q.coeff e).map (MvPolynomial.map φ))) =
    MvPolynomial.C ((Q.coeff e).map (seedEmbed φ)):=by
   change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _)=_
   rw[MvPolynomial.eval₂Hom_C,RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.map_map]
   rfl
  have hX0:forward2Gen (H_param.map φ) (liftAt φ num den) (MvPolynomial.X 0)=f0:=by
   change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0)=f0
   rw[MvPolynomial.eval₂Hom_X'];rfl
  have hX1:forward2Gen (H_param.map φ) (liftAt φ num den) (MvPolynomial.X 1)=f1:=by
   change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1)=f1
   rw[MvPolynomial.eval₂Hom_X'];rfl
  have hX2:forward2Gen (H_param.map φ) (liftAt φ num den) (MvPolynomial.X 2)=f2:=by
   change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2)=f2
   rw[MvPolynomial.eval₂Hom_X'];rfl
  rw[hC,hX0,hX1,hX2];ring
 rw[hrhs_mon]
 simp only[map_mul,map_pow,hy0,hy1,hy2,MvPolynomial.map_C,Polynomial.coe_mapRingHom,
  Polynomial.map_C,map_pow (seedEmbed φ)]
 have hpow:(MvPolynomial.C (Polynomial.C (seedEmbed φ den)):JetPolys2 (SeedFrac F))^(Dcap-(e 0+e 1+e 2)) *
   (MvPolynomial.C (Polynomial.C (seedEmbed φ den)))^(e 0) *
   (MvPolynomial.C (Polynomial.C (seedEmbed φ den)))^(e 1) *
   (MvPolynomial.C (Polynomial.C (seedEmbed φ den)))^(e 2) =
   MvPolynomial.C (Polynomial.C (seedEmbed φ den))^Dcap:=by
  have hexp:Dcap-(e 0+e 1+e 2)+e 0+e 1+e 2=Dcap:=by omega
  rw[←pow_add, ←pow_add, ←pow_add,hexp]
 rw[mul_pow,mul_pow,mul_pow, ←hpow];ring
private lemma taylor_eq_comp{R:Type*} [CommRing R](a:R)(f:Polynomial R):
  Polynomial.taylor a f=f.comp (Polynomial.X+Polynomial.C a):=by
 induction f using Polynomial.induction_on' with
 | add f1 f2 h1 h2=>rw[map_add,Polynomial.add_comp,h1,h2]
 | monomial n c=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial, ←Polynomial.taylorAlgHom_apply,map_mul,map_pow,
   Polynomial.taylorAlgHom_apply,Polynomial.taylorAlgHom_apply,Polynomial.taylor_C,
   Polynomial.taylor_X,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,
   Polynomial.X_comp]
def shiftXGen{F:Type} [Field F](α:F):TrueSource2 F →ₐ[F] TrueSource2 F:=
 MvPolynomial.mapAlgHom (R:=F)
  ((Polynomial.taylorAlgHom (R:=Seed F) (MvPolynomial.C α)).restrictScalars F)
lemma shiftXGen_sourceHasse2Gen{F:Type} [Field F](α:F)(i:Fin 2)(r:ℕ)(P:TrueSource2 F):
  shiftXGen α (sourceHasse2Gen i r P)=sourceHasse2Gen i r (shiftXGen α P):=by
 apply MvPolynomial.ext;intro e
 have h1:(shiftXGen α (sourceHasse2Gen i r P)).coeff e =
   Polynomial.taylor (MvPolynomial.C α) ((sourceHasse2Gen i r P).coeff e):=rfl
 have h2:(shiftXGen α P).coeff e=Polynomial.taylor (MvPolynomial.C α) (P.coeff e):=rfl
 rw[h1]
 apply Polynomial.ext;intro a
 rw[coeff_sourceHasse2Gen,h2]
 have htay (q:Polynomial (Seed F)):
   (Polynomial.taylor (MvPolynomial.C α) q).coeff a =
    ∑k∈q.support,if a≤k then (k.choose a:F)•(α^(k-a)•q.coeff k) else 0:=by
  conv_lhs=>rw[q.as_sum_support,map_sum,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl;intro k _
  have hmon:Polynomial.taylor (MvPolynomial.C α) (Polynomial.monomial k (q.coeff k)) =
    Polynomial.C (q.coeff k)*(Polynomial.X+Polynomial.C (MvPolynomial.C α))^k:=by
   rw[←Polynomial.C_mul_X_pow_eq_monomial, ←Polynomial.taylorAlgHom_apply,map_mul,map_pow,
    Polynomial.taylorAlgHom_apply,Polynomial.taylorAlgHom_apply,Polynomial.taylor_C,
    Polynomial.taylor_X]
  rw[hmon,Polynomial.coeff_C_mul,add_pow,Polynomial.finsetSum_coeff]
  by_cases hak:a≤k
  · rw[if_pos hak,Finset.sum_eq_single a]
    · rw[←map_pow Polynomial.C, ←Polynomial.C_eq_natCast,mul_assoc, ←map_mul Polynomial.C,
       Polynomial.coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,Polynomial.coeff_C_zero,
       ←map_pow MvPolynomial.C, ←MvPolynomial.C_eq_natCast,
       MvPolynomial.smul_eq_C_mul,MvPolynomial.smul_eq_C_mul];ring
    · intro j _ hja
      rw[←map_pow Polynomial.C, ←Polynomial.C_eq_natCast,mul_assoc, ←map_mul Polynomial.C,
       Polynomial.coeff_X_pow_mul']
      split_ifs with hja'
      · rw[Polynomial.coeff_C,if_neg (by omega)]
      · rfl
    · intro h';exact(h' (Finset.mem_range.mpr (by omega))).elim
  · rw[if_neg hak]
    have h0: ∑x∈Finset.range (k+1),
      ((Polynomial.X:Polynomial (Seed F))^x*Polynomial.C (MvPolynomial.C α)^(k-x) *
       ((k.choose x:ℕ):Polynomial (Seed F))).coeff a=0:=by
     apply Finset.sum_eq_zero;intro j hj
     rw[Finset.mem_range] at hj
     rw[←map_pow Polynomial.C, ←Polynomial.C_eq_natCast,mul_assoc, ←map_mul Polynomial.C,
      Polynomial.coeff_X_pow_mul',if_pos (by omega),Polynomial.coeff_C,if_neg (by omega)]
    rw[h0,mul_zero]
 have hsub:((sourceHasse2Gen i r P).coeff e).support⊆(P.coeff e).support:=by
  intro k hk
  rw[Polynomial.mem_support_iff,coeff_sourceHasse2Gen] at hk
  exact Polynomial.mem_support_iff.mpr fun h0=>hk (by rw[h0,map_zero])
 rw[htay,htay,map_sum]
 rw[Finset.sum_subset hsub (fun k _ hnot=>by
  have h0:((sourceHasse2Gen i r P).coeff e).coeff k=0:=Polynomial.notMem_support_iff.mp hnot
  simp[h0])]
 apply Finset.sum_congr rfl;intro k _
 split_ifs with hak
 · rw[map_smul,map_smul,coeff_sourceHasse2Gen]
 · rw[map_zero]
def modXGen{F:Type} [Field F](Lpole:ℕ):TrueSource2 F →ₗ[F] TrueSource2 F where
 toFun P:= ∑e∈P.support,MvPolynomial.monomial e
  (∑a∈(P.coeff e).support.filter (· < Lpole),Polynomial.monomial a ((P.coeff e).coeff a))
 map_add' P Q:=by
  classical
  apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
  have hraw (X0:TrueSource2 F):
    ((∑d∈X0.support,MvPolynomial.monomial d
     (∑b∈(X0.coeff d).support.filter (· < Lpole),
      Polynomial.monomial b ((X0.coeff d).coeff b))).coeff e).coeff a =
    if a<Lpole then (X0.coeff e).coeff a else 0:=by
   rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
   by_cases he:e∈X0.support
   · rw[Finset.sum_eq_single e]
     · rw[MvPolynomial.coeff_monomial,if_pos rfl,Polynomial.finsetSum_coeff]
       by_cases ha:a∈(X0.coeff e).support.filter (· < Lpole)
       · rw[Finset.sum_eq_single a]
         · simp[(Finset.mem_filter.mp ha).2]
         · intro b _ hba;simp[Polynomial.coeff_monomial,hba]
         · intro h';exact(h' ha).elim
       · rw[Finset.sum_eq_zero]
         · simp only[Finset.mem_filter,Polynomial.mem_support_iff,not_and] at ha
           split_ifs with hlt
           · by_contra hnz;exact ha (Ne.symm hnz) hlt
           · rfl
         · intro b hb;simp[Polynomial.coeff_monomial,show b≠a from fun h=>ha (h ▸ hb)]
     · intro d _ hde;simp[MvPolynomial.coeff_monomial,hde]
     · intro h';exact(h' he).elim
   · rw[Finset.sum_eq_zero,MvPolynomial.notMem_support_iff.mp he,Polynomial.coeff_zero,ite_self]
     intro d hd;simp[MvPolynomial.coeff_monomial,show d≠e from fun h=>he (h ▸ hd)]
  rw[MvPolynomial.coeff_add,Polynomial.coeff_add,hraw,hraw,hraw,MvPolynomial.coeff_add,
   Polynomial.coeff_add]
  split_ifs<;>simp
 map_smul' c P:=by
  classical
  apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
  have hraw (X0:TrueSource2 F):
    ((∑d∈X0.support,MvPolynomial.monomial d
     (∑b∈(X0.coeff d).support.filter (· < Lpole),
      Polynomial.monomial b ((X0.coeff d).coeff b))).coeff e).coeff a =
    if a<Lpole then (X0.coeff e).coeff a else 0:=by
   rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
   by_cases he:e∈X0.support
   · rw[Finset.sum_eq_single e]
     · rw[MvPolynomial.coeff_monomial,if_pos rfl,Polynomial.finsetSum_coeff]
       by_cases ha:a∈(X0.coeff e).support.filter (· < Lpole)
       · rw[Finset.sum_eq_single a]
         · simp[(Finset.mem_filter.mp ha).2]
         · intro b _ hba;simp[Polynomial.coeff_monomial,hba]
         · intro h';exact(h' ha).elim
       · rw[Finset.sum_eq_zero]
         · simp only[Finset.mem_filter,Polynomial.mem_support_iff,not_and] at ha
           split_ifs with hlt
           · by_contra hnz;exact ha (Ne.symm hnz) hlt
           · rfl
         · intro b hb;simp[Polynomial.coeff_monomial,show b≠a from fun h=>ha (h ▸ hb)]
     · intro d _ hde;simp[MvPolynomial.coeff_monomial,hde]
     · intro h';exact(h' he).elim
   · rw[Finset.sum_eq_zero,MvPolynomial.notMem_support_iff.mp he,Polynomial.coeff_zero,ite_self]
     intro d hd;simp[MvPolynomial.coeff_monomial,show d≠e from fun h=>he (h ▸ hd)]
  change ((∑d∈(c•P).support,MvPolynomial.monomial d
    (∑b∈((c•P).coeff d).support.filter (· < Lpole),
     Polynomial.monomial b (((c•P).coeff d).coeff b))).coeff e).coeff a =
   ((c • ∑d∈P.support,MvPolynomial.monomial d
    (∑b∈(P.coeff d).support.filter (· < Lpole),
     Polynomial.monomial b ((P.coeff d).coeff b))).coeff e).coeff a
  rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,hraw,hraw,MvPolynomial.coeff_smul,
   Polynomial.coeff_smul]
  split_ifs<;>simp
lemma coeff_modXGen{F:Type} [Field F](Lpole:ℕ)(P:TrueSource2 F)(e:Fin 3 →₀ ℕ)(a:ℕ):
  ((modXGen Lpole P).coeff e).coeff a=if a<Lpole then (P.coeff e).coeff a else 0:=by
 classical
 change ((∑d∈P.support,MvPolynomial.monomial d
  (∑b∈(P.coeff d).support.filter (· < Lpole),
   Polynomial.monomial b ((P.coeff d).coeff b))).coeff e).coeff a=_
 rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
 by_cases he:e∈P.support
 · rw[Finset.sum_eq_single e]
   · rw[MvPolynomial.coeff_monomial,if_pos rfl,Polynomial.finsetSum_coeff]
     by_cases ha:a∈(P.coeff e).support.filter (· < Lpole)
     · rw[Finset.sum_eq_single a]
       · simp[(Finset.mem_filter.mp ha).2]
       · intro b _ hba;simp[Polynomial.coeff_monomial,hba]
       · intro h';exact(h' ha).elim
     · rw[Finset.sum_eq_zero]
       · simp only[Finset.mem_filter,Polynomial.mem_support_iff,not_and] at ha
         split_ifs with hlt
         · by_contra hnz;exact ha (Ne.symm hnz) hlt
         · rfl
       · intro b hb;simp[Polynomial.coeff_monomial,show b≠a from fun h=>ha (h ▸ hb)]
   · intro d _ hde;simp[MvPolynomial.coeff_monomial,hde]
   · intro h';exact(h' he).elim
 · rw[Finset.sum_eq_zero,MvPolynomial.notMem_support_iff.mp he,Polynomial.coeff_zero,ite_self]
   intro d hd;simp[MvPolynomial.coeff_monomial,show d≠e from fun h=>he (h ▸ hd)]
lemma dvd_sub_modXGen{F:Type} [Field F](Lpole:ℕ)(P:TrueSource2 F):
  (MvPolynomial.C (Polynomial.X^Lpole:Polynomial (Seed F)):TrueSource2 F) ∣
   (P-modXGen Lpole P):=by
 classical
 refine⟨∑e∈P.support,MvPolynomial.monomial e
  (∑a∈(P.coeff e).support.filter (Lpole≤ ·),
   Polynomial.monomial (a-Lpole) ((P.coeff e).coeff a)), ?_⟩
 apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
 rw[MvPolynomial.coeff_sub,Polynomial.coeff_sub,coeff_modXGen,MvPolynomial.coeff_C_mul,
  Polynomial.coeff_X_pow_mul',MvPolynomial.coeff_sum]
 by_cases hlt:a<Lpole
 · rw[if_pos hlt,sub_self,if_neg (by omega)]
 · rw[if_neg hlt,sub_zero,if_pos (by omega)]
   rw[Polynomial.finsetSum_coeff]
   by_cases he:e∈P.support
   · rw[Finset.sum_eq_single e]
     · rw[MvPolynomial.coeff_monomial,if_pos rfl,Polynomial.finsetSum_coeff]
       by_cases ha:a∈(P.coeff e).support
       · rw[Finset.sum_eq_single a]
         · simp
         · intro b hb hba
           have hbl:=(Finset.mem_filter.mp hb).2
           rw[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (by omega)]
         · intro hnot;exact(hnot (Finset.mem_filter.mpr ⟨ha,by omega⟩)).elim
       · rw[Finset.sum_eq_zero,Polynomial.notMem_support_iff.mp ha]
         intro b hb
         have hbl:=(Finset.mem_filter.mp hb).2
         have hba:b≠a:=fun h=>ha (h ▸ (Finset.mem_filter.mp hb).1)
         rw[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (by omega)]
     · intro d _ hde;simp[MvPolynomial.coeff_monomial,hde]
     · intro h';exact(h' he).elim
   · rw[Finset.sum_eq_zero,MvPolynomial.notMem_support_iff.mp he,Polynomial.coeff_zero]
     intro d hd;simp[MvPolynomial.coeff_monomial,show d≠e from fun h=>he (h ▸ hd)]
lemma forward2Gen_factor_shift{F:Type} [Field F](α:F)(Lpole:ℕ)
  (H_g:Polynomial F)(lift_g:Polynomial (SeedFrac F))(res:SeedFrac F)
  (hH_root:H_g.eval α=0)
  (hlift_val:lift_g.eval (algebraMap F (SeedFrac F) α)=res)
  (Q:TrueSource2 F)
  (hker:(MvPolynomial.C (Polynomial.X^Lpole:Polynomial (SeedFrac F)):JetPolys2 (SeedFrac F)) ∣
   forward2Gen Polynomial.X (Polynomial.C res) (shiftXGen α Q)):
  (MvPolynomial.C ((Polynomial.X-Polynomial.C (algebraMap F (SeedFrac F) α))^Lpole:
    Polynomial (SeedFrac F)):JetPolys2 (SeedFrac F)) ∣
   forward2Gen H_g lift_g Q:=by
 let inc:F →+* SeedFrac F:=algebraMap F (SeedFrac F)
 let H_sh:Polynomial F:=Polynomial.taylor α H_g
 obtain⟨U_sh,hU_sh⟩:Polynomial.X∣H_sh:=by
  rw[Polynomial.X_dvd_iff];simpa[H_sh,Polynomial.taylor_coeff_zero] using hH_root
 let lift_sh:Polynomial (SeedFrac F):=Polynomial.taylor (inc α) lift_g
 obtain⟨Q_sh,hQ_sh⟩:Polynomial.X∣lift_sh-Polynomial.C res:=by
  rw[Polynomial.X_dvd_iff,Polynomial.coeff_sub,Polynomial.coeff_C_zero]
  simpa[lift_sh,Polynomial.taylor_coeff_zero] using sub_eq_zero.mpr hlift_val
 have hlift_eq:lift_sh=Polynomial.C res+Polynomial.X*Q_sh:=by
  rw[←hQ_sh];ring
 let U_F:Polynomial (SeedFrac F):=U_sh.map inc
 have hH_F:H_sh.map inc=Polynomial.X*U_F:=by
  rw[hU_sh,Polynomial.map_mul,Polynomial.map_X]
 let Φ:JetPolys2 (SeedFrac F) →ₐ[Polynomial (SeedFrac F)] JetPolys2 (SeedFrac F):=
  MvPolynomial.aeval
   ![MvPolynomial.C U_F*MvPolynomial.X 0+MvPolynomial.C Q_sh,
    MvPolynomial.C U_F*MvPolynomial.X 1+MvPolynomial.C U_F.derivative*MvPolynomial.X 0 +
     MvPolynomial.C Q_sh.derivative,
    MvPolynomial.C U_F*MvPolynomial.X 2+MvPolynomial.C U_F.derivative*MvPolynomial.X 1 +
     MvPolynomial.C (hasse2 U_F)*MvPolynomial.X 0+MvPolynomial.C (hasse2 Q_sh)]
 have hΦ_C (p:Polynomial (SeedFrac F)):Φ (MvPolynomial.C p)=MvPolynomial.C p:=Φ.commutes p
 have hΦ_X0:Φ (MvPolynomial.X 0)=MvPolynomial.C U_F*MvPolynomial.X 0+MvPolynomial.C Q_sh:=by
  simp[Φ]
 have hΦ_X1:Φ (MvPolynomial.X 1)=MvPolynomial.C U_F*MvPolynomial.X 1 +
   MvPolynomial.C U_F.derivative*MvPolynomial.X 0+MvPolynomial.C Q_sh.derivative:=by
  simp[Φ]
 have hΦ_X2:Φ (MvPolynomial.X 2)=MvPolynomial.C U_F*MvPolynomial.X 2 +
   MvPolynomial.C U_F.derivative*MvPolynomial.X 1 +
   MvPolynomial.C (hasse2 U_F)*MvPolynomial.X 0+MvPolynomial.C (hasse2 Q_sh):=by
  simp[Φ]
 have hΦ_comp:Φ.toRingHom.comp (forward2Gen Polynomial.X (Polynomial.C res)).toRingHom =
   (forward2Gen H_sh lift_sh).toRingHom:=by
  apply MvPolynomial.ringHom_ext
  · intro p
    rw[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.toRingHom_eq_coe,
     AlgHom.toRingHom_eq_coe]
    have h1:forward2Gen Polynomial.X (Polynomial.C res) (MvPolynomial.C p) =
      MvPolynomial.C (p.map (algebraMap (Seed F) (SeedFrac F))):=by
     change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p)=_;rw[MvPolynomial.eval₂Hom_C];rfl
    have h2:forward2Gen H_sh lift_sh (MvPolynomial.C p) =
      MvPolynomial.C (p.map (algebraMap (Seed F) (SeedFrac F))):=by
     change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p)=_;rw[MvPolynomial.eval₂Hom_C];rfl
    change Φ (forward2Gen Polynomial.X (Polynomial.C res) (MvPolynomial.C p)) =
     forward2Gen H_sh lift_sh (MvPolynomial.C p)
    rw[h1,h2,hΦ_C]
  · intro j
    have hH_deriv:(H_sh.map inc).derivative=U_F+Polynomial.X*U_F.derivative:=by
     rw[hH_F,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul]
    have hH_hasse2:hasse2 (H_sh.map inc)=U_F.derivative+Polynomial.X*hasse2 U_F:=by
     rw[hH_F,hasse2_mul,Polynomial.derivative_X,hasse2_X,one_mul,zero_mul,add_zero];ring
    have hl_deriv:lift_sh.derivative=Q_sh+Polynomial.X*Q_sh.derivative:=by
     rw[hlift_eq,Polynomial.derivative_add,Polynomial.derivative_C,zero_add,
      Polynomial.derivative_mul,Polynomial.derivative_X,one_mul]
    have hl_hasse2:hasse2 lift_sh=Q_sh.derivative+Polynomial.X*hasse2 Q_sh:=by
     rw[hlift_eq,hasse2_add,hasse2_C,zero_add,hasse2_mul,Polynomial.derivative_X,
      hasse2_X,one_mul,zero_mul,add_zero];ring
    change Φ (forward2Gen Polynomial.X (Polynomial.C res) (MvPolynomial.X j)) =
     forward2Gen H_sh lift_sh (MvPolynomial.X j)
    fin_cases j
    · change Φ (forward2Gen Polynomial.X (Polynomial.C res) (MvPolynomial.X 0)) =
       forward2Gen H_sh lift_sh (MvPolynomial.X 0)
      have h1:forward2Gen Polynomial.X (Polynomial.C res) (MvPolynomial.X 0) =
        MvPolynomial.C Polynomial.X*MvPolynomial.X 0+MvPolynomial.C (Polynomial.C res):=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0)=_;rw[MvPolynomial.eval₂Hom_X']
       simp[Polynomial.map_X]
      have h2:forward2Gen H_sh lift_sh (MvPolynomial.X 0) =
        MvPolynomial.C (H_sh.map inc)*MvPolynomial.X 0+MvPolynomial.C lift_sh:=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
      rw[h1,h2,map_add,map_mul,hΦ_C,hΦ_C,hΦ_X0,hH_F,hlift_eq,map_add MvPolynomial.C,
       map_mul MvPolynomial.C,map_mul MvPolynomial.C];ring
    · change Φ (forward2Gen Polynomial.X (Polynomial.C res) (MvPolynomial.X 1)) =
       forward2Gen H_sh lift_sh (MvPolynomial.X 1)
      have h1:forward2Gen Polynomial.X (Polynomial.C res) (MvPolynomial.X 1) =
        MvPolynomial.C Polynomial.X*MvPolynomial.X 1+MvPolynomial.X 0:=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1)=_;rw[MvPolynomial.eval₂Hom_X']
       simp[Polynomial.map_X,Polynomial.derivative_X,Polynomial.derivative_C]
      have h2:forward2Gen H_sh lift_sh (MvPolynomial.X 1) =
        MvPolynomial.C (H_sh.map inc)*MvPolynomial.X 1 +
         MvPolynomial.C (H_sh.map inc).derivative*MvPolynomial.X 0+MvPolynomial.C lift_sh.derivative:=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
      rw[h1,h2,map_add,map_mul,hΦ_C,hΦ_X1,hΦ_X0,hH_deriv,hH_F,hl_deriv]
      simp only[map_add MvPolynomial.C,map_mul MvPolynomial.C];ring
    · change Φ (forward2Gen Polynomial.X (Polynomial.C res) (MvPolynomial.X 2)) =
       forward2Gen H_sh lift_sh (MvPolynomial.X 2)
      have h1:forward2Gen Polynomial.X (Polynomial.C res) (MvPolynomial.X 2) =
        MvPolynomial.C Polynomial.X*MvPolynomial.X 2+MvPolynomial.X 1:=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2)=_;rw[MvPolynomial.eval₂Hom_X']
       simp[Polynomial.map_X,Polynomial.derivative_X,hasse2_X,hasse2_C]
      have h2:forward2Gen H_sh lift_sh (MvPolynomial.X 2) =
        MvPolynomial.C (H_sh.map inc)*MvPolynomial.X 2 +
         MvPolynomial.C (H_sh.map inc).derivative*MvPolynomial.X 1 +
         MvPolynomial.C (hasse2 (H_sh.map inc))*MvPolynomial.X 0+MvPolynomial.C (hasse2 lift_sh):=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
      rw[h1,h2,map_add,map_mul,hΦ_C,hΦ_X2,hΦ_X1,hH_deriv,hH_hasse2,hH_F,hl_hasse2]
      simp only[map_add MvPolynomial.C,map_mul MvPolynomial.C];ring
 have hdvd_sh:(MvPolynomial.C (Polynomial.X^Lpole:Polynomial (SeedFrac F)):JetPolys2 (SeedFrac F)) ∣
   forward2Gen H_sh lift_sh (shiftXGen α Q):=by
  have h1:=map_dvd Φ.toRingHom hker
  have hΦ_Xpow:Φ.toRingHom (MvPolynomial.C (Polynomial.X^Lpole))=MvPolynomial.C (Polynomial.X^Lpole):=
   Φ.commutes _
  rw[hΦ_Xpow] at h1
  change _∣(Φ.toRingHom.comp (forward2Gen Polynomial.X (Polynomial.C res)).toRingHom) (shiftXGen α Q) at h1
  rw[hΦ_comp] at h1
  exact h1
 let unshift:JetPolys2 (SeedFrac F) →+* JetPolys2 (SeedFrac F):=
  MvPolynomial.map (Polynomial.taylorAlgHom (R:=SeedFrac F) (-(inc α))).toRingHom
 have hunshift_comp:unshift.comp ((forward2Gen H_sh lift_sh).toRingHom.comp (shiftXGen α).toRingHom) =
   (forward2Gen H_g lift_g).toRingHom:=by
  have htay_deriv (f:Polynomial (SeedFrac F)) (a:SeedFrac F):
    (Polynomial.taylor a f).derivative=Polynomial.taylor a f.derivative:=by
   rw[taylor_eq_comp,taylor_eq_comp,Polynomial.derivative_comp,
    Polynomial.derivative_add,Polynomial.derivative_X,Polynomial.derivative_C,add_zero,one_mul]
  have htay_hasse2 (f:Polynomial (SeedFrac F)) (a:SeedFrac F):
    hasse2 (Polynomial.taylor a f)=Polynomial.taylor a (hasse2 f):=by
   have hpow:∀n:ℕ,hasse2 ((Polynomial.X+Polynomial.C a)^n) =
     Polynomial.taylor a (hasse2 (Polynomial.X^n)):=by
    intro n
    induction n with
    | zero=>
     rw[pow_zero,pow_zero,show(1:Polynomial (SeedFrac F))=Polynomial.C 1 from (map_one _).symm,
      hasse2_C,map_zero]
    | succ k ih=>
     rw[pow_succ,hasse2_mul,ih,Polynomial.derivative_pow,Polynomial.derivative_add,
      Polynomial.derivative_X,Polynomial.derivative_C,add_zero,mul_one,
      show hasse2 (Polynomial.X+Polynomial.C a)=0 from by rw[hasse2_add,hasse2_X,hasse2_C,add_zero],
      mul_zero,zero_add]
     rw[pow_succ,hasse2_mul,hasse2_X,mul_zero,zero_add,Polynomial.derivative_X,mul_one,
      Polynomial.derivative_pow,Polynomial.derivative_X,mul_one]
     simp only[←Polynomial.taylorAlgHom_apply,map_add,map_mul,map_pow,map_one]
     simp only[Polynomial.taylorAlgHom_apply,Polynomial.taylor_X,Polynomial.taylor_C];ring
   induction f using Polynomial.induction_on' with
   | add f1 f2 h1 h2=>simp only[map_add,hasse2_add,h1,h2]
   | monomial k c=>
    rw[←Polynomial.C_mul_X_pow_eq_monomial, ←Polynomial.taylorAlgHom_apply,map_mul,map_pow,
     Polynomial.taylorAlgHom_apply,Polynomial.taylorAlgHom_apply,Polynomial.taylor_C,
     Polynomial.taylor_X,hasse2_mul,hasse2_C,Polynomial.derivative_C,zero_mul,zero_mul,
     add_zero,add_zero,hasse2_mul,hasse2_C,Polynomial.derivative_C,zero_mul,zero_mul,
     add_zero,add_zero, ←Polynomial.taylorAlgHom_apply,map_mul,
     Polynomial.taylorAlgHom_apply,Polynomial.taylorAlgHom_apply,Polynomial.taylor_C,hpow k]
  have hH_un:Polynomial.taylor (-(inc α)) (H_sh.map inc)=H_g.map inc:=by
   have hmap_tay:H_sh.map inc=Polynomial.taylor (inc α) (H_g.map inc):=by
    dsimp only[H_sh]
    rw[taylor_eq_comp,taylor_eq_comp,Polynomial.map_comp,
     Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
   rw[hmap_tay,Polynomial.taylor_taylor,neg_add_cancel,Polynomial.taylor_zero]
  have hlift_un:Polynomial.taylor (-(inc α)) lift_sh=lift_g:=by
   rw[Polynomial.taylor_taylor,neg_add_cancel,Polynomial.taylor_zero]
  have hun_C (p:Polynomial (SeedFrac F)):
    unshift (MvPolynomial.C p)=MvPolynomial.C (Polynomial.taylor (-(inc α)) p):=by
   dsimp only[unshift]
   rw[MvPolynomial.map_C]
   apply congrArg MvPolynomial.C
   change Polynomial.taylorAlgHom (-(inc α)) p=_
   rw[Polynomial.taylorAlgHom_apply]
  have hun_X (j:Fin 3):unshift (MvPolynomial.X j)=MvPolynomial.X j:=
   MvPolynomial.map_X _ _
  apply MvPolynomial.ringHom_ext
  · intro p
    have hsh:shiftXGen α (MvPolynomial.C p)=MvPolynomial.C (Polynomial.taylor (MvPolynomial.C α) p):=by
     simp[shiftXGen,Polynomial.taylorAlgHom_apply]
    have hf1:forward2Gen H_sh lift_sh (MvPolynomial.C (Polynomial.taylor (MvPolynomial.C α) p)) =
      MvPolynomial.C ((Polynomial.taylor (MvPolynomial.C α) p).map (algebraMap (Seed F) (SeedFrac F))):=by
     change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _)=_;rw[MvPolynomial.eval₂Hom_C];rfl
    have hf2:forward2Gen H_g lift_g (MvPolynomial.C p) =
      MvPolynomial.C (p.map (algebraMap (Seed F) (SeedFrac F))):=by
     change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _)=_;rw[MvPolynomial.eval₂Hom_C];rfl
    change unshift (forward2Gen H_sh lift_sh (shiftXGen α (MvPolynomial.C p))) =
     forward2Gen H_g lift_g (MvPolynomial.C p)
    rw[hsh,hf1,hf2,hun_C]
    apply congrArg MvPolynomial.C
    have hmap_tay:(Polynomial.taylor (MvPolynomial.C α) p).map (algebraMap (Seed F) (SeedFrac F)) =
      Polynomial.taylor (inc α) (p.map (algebraMap (Seed F) (SeedFrac F))):=by
     rw[taylor_eq_comp,taylor_eq_comp,Polynomial.map_comp,
      Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
     congr 2
    rw[hmap_tay,Polynomial.taylor_taylor,neg_add_cancel,Polynomial.taylor_zero]
  · intro j
    have hshX:shiftXGen α (MvPolynomial.X j)=MvPolynomial.X j:=MvPolynomial.map_X _ _
    change unshift (forward2Gen H_sh lift_sh (shiftXGen α (MvPolynomial.X j))) =
     forward2Gen H_g lift_g (MvPolynomial.X j)
    rw[hshX]
    fin_cases j
    · change unshift (forward2Gen H_sh lift_sh (MvPolynomial.X 0)) =
       forward2Gen H_g lift_g (MvPolynomial.X 0)
      have h1:forward2Gen H_sh lift_sh (MvPolynomial.X 0) =
        MvPolynomial.C (H_sh.map inc)*MvPolynomial.X 0+MvPolynomial.C lift_sh:=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
      have h2:forward2Gen H_g lift_g (MvPolynomial.X 0) =
        MvPolynomial.C (H_g.map inc)*MvPolynomial.X 0+MvPolynomial.C lift_g:=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
      rw[h1,h2,map_add,map_mul,hun_C,hun_C,hun_X,hH_un,hlift_un]
    · change unshift (forward2Gen H_sh lift_sh (MvPolynomial.X 1)) =
       forward2Gen H_g lift_g (MvPolynomial.X 1)
      have h1:forward2Gen H_sh lift_sh (MvPolynomial.X 1) =
        MvPolynomial.C (H_sh.map inc)*MvPolynomial.X 1 +
         MvPolynomial.C (H_sh.map inc).derivative*MvPolynomial.X 0+MvPolynomial.C lift_sh.derivative:=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
      have h2:forward2Gen H_g lift_g (MvPolynomial.X 1) =
        MvPolynomial.C (H_g.map inc)*MvPolynomial.X 1 +
         MvPolynomial.C (H_g.map inc).derivative*MvPolynomial.X 0+MvPolynomial.C lift_g.derivative:=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
      rw[h1,h2,map_add,map_add,map_mul,map_mul,hun_C,hun_C,hun_C,hun_X,hun_X,
       ←htay_deriv, ←htay_deriv,hH_un,hlift_un]
    · change unshift (forward2Gen H_sh lift_sh (MvPolynomial.X 2)) =
       forward2Gen H_g lift_g (MvPolynomial.X 2)
      have h1:forward2Gen H_sh lift_sh (MvPolynomial.X 2) =
        MvPolynomial.C (H_sh.map inc)*MvPolynomial.X 2 +
         MvPolynomial.C (H_sh.map inc).derivative*MvPolynomial.X 1 +
         MvPolynomial.C (hasse2 (H_sh.map inc))*MvPolynomial.X 0+MvPolynomial.C (hasse2 lift_sh):=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
      have h2:forward2Gen H_g lift_g (MvPolynomial.X 2) =
        MvPolynomial.C (H_g.map inc)*MvPolynomial.X 2 +
         MvPolynomial.C (H_g.map inc).derivative*MvPolynomial.X 1 +
         MvPolynomial.C (hasse2 (H_g.map inc))*MvPolynomial.X 0+MvPolynomial.C (hasse2 lift_g):=by
       change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2)=_;rw[MvPolynomial.eval₂Hom_X'];rfl
      rw[h1,h2,map_add,map_add,map_add,map_mul,map_mul,map_mul,hun_C,hun_C,hun_C,
       hun_C,hun_X,hun_X,hun_X, ←htay_deriv, ←htay_hasse2, ←htay_hasse2,hH_un,hlift_un]
 have hfinal:=map_dvd unshift hdvd_sh
 have hun_Xpow:unshift (MvPolynomial.C (Polynomial.X^Lpole:Polynomial (SeedFrac F))) =
   MvPolynomial.C ((Polynomial.X-Polynomial.C (inc α))^Lpole):=by
  dsimp only[unshift]
  rw[MvPolynomial.map_C]
  apply congrArg MvPolynomial.C
  change (Polynomial.taylorAlgHom (R:=SeedFrac F) (-(inc α))) (Polynomial.X^Lpole)=_
  rw[map_pow,Polynomial.taylorAlgHom_apply,Polynomial.taylor_X,map_neg,sub_eq_add_neg]
 rw[hun_Xpow] at hfinal
 change _∣(unshift.comp ((forward2Gen H_sh lift_sh).toRingHom.comp (shiftXGen α).toRingHom)) Q at hfinal
 rw[hunshift_comp] at hfinal
 exact hfinal
lemma genericBlock_splits_simple{h:ℕ}(hlo:0<h)(hhi:h<K1.p)
  (D:PoleData h)(i:Fin 2):
  ∃α:Fin h→GenericField,Function.Injective α ∧
   genericBlock D i= ∏t:Fin h,(Polynomial.X-Polynomial.C (α t)) ∧
   ∀t:Fin h,(genericBlock D i).eval (α t)=0:=by
 classical
 let H:=genericBlock D i
 have hmonic:H.Monic:=(movingBlock_degree hlo D i).monic.map _
 have hdeg:H.natDegree=h:=
  ((movingBlock_degree hlo D i).monic.natDegree_map _).trans (movingBlock_degree hlo D i).natDegree_eq
 have hsep:H.Separable:=by
  apply(Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed GenericField GenericField H H.derivative).mpr
  intro α
  by_cases he:H.eval α=0
  · exact Or.inr (deriv_eval_ne_zero hlo hhi D i he)
  · exact Or.inl (by simpa using he)
 let s:=H.roots.toFinset
 have hcard:Fintype.card s=h:=by
  rw[Fintype.card_coe,Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
   ←(IsAlgClosed.splits H).natDegree_eq_card_roots,hdeg]
 let e:Fin h ≃ s:=(Fintype.equivFinOfCardEq hcard).symm
 let α:Fin h→GenericField:=fun t=>(e t).val
 have hroot (t:Fin h):H.eval (α t)=0:=
  (Polynomial.mem_roots hmonic.ne_zero).mp (Multiset.mem_toFinset.mp (e t).property)
 refine⟨α,Subtype.val_injective.comp e.injective, ?_,hroot⟩
 rw[e.prod_comp (fun x=>Polynomial.X-Polynomial.C x.val)]
 rw[Finset.prod_coe_sort s (fun x=>Polynomial.X-Polynomial.C x)]
 have hs:s.val=H.roots:=(Multiset.toFinset_val _).trans (Polynomial.nodup_roots hsep).dedup
 simpa only[Finset.prod,hs] using (IsAlgClosed.splits H).eq_prod_roots_of_monic hmonic
lemma generic_centre_single{h:ℕ}(hlo:0<h)(D:PoleData h)(Crt:CRTLift D)
  (i:Fin 2)(α:GenericField)
  (hr:(genericBlock D i).eval α=0)
  (hb:((D.constant i).map constGeneric).eval α≠0):
  (liftAt genericPoint (blockLift hlo D Crt i).num (blockLift hlo D Crt i).den).eval
    (algebraMap GenericField (SeedFrac GenericField) α) =
   residue i (-((D.offset i).map constGeneric).eval α)
    (((D.constant i).map constGeneric).eval α)
    (((D.slope i).map constGeneric).eval α):=by
 let B:∀j:Fin 2,BlockLift D Crt j:=fun j=>blockLift hlo D Crt j
 have hsum:=generic_centre B i α hr hb
 rw[sum_other _ i,Polynomial.eval_add] at hsum
 have hoth0:(liftAt genericPoint (B (otherBlock i)).num (B (otherBlock i)).den).eval
   (algebraMap GenericField (SeedFrac GenericField) α)=0:=by
  let ev:=Polynomial.eval₂RingHom (seedEmbed genericPoint)
   (algebraMap GenericField (SeedFrac GenericField) α)
  have hcomp:(seedEmbed genericPoint).comp MvPolynomial.C =
    (algebraMap GenericField (SeedFrac GenericField)).comp genericPoint:=by
   apply RingHom.ext;intro x
   simp only[RingHom.comp_apply,seedEmbed,MvPolynomial.map_C]
   rw[IsScalarTower.algebraMap_apply GenericField (Seed GenericField) (SeedFrac GenericField),
    MvPolynomial.algebraMap_eq]
  have hzero:ev (K1_14_1_7_3.familyBlock D i)=0:=by
   change ((movingBlock D i).map MvPolynomial.C).eval₂ (seedEmbed genericPoint) _=0
   rw[←Polynomial.eval_map,Polynomial.map_map,hcomp, ←Polynomial.map_map,
    Polynomial.eval_map_apply,hr,map_zero]
  have hnot:ev (B (otherBlock i)).num=0:=by
   have he:=map_dvd ev (B (otherBlock i)).other_dvd
   rw[other_invol,hzero,zero_dvd_iff] at he;exact he
  rw[liftAt,Polynomial.smul_eq_C_mul,Polynomial.eval_mul,Polynomial.eval_C,
   Polynomial.eval_map]
  change _*ev (B (otherBlock i)).num=0
  rw[hnot,mul_zero]
 simpa[B,hoth0] using hsum
set_option maxSynthPendingDepth 16 in
private lemma linearEquiv_finrank_eq_of_injective{F:Type} [Field F]
  {V W:Type*} [AddCommGroup V][Module F V][AddCommGroup W][Module F W]
  [Module.Finite F V][Module.Finite F W]
  (f:V →ₗ[F] W)(hinj:Function.Injective f)(hdim:Module.finrank F V=Module.finrank F W):
  Function.Bijective f:=
 ⟨hinj,LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim |>.mp hinj⟩
set_option maxSynthPendingDepth 16 in
private lemma finrank_ker_add_rank_matrix{F:Type} [Field F]{m n:ℕ}(A:Matrix (Fin m) (Fin n) F):
  A.rank+Module.finrank F (LinearMap.ker A.mulVecLin)=n:=by
 have h:=A.mulVecLin.finrank_range_add_finrank_ker
 rw[Module.finrank_fin_fun] at h
 exact h
set_option maxSynthPendingDepth 16 in
theorem singleSlice_pole_codim_le_of_simple
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (D : PoleData h) (Crt : CRTLift D)
    (i : Fin 2) (B Lpole Dcap w t u g K_low : ℕ)
    (hK : ∀ (a b c' : GenericField), b ≠ 0 →
      K_low ≤ Module.finrank GenericField (SimplePoleKer GenericField i B Lpole Dcap w t u g a b c')) :
    Module.finrank L (SingleSeedSlice L i B (h * Lpole) Dcap w t u) ≤
      h * ((B + 1) * Lpole * triCount Dcap w t u - K_low) +
      Module.finrank L
        (SingleSeedSlice L i B (h * Lpole) Dcap w t u ⊓
          singleBlockPoleSpace Crt i Lpole g : Submodule L Source2) := by
  classical
  have hoth_ne : otherBlock i ≠ i := by fin_cases i <;> decide
  let BL : BlockLift D Crt i := blockLift hlo D Crt i
  let H_param : Polynomial Parameter := movingBlock D i
  let H_seed : Polynomial (Seed Parameter) := H_param.map MvPolynomial.C
  have hH_seed_monic : (H_seed ^ Lpole).Monic :=
    (((movingBlock_degree hlo D i).monic).map MvPolynomial.C).pow Lpole
  let BasisIdx : Finset ((Fin 3 →₀ ℕ) × ℕ × ℕ) :=
    (triSupportFinset Dcap w t u) ×ˢ ((Finset.range (h * Lpole)) ×ˢ (Finset.range (B + 1)))
  let basisParam (col : BasisIdx) : TrueSource2 Parameter :=
    MvPolynomial.monomial col.1.1
      (Polynomial.monomial col.1.2.1 (MvPolynomial.monomial (Finsupp.single i col.1.2.2) (1 : Parameter)))
  let basisField (F : Type) [Field F] (col : BasisIdx) : TrueSource2 F :=
    MvPolynomial.monomial col.1.1
      (Polynomial.monomial col.1.2.1 (MvPolynomial.monomial (Finsupp.single i col.1.2.2) (1 : F)))
  have hmap_basis (F : Type) [Field F] (φ : Parameter →+* F) (col : BasisIdx) :
      mapSourceRing φ (basisParam col) = basisField F col := by
    simp [mapSourceRing, basisParam, basisField]
  let outParam (r : Fin (g + 1)) (col : BasisIdx) : TrueSource2 Parameter :=
    modPolySource (H_seed ^ Lpole) (clearedFwd2 Dcap H_seed BL.num BL.den (sourceHasse2Ring i r.1 (basisParam col)))
  let RowIdx : Finset (Fin (g + 1) × (Fin 3 →₀ ℕ) × ℕ × Exponent) :=
    Finset.univ.biUnion fun r : Fin (g + 1) =>
      Finset.univ.biUnion fun col : BasisIdx =>
        (outParam r col).support.biUnion fun e =>
          ((outParam r col).coeff e).support.biUnion fun a =>
            (((outParam r col).coeff e).coeff a).support.image fun s => (r, e, a, s)
  let eCol : BasisIdx ≃ Fin BasisIdx.card := Fintype.equivFinOfCardEq (Fintype.card_coe BasisIdx)
  let eRow : RowIdx ≃ Fin RowIdx.card := Fintype.equivFinOfCardEq (Fintype.card_coe RowIdx)
  let M : Matrix (Fin RowIdx.card) (Fin BasisIdx.card) Parameter :=
    Matrix.of fun row col =>
      let r0 := (eRow.symm row).1
      sourceCoeff2 (outParam r0.1 (eCol.symm col)) r0.2.1 r0.2.2.1 r0.2.2.2
  have hker_iff (F : Type) [Field F] (φ : Parameter →+* F) (hden : MvPolynomial.map φ BL.den ≠ 0)
      (v : Fin BasisIdx.card → F) :
      (M.map φ).mulVecLin v = 0 ↔
        ∀ r ≤ g,
          (MvPolynomial.C (((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ Lpole) : JetPolys2 (SeedFrac F)) ∣
            forward2Gen (H_param.map φ) (liftAt φ BL.num BL.den)
              (sourceHasse2Gen i r (∑ col : Fin BasisIdx.card, v col • basisField F (eCol.symm col))) := by
    set P_F : TrueSource2 F := ∑ col : Fin BasisIdx.card, v col • basisField F (eCol.symm col)
    set H_F : Polynomial (Seed F) := H_seed.map (MvPolynomial.map φ)
    have hH_F_monic : (H_F ^ Lpole).Monic := by
      have hm := hH_seed_monic.map (MvPolynomial.map φ)
      rwa [Polynomial.map_pow] at hm
    have hmulVec_iff : (M.map φ).mulVecLin v = 0 ↔
        ∀ r : Fin (g + 1),
          ∑ col : Fin BasisIdx.card, v col • mapSourceRing φ (outParam r (eCol.symm col)) = 0 := by
      constructor
      · intro hv r
        apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a; apply MvPolynomial.ext; intro s
        change sourceCoeff2 (∑ col, v col • mapSourceRing φ (outParam r (eCol.symm col))) e a s = 0
        simp only [sourceCoeff2, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
          Polynomial.finsetSum_coeff, Polynomial.coeff_smul, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_smul, smul_eq_mul]
        by_cases hmem : (r, e, a, s) ∈ RowIdx
        · have hrow := congrFun hv (eRow ⟨(r, e, a, s), hmem⟩)
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
            Pi.zero_apply, M, Matrix.of_apply, Equiv.symm_apply_apply] at hrow
          rw [← hrow]
          apply Finset.sum_congr rfl; intro col _
          change v col * sourceCoeff2 (mapSourceRing φ (outParam r (eCol.symm col))) e a s =
            φ (sourceCoeff2 (outParam r (eCol.symm col)) e a s) * v col
          rw [coeff_mapSourceRing]; ring
        · apply Finset.sum_eq_zero; intro col _
          have h0 : sourceCoeff2 (outParam r (eCol.symm col)) e a s = 0 := by
            by_contra hnz
            apply hmem
            simp only [RowIdx, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
            refine ⟨r, eCol.symm col, e, MvPolynomial.mem_support_iff.mpr fun h => hnz (by simp [sourceCoeff2, h]),
              a, Polynomial.mem_support_iff.mpr fun h => hnz (by simp [sourceCoeff2, h]),
              s, MvPolynomial.mem_support_iff.mpr hnz, rfl⟩
          rw [show (((mapSourceRing φ (outParam r (eCol.symm col))).coeff e).coeff a).coeff s =
              sourceCoeff2 (mapSourceRing φ (outParam r (eCol.symm col))) e a s from rfl,
            coeff_mapSourceRing, h0, map_zero, mul_zero]
      · intro hsum
        funext row
        have hval := congrArg (fun X0 : TrueSource2 F =>
          sourceCoeff2 X0 (eRow.symm row).1.2.1 (eRow.symm row).1.2.2.1 (eRow.symm row).1.2.2.2)
          (hsum (eRow.symm row).1.1)
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
          Pi.zero_apply, M, Matrix.of_apply]
        simp only [sourceCoeff2, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
          Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul] at hval
        rw [show (((0 : TrueSource2 F).coeff _).coeff _).coeff _ = 0 from by simp] at hval
        rw [← hval]
        apply Finset.sum_congr rfl; intro col _
        change φ (sourceCoeff2 (outParam (eRow.symm row).1.1 (eCol.symm col)) _ _ _) * v col =
          v col * sourceCoeff2 (mapSourceRing φ (outParam (eRow.symm row).1.1 (eCol.symm col))) _ _ _
        rw [coeff_mapSourceRing]; ring
    rw [hmulVec_iff]
    have hstep (r : Fin (g + 1)) :
        (∑ col : Fin BasisIdx.card, v col • mapSourceRing φ (outParam r (eCol.symm col)) = 0) ↔
          (MvPolynomial.C (((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ Lpole) : JetPolys2 (SeedFrac F)) ∣
            forward2Gen (H_param.map φ) (liftAt φ BL.num BL.den) (sourceHasse2Gen i r.1 P_F) := by
      let toJet : TrueSource2 F →+* JetPolys2 (SeedFrac F) :=
        MvPolynomial.map (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F)))
      have htoJet_inj : Function.Injective toJet :=
        MvPolynomial.map_injective _ (Polynomial.map_injective _ (IsFractionRing.injective (Seed F) (SeedFrac F)))
      have hH_jet : (H_F ^ Lpole).map (algebraMap (Seed F) (SeedFrac F)) =
          ((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ Lpole := by
        rw [Polynomial.map_pow]
        congr 1
        simp only [H_F, H_seed, Polynomial.map_map]
        apply congrArg (fun ψ : Parameter →+* SeedFrac F => H_param.map ψ)
        apply RingHom.ext; intro x
        simp only [RingHom.comp_apply, MvPolynomial.map_C]
        rw [IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F), MvPolynomial.algebraMap_eq]
      have hterm_jet (col : Fin BasisIdx.card) :
          toJet (mapSourceRing φ (clearedFwd2 Dcap H_seed BL.num BL.den
              (sourceHasse2Ring i r.1 (basisParam (eCol.symm col))))) =
            MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)) *
              forward2Gen (H_param.map φ) (liftAt φ BL.num BL.den)
                (sourceHasse2Gen i r.1 (basisField F (eCol.symm col))) := by
        have hcomp : toJet.comp (mapSourceRing φ) = MvPolynomial.map (Polynomial.mapRingHom (seedEmbed φ)) := by
          apply MvPolynomial.ringHom_ext
          · intro p
            simp only [RingHom.comp_apply, toJet, mapSourceRing, MvPolynomial.map_C,
              Polynomial.coe_mapRingHom, Polynomial.map_map]; rfl
          · intro j; simp [toJet, mapSourceRing]
        rw [← RingHom.comp_apply, hcomp, map_clearedFwd2_eq φ Dcap H_param BL.num BL.den hden]
        · rw [map_sourceHasse2Ring, hmap_basis, sourceHasse2Ring_eq_gen]
        · intro e he
          have hmem := (eCol.symm col).2
          simp only [BasisIdx, Finset.mem_product, mem_triSupportFinset, TriSupport] at hmem
          by_cases heq : e = (eCol.symm col).1.1
          · subst heq; exact hmem.1.1
          · exfalso
            have h0 : (sourceHasse2Ring i r.1 (basisParam (eCol.symm col))).coeff e = 0 := by
              apply Polynomial.ext; intro a
              rw [coeff_sourceHasse2Ring]
              have : (basisParam (eCol.symm col)).coeff e = 0 := by
                simp [basisParam, MvPolynomial.coeff_monomial, Ne.symm heq]
              rw [this, Polynomial.coeff_zero, map_zero]
            exact MvPolynomial.mem_support_iff.mp he h0
      have hsum_mod :
          ∑ col : Fin BasisIdx.card, v col • mapSourceRing φ (outParam r (eCol.symm col)) =
            modPolySource (H_F ^ Lpole)
              (∑ col : Fin BasisIdx.card,
                v col • mapSourceRing φ (clearedFwd2 Dcap H_seed BL.num BL.den
                  (sourceHasse2Ring i r.1 (basisParam (eCol.symm col))))) := by
        have hmod_sum : ∀ (S : Finset (Fin BasisIdx.card)) (f : Fin BasisIdx.card → TrueSource2 F),
            modPolySource (H_F ^ Lpole) (∑ x ∈ S, f x) = ∑ x ∈ S, modPolySource (H_F ^ Lpole) (f x) := by
          intro S f; induction S using Finset.induction_on with
          | empty => simp [modPolySource]
          | insert x S hx ih => rw [Finset.sum_insert hx, modPolySource_add _ hH_F_monic, ih, Finset.sum_insert hx]
        rw [hmod_sum]
        apply Finset.sum_congr rfl; intro col _
        rw [modPolySource_smul _ hH_F_monic]
        congr 1
        dsimp only [outParam]
        rw [map_modPolySource φ (H_seed ^ Lpole) hH_seed_monic, Polynomial.map_pow]
      set W_F : TrueSource2 F :=
        ∑ col : Fin BasisIdx.card,
          v col • mapSourceRing φ (clearedFwd2 Dcap H_seed BL.num BL.den
            (sourceHasse2Ring i r.1 (basisParam (eCol.symm col))))
      have hW_jet : toJet W_F =
          MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)) *
            forward2Gen (H_param.map φ) (liftAt φ BL.num BL.den) (sourceHasse2Gen i r.1 P_F) := by
        have hsmul_toJet (c : F) (X0 : TrueSource2 F) : toJet (c • X0) = c • toJet X0 := by
          apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
          simp only [toJet, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
            MvPolynomial.coeff_smul, Polynomial.coeff_smul]
          rw [MvPolynomial.smul_eq_C_mul, map_mul, Algebra.smul_def]
          congr 1
        dsimp only [W_F, P_F]
        rw [map_sum, map_sum, map_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro col _
        rw [hsmul_toJet, hterm_jet, map_smul, map_smul, mul_smul_comm]
      rw [hsum_mod]
      have hdF_ne : seedEmbed φ BL.den ^ Dcap ≠ 0 :=
        pow_ne_zero Dcap (seedEmbed_ne_zero φ hden)
      constructor
      · intro hmod0
        have hdvd_W : (MvPolynomial.C (((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ Lpole) :
            JetPolys2 (SeedFrac F)) ∣ toJet W_F := by
          have hcoeff : ∀ e, ((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ Lpole ∣ (toJet W_F).coeff e := by
            intro e
            have he0 : W_F.coeff e %ₘ (H_F ^ Lpole) = 0 := by
              have := congrArg (fun X0 : TrueSource2 F => X0.coeff e) hmod0
              rwa [coeff_modPolySource _ hH_F_monic, AddMonoidAlgebra.coeff_zero] at this
            have hd := (Polynomial.modByMonic_eq_zero_iff_dvd hH_F_monic).mp he0
            have hm := map_dvd (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F))) hd
            simpa only [toJet, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, hH_jet] using hm
          let Hp := ((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ Lpole
          have hHp_monic : Hp.Monic := (((movingBlock_degree hlo D i).monic.map φ).map _).pow Lpole
          refine ⟨∑ e ∈ (toJet W_F).support, MvPolynomial.monomial e ((toJet W_F).coeff e /ₘ Hp), ?_⟩
          apply MvPolynomial.ext; intro e
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
          split_ifs with he
          · have hrem := (Polynomial.modByMonic_eq_zero_iff_dvd hHp_monic).mpr (hcoeff e)
            have hdiv := Polynomial.modByMonic_add_div ((toJet W_F).coeff e) Hp
            rw [hrem, zero_add] at hdiv; exact hdiv.symm
          · simp [show (toJet W_F).coeff e = 0 by simpa using he]
        rw [hW_jet] at hdvd_W
        obtain ⟨Q0, hQ0⟩ := hdvd_W
        refine ⟨MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)⁻¹) * Q0, ?_⟩
        have hmul := congrArg (fun X0 : JetPolys2 (SeedFrac F) =>
          MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)⁻¹) * X0) hQ0
        have hinv : (MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)⁻¹) : JetPolys2 (SeedFrac F)) *
            MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)) = 1 := by
          rw [← map_mul MvPolynomial.C, ← map_mul Polynomial.C, inv_mul_cancel₀ hdF_ne, map_one, map_one]
        calc forward2Gen (H_param.map φ) (liftAt φ BL.num BL.den) (sourceHasse2Gen i r.1 P_F)
            = 1 * forward2Gen (H_param.map φ) (liftAt φ BL.num BL.den) (sourceHasse2Gen i r.1 P_F) := (one_mul _).symm
          _ = MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)⁻¹) *
                (MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)) *
                  forward2Gen (H_param.map φ) (liftAt φ BL.num BL.den) (sourceHasse2Gen i r.1 P_F)) := by
              rw [← mul_assoc, hinv]
          _ = MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)⁻¹) *
                (MvPolynomial.C (((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ Lpole) * Q0) := hmul
          _ = _ := by ring
      · intro hdvd
        apply MvPolynomial.ext; intro e
        rw [coeff_modPolySource _ hH_F_monic, show (0 : TrueSource2 F).coeff e = 0 from by simp]
        apply Polynomial.map_injective (algebraMap (Seed F) (SeedFrac F))
          (IsFractionRing.injective (Seed F) (SeedFrac F))
        rw [Polynomial.map_zero, Polynomial.map_modByMonic _ hH_F_monic, hH_jet]
        have hHp_monic : (((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ Lpole).Monic :=
          (((movingBlock_degree hlo D i).monic.map φ).map _).pow Lpole
        apply (Polynomial.modByMonic_eq_zero_iff_dvd hHp_monic).mpr
        have hd2 : (MvPolynomial.C (((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ Lpole) :
            JetPolys2 (SeedFrac F)) ∣ toJet W_F := by
          rw [hW_jet]; exact dvd_mul_of_dvd_right hdvd _
        obtain ⟨Q0, hQ0⟩ := hd2
        have hc := congrArg (fun X0 : JetPolys2 (SeedFrac F) => X0.coeff e) hQ0
        rw [MvPolynomial.coeff_C_mul] at hc
        change ((toJet W_F).coeff e) = _ at hc
        change _ ∣ (toJet W_F).coeff e
        rw [hc]; exact dvd_mul_right _ _
    constructor
    · intro h r hr; exact (hstep ⟨r, by omega⟩).mp (h ⟨r, by omega⟩)
    · intro h r; exact (hstep r).mpr (h r.1 (by omega))
  let toSlice (F : Type) [Field F] : (Fin BasisIdx.card → F) →ₗ[F] SingleSeedSlice F i B (h * Lpole) Dcap w t u :=
    { toFun := fun v => ⟨∑ col : Fin BasisIdx.card, v col • basisField F (eCol.symm col), by
        refine Submodule.sum_mem _ fun col _ => Submodule.smul_mem _ _ ?_
        intro e a s hne
        have hx := (eCol.symm col).2
        simp only [BasisIdx, Finset.mem_product, mem_triSupportFinset, Finset.mem_range] at hx
        simp only [sourceCoeff2, basisField, MvPolynomial.coeff_monomial] at hne
        split_ifs at hne with h1
        · subst h1
          rw [Polynomial.coeff_monomial, Finsupp.single_apply] at hne
          split_ifs at hne with h2
          · subst h2
            rw [MvPolynomial.coeff_monomial] at hne
            split_ifs at hne with h3
            · subst h3; exact ⟨hx.1, hx.2.1, by simp; omega, Finsupp.single_eq_of_ne hoth_ne⟩
            · exact (hne rfl).elim
          · simp at hne
        · simp at hne⟩
      map_add' := fun v1 v2 => by
        apply Subtype.ext; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        apply Subtype.ext; simp [Finset.smul_sum, smul_smul] }
  have htoSlice_inj (F : Type) [Field F] : Function.Injective (toSlice F) := by
    intro v1 v2 hv
    funext col
    have hval := congrArg (fun P : SingleSeedSlice F i B (h * Lpole) Dcap w t u =>
      sourceCoeff2 P.1 (eCol.symm col).1.1 (eCol.symm col).1.2.1
        (Finsupp.single i (eCol.symm col).1.2.2)) hv
    have hcoeff (v : Fin BasisIdx.card → F) :
        sourceCoeff2 (toSlice F v).1 (eCol.symm col).1.1 (eCol.symm col).1.2.1
          (Finsupp.single i (eCol.symm col).1.2.2) = v col := by
      simp only [toSlice, LinearMap.coe_mk, AddHom.coe_mk, sourceCoeff2, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]
      rw [Finset.sum_eq_single col]
      · simp [basisField]
      · intro col' _ hne
        by_cases h1 : (eCol.symm col').1.1 = (eCol.symm col).1.1
        · by_cases h2 : (eCol.symm col').1.2.1 = (eCol.symm col).1.2.1
          · have h3 : Finsupp.single i (eCol.symm col').1.2.2 ≠ Finsupp.single i (eCol.symm col).1.2.2 := by
              intro heq
              have h3' := congrArg (fun f : Exponent => f i) heq
              simp only [Finsupp.single_eq_same] at h3'
              exact hne (eCol.symm.injective (Subtype.ext (Prod.ext h1 (Prod.ext h2 h3'))))
            simp [basisField, h1, h2, h3]
          · simp [basisField, h1, h2]
        · simp [basisField, h1]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    rw [hcoeff v1, hcoeff v2] at hval; exact hval
  have hBasis_card : BasisIdx.card = (B + 1) * (h * Lpole) * triCount Dcap w t u := by
    simp only [BasisIdx, Finset.card_product, card_triSupportFinset, Finset.card_range]; ring
  have htoSlice_bij (F : Type) [Field F] : Function.Bijective (toSlice F) := by
    haveI : Module.Finite F (SingleSeedSlice F i B (h * Lpole) Dcap w t u) :=
      (singleSeedSlice_finite_and_finrank F i B (h * Lpole) Dcap w t u).1
    refine ⟨htoSlice_inj F, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj (htoSlice_inj F), Module.finrank_fin_fun,
      (singleSeedSlice_finite_and_finrank F i B (h * Lpole) Dcap w t u).2, hBasis_card]
  have hspec_ker : Module.finrank L (LinearMap.ker (M.map specialPoint).mulVecLin) ≤
      Module.finrank L (SingleSeedSlice L i B (h * Lpole) Dcap w t u ⊓
        singleBlockPoleSpace Crt i Lpole g : Submodule L Source2) := by
    haveI : Module.Finite L (SingleSeedSlice L i B (h * Lpole) Dcap w t u) :=
      (singleSeedSlice_finite_and_finrank L i B (h * Lpole) Dcap w t u).1
    haveI : Module.Finite L (SingleSeedSlice L i B (h * Lpole) Dcap w t u ⊓
        singleBlockPoleSpace Crt i Lpole g : Submodule L Source2) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_left)
        (Submodule.inclusion_injective inf_le_left)
    let incl : LinearMap.ker (M.map specialPoint).mulVecLin →ₗ[L]
        (SingleSeedSlice L i B (h * Lpole) Dcap w t u ⊓
          singleBlockPoleSpace Crt i Lpole g : Submodule L Source2) :=
      { toFun := fun v => ⟨(toSlice L v.1).1, (toSlice L v.1).2, fun r hr => by
          have hv := (hker_iff L specialPoint BL.specialDen v.1).mp (LinearMap.mem_ker.mp v.2) r hr
          rw [movingBlock_spec, BL.specialLift, ← sourceHasse2_eq_gen] at hv
          exact hv⟩
        map_add' := fun x y => by
          apply Subtype.ext
          change (toSlice L (x.1 + y.1)).1 = (toSlice L x.1).1 + (toSlice L y.1).1
          rw [map_add]; rfl
        map_smul' := fun c x => by
          apply Subtype.ext
          change (toSlice L (c • x.1)).1 = c • (toSlice L x.1).1
          rw [map_smul]; rfl }
    have hinj : Function.Injective incl := fun x y hxy =>
      Subtype.ext (htoSlice_inj L (Subtype.ext (congrArg
        (fun z : (SingleSeedSlice L i B (h * Lpole) Dcap w t u ⊓
          singleBlockPoleSpace Crt i Lpole g : Submodule L Source2) => (z : Source2)) hxy)))
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hgen_ker : h * K_low ≤
      Module.finrank GenericField (LinearMap.ker (M.map genericPoint).mulVecLin) := by
    obtain ⟨α, hα_inj, hα_prod, hα_root⟩ := genericBlock_splits_simple hlo hhi D i
    let crtMap : SingleSeedSlice GenericField i B (h * Lpole) Dcap w t u →ₗ[GenericField]
        (Fin h → SingleSeedSlice GenericField i B Lpole Dcap w t u) :=
      LinearMap.pi fun t_idx =>
        { toFun := fun P => ⟨modXGen Lpole (shiftXGen (α t_idx) P.1), fun e a s hnz => by
            simp only [sourceCoeff2, coeff_modXGen] at hnz
            split_ifs at hnz with hlt
            ·
              have hne_coeff : (((shiftXGen (α t_idx) P.1).coeff e).coeff a).coeff s ≠ 0 := hnz
              have hP_supp : TriSupport Dcap w t u e ∧ s i ≤ B ∧ s (otherBlock i) = 0 := by
                have hP_e : ∃ b, sourceCoeff2 P.1 e b s ≠ 0 := by
                  by_contra h0; push Not at h0
                  apply hne_coeff
                  have hzero : ((Polynomial.taylor (MvPolynomial.C (α t_idx)) (P.1.coeff e)).coeff a).coeff s = 0 := by
                    rw [(P.1.coeff e).as_sum_support, map_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
                    apply Finset.sum_eq_zero; intro b _
                    have hmon : Polynomial.taylor (MvPolynomial.C (α t_idx)) (Polynomial.monomial b ((P.1.coeff e).coeff b)) =
                        Polynomial.C ((P.1.coeff e).coeff b) * (Polynomial.X + Polynomial.C (MvPolynomial.C (α t_idx))) ^ b := by
                      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.taylorAlgHom_apply,
                        map_mul, map_pow, Polynomial.taylorAlgHom_apply, Polynomial.taylorAlgHom_apply,
                        Polynomial.taylor_C, Polynomial.taylor_X]
                    rw [hmon, Polynomial.coeff_C_mul]
                    have hc_const : ∃ c0 : GenericField,
                        (((Polynomial.X + Polynomial.C (MvPolynomial.C (α t_idx) : Seed GenericField)) ^ b).coeff a) =
                          MvPolynomial.C c0 := by
                      rw [add_pow, Polynomial.finsetSum_coeff]
                      by_cases hab : a ≤ b
                      · refine ⟨(b.choose a : GenericField) * (α t_idx) ^ (b - a), ?_⟩
                        rw [Finset.sum_eq_single a]
                        · rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                            Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_C_zero,
                            ← map_pow MvPolynomial.C, ← MvPolynomial.C_eq_natCast, ← map_mul MvPolynomial.C]; ring_nf
                        · intro j _ hja
                          rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                            Polynomial.coeff_X_pow_mul']
                          split_ifs with hja'
                          · rw [Polynomial.coeff_C, if_neg (by omega)]
                          · rfl
                        · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
                      · refine ⟨0, ?_⟩
                        rw [map_zero]; apply Finset.sum_eq_zero; intro j hj
                        rw [Finset.mem_range] at hj
                        rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                          Polynomial.coeff_X_pow_mul', if_pos (by omega), Polynomial.coeff_C, if_neg (by omega)]
                    obtain ⟨c0, hc0⟩ := hc_const
                    rw [hc0, mul_comm, MvPolynomial.coeff_C_mul, show ((P.1.coeff e).coeff b).coeff s = 0 from h0 b, mul_zero]
                  exact hzero
                obtain ⟨b, hb⟩ := hP_e
                have hp := P.2 e b s hb
                exact ⟨hp.1, hp.2.2.1, hp.2.2.2⟩
              exact ⟨hP_supp.1, hlt, hP_supp.2.1, hP_supp.2.2⟩
            · simp at hnz⟩
          map_add' := fun P Q => by apply Subtype.ext; simp [map_add]
          map_smul' := fun c P => by apply Subtype.ext; simp [map_smul] }
    have hcrt_inj : Function.Injective crtMap := by
      rw [injective_iff_map_eq_zero]
      intro P hP
      apply Subtype.ext
      apply MvPolynomial.ext; intro e
      apply Polynomial.ext; intro a
      apply MvPolynomial.ext; intro s
      change sourceCoeff2 P.1 e a s = 0
      let f : Polynomial GenericField := (P.1.coeff e).map (MvPolynomial.eval₂Hom (RingHom.id GenericField) fun _ => 0)
      let coeffS : Polynomial (Seed GenericField) →ₗ[GenericField] Polynomial GenericField :=
        { toFun := fun q => ∑ b ∈ q.support, Polynomial.monomial b ((q.coeff b).coeff s)
          map_add' := fun q1 q2 => by
            apply Polynomial.ext; intro b
            simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply, Polynomial.coeff_add]
            rw [Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
            by_cases h1 : b ∈ q1.support <;> by_cases h2 : b ∈ q2.support <;> by_cases h12 : b ∈ (q1 + q2).support <;>
              simp_all [Polynomial.notMem_support_iff]
            have h0 := congrArg (fun p : Seed GenericField => p.coeff s) h12
            simpa [MvPolynomial.coeff_add] using h0.symm
          map_smul' := fun c q => by
            apply Polynomial.ext; intro b
            simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
              Polynomial.coeff_smul, RingHom.id_apply, smul_eq_mul]
            rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
            by_cases h1 : b ∈ q.support <;> by_cases h2 : b ∈ (c • q).support <;>
              simp_all [Polynomial.notMem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] }
      have hcoeffS_coeff (q : Polynomial (Seed GenericField)) (b : ℕ) :
          (coeffS q).coeff b = (q.coeff b).coeff s := by
        simp only [coeffS, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
          Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
        split_ifs with hb
        · rfl
        · rw [Polynomial.notMem_support_iff.mp hb]; simp
      set q0 : Polynomial GenericField := coeffS (P.1.coeff e)
      have hq0_deg : ∀ b, h * Lpole ≤ b → q0.coeff b = 0 := by
        intro b hb
        rw [hcoeffS_coeff]
        by_contra hnz
        exact not_lt_of_ge hb (P.2 e b s hnz).2.1
      have hdvd_each : ∀ t_idx : Fin h, (Polynomial.X - Polynomial.C (α t_idx)) ^ Lpole ∣ q0 := by
        intro t_idx
        have ht0 := congrFun hP t_idx
        have hmod0 : modXGen Lpole (shiftXGen (α t_idx) P.1) = 0 := congrArg Subtype.val ht0
        have htay_q0 : ∀ k < Lpole, (Polynomial.taylor (α t_idx) q0).coeff k = 0 := by
          intro k hk
          have hck := congrArg (fun X0 : TrueSource2 GenericField => ((X0.coeff e).coeff k).coeff s) hmod0
          simp only [coeff_modXGen, if_pos hk] at hck
          have h00 : (((0 : TrueSource2 GenericField).coeff e).coeff k).coeff s = 0 := by simp
          rw [h00] at hck
          have heq : (Polynomial.taylor (α t_idx) q0).coeff k =
              ((Polynomial.taylor (MvPolynomial.C (α t_idx)) (P.1.coeff e)).coeff k).coeff s := by
            have hcoeffS_tay : coeffS (Polynomial.taylor (MvPolynomial.C (α t_idx)) (P.1.coeff e)) =
                Polynomial.taylor (α t_idx) q0 := by
              have hmon (b : ℕ) (v : Seed GenericField) :
                  coeffS (Polynomial.taylor (MvPolynomial.C (α t_idx)) (Polynomial.monomial b v)) =
                    Polynomial.taylor (α t_idx) (coeffS (Polynomial.monomial b v)) := by
                apply Polynomial.ext; intro j
                rw [hcoeffS_coeff]
                have hm1 : Polynomial.taylor (MvPolynomial.C (α t_idx)) (Polynomial.monomial b v) =
                    Polynomial.C v * (Polynomial.X + Polynomial.C (MvPolynomial.C (α t_idx))) ^ b := by
                  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.taylorAlgHom_apply,
                    map_mul, map_pow, Polynomial.taylorAlgHom_apply, Polynomial.taylorAlgHom_apply,
                    Polynomial.taylor_C, Polynomial.taylor_X]
                have hm2 : coeffS (Polynomial.monomial b v) = Polynomial.monomial b (v.coeff s) := by
                  apply Polynomial.ext; intro l
                  rw [hcoeffS_coeff, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
                  by_cases hbl : b = l <;> simp [hbl]
                have hm3 : Polynomial.taylor (α t_idx) (Polynomial.monomial b (v.coeff s)) =
                    Polynomial.C (v.coeff s) * (Polynomial.X + Polynomial.C (α t_idx)) ^ b := by
                  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.taylorAlgHom_apply,
                    map_mul, map_pow, Polynomial.taylorAlgHom_apply, Polynomial.taylorAlgHom_apply,
                    Polynomial.taylor_C, Polynomial.taylor_X]
                rw [hm1, hm2, hm3, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
                  add_pow, add_pow, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
                by_cases hjb : j ≤ b
                · rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
                  · rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_C_zero,
                      ← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_C_zero,
                      ← map_pow MvPolynomial.C, ← MvPolynomial.C_eq_natCast, ← map_mul MvPolynomial.C,
                      mul_comm v, MvPolynomial.coeff_C_mul]; ring
                  · intro l _ hlj
                    rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul']
                    split_ifs <;> [rw [Polynomial.coeff_C, if_neg (by omega)]; rfl]
                  · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
                  · intro l _ hlj
                    rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul']
                    split_ifs <;> [rw [Polynomial.coeff_C, if_neg (by omega)]; rfl]
                  · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
                · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
                  · simp
                  · intro l hl; rw [Finset.mem_range] at hl
                    rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul', if_pos (by omega), Polynomial.coeff_C, if_neg (by omega)]
                  · intro l hl; rw [Finset.mem_range] at hl
                    rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul', if_pos (by omega), Polynomial.coeff_C, if_neg (by omega)]
              conv_lhs => rw [(P.1.coeff e).as_sum_support, map_sum, map_sum]
              conv_rhs => rw [show q0 = coeffS (P.1.coeff e) from rfl, (P.1.coeff e).as_sum_support, map_sum, map_sum]
              exact Finset.sum_congr rfl fun b _ => hmon b _
            rw [← hcoeffS_tay, hcoeffS_coeff]
          rw [heq]; exact hck
        have hdvd_X : Polynomial.X ^ Lpole ∣ Polynomial.taylor (α t_idx) q0 := by
          rw [Polynomial.X_pow_dvd_iff]; exact htay_q0
        have h1 := map_dvd (Polynomial.taylorAlgHom (R := GenericField) (-(α t_idx))).toRingHom hdvd_X
        simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.taylorAlgHom_apply,
          map_pow, Polynomial.taylor_X, map_neg, sub_eq_add_neg, Polynomial.taylor_taylor,
          neg_add_cancel, Polynomial.taylor_zero] using h1
      have hdvd_prod : (∏ t_idx : Fin h, (Polynomial.X - Polynomial.C (α t_idx)) ^ Lpole) ∣ q0 := by
        apply Finset.prod_dvd_of_coprime
        · intro t1 _ t2 _ hne
          apply IsCoprime.pow
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hne (hα_inj h))))
        · intro t_idx _; exact hdvd_each t_idx
      have hpow_prod : ∏ t_idx : Fin h, (Polynomial.X - Polynomial.C (α t_idx)) ^ Lpole =
          (∏ t_idx : Fin h, (Polynomial.X - Polynomial.C (α t_idx))) ^ Lpole := Finset.prod_pow _ _ _
      rw [hpow_prod, ← hα_prod] at hdvd_prod
      have hq0_zero : q0 = 0 := by
        by_contra hqne
        have hdeg_le : ((genericBlock D i) ^ Lpole).natDegree ≤ q0.natDegree :=
          Polynomial.natDegree_le_of_dvd hdvd_prod hqne
        have hdeg_H : ((genericBlock D i) ^ Lpole).natDegree = h * Lpole := by
          rw [Polynomial.natDegree_pow, ((movingBlock_degree hlo D i).monic.natDegree_map _).trans
            (movingBlock_degree hlo D i).natDegree_eq, mul_comm]
        have hlt : q0.natDegree < h * Lpole := by
          by_contra hge; push Not at hge
          exact Polynomial.leadingCoeff_ne_zero.mpr hqne (hq0_deg q0.natDegree hge)
        omega
      have hc := congrArg (fun f : Polynomial GenericField => f.coeff a) hq0_zero
      rwa [hcoeffS_coeff, Polynomial.coeff_zero] at hc
    have hcrt_bij : Function.Bijective crtMap := by
      haveI : Module.Finite GenericField (SingleSeedSlice GenericField i B (h * Lpole) Dcap w t u) :=
        (singleSeedSlice_finite_and_finrank GenericField i B (h * Lpole) Dcap w t u).1
      haveI : Module.Finite GenericField (SingleSeedSlice GenericField i B Lpole Dcap w t u) :=
        (singleSeedSlice_finite_and_finrank GenericField i B Lpole Dcap w t u).1
      apply linearEquiv_finrank_eq_of_injective crtMap hcrt_inj
      rw [(singleSeedSlice_finite_and_finrank GenericField i B (h * Lpole) Dcap w t u).2,
        Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, (singleSeedSlice_finite_and_finrank GenericField i B Lpole Dcap w t u).2]
      ring
    let K_at (t_idx : Fin h) : Submodule GenericField (SingleSeedSlice GenericField i B Lpole Dcap w t u) :=
      SimplePoleKer GenericField i B Lpole Dcap w t u g
        (-((D.offset i).map constGeneric).eval (α t_idx))
        (((D.constant i).map constGeneric).eval (α t_idx))
        (((D.slope i).map constGeneric).eval (α t_idx))
    let K_prod : Submodule GenericField (Fin h → SingleSeedSlice GenericField i B Lpole Dcap w t u) :=
      Submodule.pi Set.univ fun t_idx => K_at t_idx
    let crtEquiv := LinearEquiv.ofBijective crtMap hcrt_bij
    let sliceEquiv := LinearEquiv.ofBijective (toSlice GenericField) (htoSlice_bij GenericField)
    let K_pre : Submodule GenericField (Fin BasisIdx.card → GenericField) :=
      K_prod.comap (crtEquiv.toLinearMap.comp sliceEquiv.toLinearMap)
    have hK_le : K_pre ≤ LinearMap.ker (M.map genericPoint).mulVecLin := by
      intro v hv
      rw [LinearMap.mem_ker, hker_iff GenericField genericPoint (generic_den BL.specialDen) v]
      intro r hr
      set P_F := (toSlice GenericField v).1
      have hdvd_t (t_idx : Fin h) :
          (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap GenericField (SeedFrac GenericField) (α t_idx))) ^ Lpole :
              Polynomial (SeedFrac GenericField)) : JetPolys2 (SeedFrac GenericField)) ∣
            forward2Gen (genericBlock D i) (liftAt genericPoint BL.num BL.den) (sourceHasse2Gen i r P_F) := by
        have hker_mod := hv t_idx (Set.mem_univ _) r hr
        have hker_full : (MvPolynomial.C (Polynomial.X ^ Lpole : Polynomial (SeedFrac GenericField)) :
              JetPolys2 (SeedFrac GenericField)) ∣
            forward2Gen Polynomial.X
              (Polynomial.C (residue i (-((D.offset i).map constGeneric).eval (α t_idx))
                (((D.constant i).map constGeneric).eval (α t_idx))
                (((D.slope i).map constGeneric).eval (α t_idx))))
              (shiftXGen (α t_idx) (sourceHasse2Gen i r P_F)) := by
          rw [shiftXGen_sourceHasse2Gen]
          have hsub := dvd_sub_modXGen Lpole (shiftXGen (α t_idx) P_F)
          have hsub_hasse : (MvPolynomial.C (Polynomial.X ^ Lpole : Polynomial (Seed GenericField)) :
                TrueSource2 GenericField) ∣
              (sourceHasse2Gen i r (shiftXGen (α t_idx) P_F) -
                sourceHasse2Gen i r (modXGen Lpole (shiftXGen (α t_idx) P_F))) := by
            rw [← map_sub]
            obtain ⟨W0, hW0⟩ := hsub
            refine ⟨sourceHasse2Gen i r W0, ?_⟩
            apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
            rw [coeff_sourceHasse2Gen, hW0, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
              Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
            split_ifs
            · rw [coeff_sourceHasse2Gen]
            · rw [map_zero]
          have hsub_fwd := map_dvd (forward2Gen Polynomial.X
            (Polynomial.C (residue i (-((D.offset i).map constGeneric).eval (α t_idx))
              (((D.constant i).map constGeneric).eval (α t_idx))
              (((D.slope i).map constGeneric).eval (α t_idx))))).toRingHom hsub_hasse
          have hC_X : forward2Gen Polynomial.X
              (Polynomial.C (residue i (-((D.offset i).map constGeneric).eval (α t_idx))
                (((D.constant i).map constGeneric).eval (α t_idx))
                (((D.slope i).map constGeneric).eval (α t_idx))))
              (MvPolynomial.C (Polynomial.X ^ Lpole : Polynomial (Seed GenericField))) =
              MvPolynomial.C (Polynomial.X ^ Lpole) := by
            change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _) = _
            rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_mapRingHom,
              Polynomial.map_pow, Polynomial.map_X]
          change forward2Gen Polynomial.X
              (Polynomial.C (residue i (-((D.offset i).map constGeneric).eval (α t_idx))
                (((D.constant i).map constGeneric).eval (α t_idx))
                (((D.slope i).map constGeneric).eval (α t_idx))))
              (MvPolynomial.C (Polynomial.X ^ Lpole : Polynomial (Seed GenericField))) ∣
            forward2Gen Polynomial.X
              (Polynomial.C (residue i (-((D.offset i).map constGeneric).eval (α t_idx))
                (((D.constant i).map constGeneric).eval (α t_idx))
                (((D.slope i).map constGeneric).eval (α t_idx))))
              (sourceHasse2Gen i r (shiftXGen (α t_idx) P_F) -
                sourceHasse2Gen i r (modXGen Lpole (shiftXGen (α t_idx) P_F))) at hsub_fwd
          rw [hC_X, map_sub] at hsub_fwd
          have hcrt_val : ((crtEquiv.toLinearMap.comp sliceEquiv.toLinearMap) v t_idx).1 =
              modXGen Lpole (shiftXGen (α t_idx) P_F) := rfl
          rw [hcrt_val] at hker_mod
          have hadd := dvd_add hsub_fwd hker_mod
          simpa [sub_add_cancel] using hadd
        exact forward2Gen_factor_shift (α t_idx) Lpole (genericBlock D i)
          (liftAt genericPoint BL.num BL.den)
          (residue i (-((D.offset i).map constGeneric).eval (α t_idx))
            (((D.constant i).map constGeneric).eval (α t_idx))
            (((D.slope i).map constGeneric).eval (α t_idx)))
          (hα_root t_idx)
          (generic_centre_single hlo D Crt i (α t_idx) (hα_root t_idx)
            (constant_eval_ne_zero hlo D i (hα_root t_idx)))
          (sourceHasse2Gen i r P_F) hker_full
      have hprod_map : ((genericBlock D i).map (algebraMap GenericField (SeedFrac GenericField))) ^ Lpole =
          ∏ t_idx : Fin h, (Polynomial.X - Polynomial.C (algebraMap GenericField (SeedFrac GenericField) (α t_idx))) ^ Lpole := by
        rw [hα_prod, Polynomial.map_prod, ← Finset.prod_pow]
        apply Finset.prod_congr rfl; intro t_idx _
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      change (MvPolynomial.C (((genericBlock D i).map (algebraMap GenericField (SeedFrac GenericField))) ^ Lpole)) ∣ _
      rw [hprod_map, map_prod]
      apply Finset.prod_dvd_of_coprime
      · intro t1 _ t2 _ hne
        have hne' : algebraMap GenericField (SeedFrac GenericField) (α t1) ≠
            algebraMap GenericField (SeedFrac GenericField) (α t2) :=
          fun h => hne (hα_inj ((algebraMap GenericField (SeedFrac GenericField)).injective h))
        exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne'))).pow.map MvPolynomial.C
      · intro t_idx _; exact hdvd_t t_idx
    haveI : Module.Finite GenericField (SingleSeedSlice GenericField i B Lpole Dcap w t u) :=
      (singleSeedSlice_finite_and_finrank GenericField i B Lpole Dcap w t u).1
    haveI : Module.Finite GenericField (Fin h → SingleSeedSlice GenericField i B Lpole Dcap w t u) :=
      Module.Finite.pi
    have hK_dim : Module.finrank GenericField K_pre = Module.finrank GenericField K_prod := by
      let eAll := sliceEquiv.trans crtEquiv
      let eqvPre : K_pre ≃ₗ[GenericField] K_prod :=
        { toFun := fun x => ⟨eAll x.1, x.2⟩
          invFun := fun y => ⟨eAll.symm y.1, by
            change eAll (eAll.symm y.1) ∈ K_prod
            simpa using y.2⟩
          left_inv := fun x => Subtype.ext (eAll.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (eAll.apply_symm_apply y.1)
          map_add' := fun x y => Subtype.ext (map_add eAll x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul eAll c x.1) }
      exact eqvPre.finrank_eq
    have hKprod_dim : Module.finrank GenericField K_prod =
        ∑ t_idx : Fin h, Module.finrank GenericField (K_at t_idx) := by
      let eqv : K_prod ≃ₗ[GenericField] (∀ t_idx : Fin h, K_at t_idx) :=
        { toFun := fun x t_idx => ⟨x.1 t_idx, x.2 t_idx (Set.mem_univ _)⟩
          invFun := fun f => ⟨fun t_idx => (f t_idx).1, fun t_idx _ => (f t_idx).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have : ∀ t_idx : Fin h, Module.Finite GenericField (K_at t_idx) := fun t_idx =>
        Module.Finite.of_injective (K_at t_idx).subtype Subtype.val_injective
      rw [eqv.finrank_eq, Module.finrank_pi_fintype]
    have hsum_ge : h * K_low ≤
        ∑ t_idx : Fin h, Module.finrank GenericField (K_at t_idx) := by
      calc h * K_low
          = ∑ _t_idx : Fin h, K_low := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ t_idx : Fin h, Module.finrank GenericField (K_at t_idx) :=
            Finset.sum_le_sum fun t_idx _ =>
              hK _ _ _ (constant_eval_ne_zero hlo D i (hα_root t_idx))
    have hle_ker : Module.finrank GenericField K_pre ≤
        Module.finrank GenericField (LinearMap.ker (M.map genericPoint).mulVecLin) :=
      Submodule.finrank_mono hK_le
    omega
  have hrank_le : (M.map specialPoint).rank ≤ (M.map genericPoint).rank :=
    K1_14_1_7.specialization_rank_le M
  have hspec_rn := finrank_ker_add_rank_matrix (M.map specialPoint)
  have hgen_rn := finrank_ker_add_rank_matrix (M.map genericPoint)
  have hslice_dim := (singleSeedSlice_finite_and_finrank L i B (h * Lpole) Dcap w t u).2
  have hle_sub : K_low ≤ (B + 1) * Lpole * triCount Dcap w t u := by
    have h1 : h * K_low ≤ h * ((B + 1) * Lpole * triCount Dcap w t u) := by
      have : BasisIdx.card = h * ((B + 1) * Lpole * triCount Dcap w t u) := by rw [hBasis_card]; ring
      omega
    exact Nat.le_of_mul_le_mul_left h1 hlo
  have hmul_sub : h * ((B + 1) * Lpole * triCount Dcap w t u - K_low) =
      BasisIdx.card - h * K_low := by
    rw [Nat.mul_sub, hBasis_card]; congr 1; ring
  omega
set_option maxSynthPendingDepth 16 in
theorem singleSlice_pole_codim_le
  {h:ℕ}(hlo:0<h)(hhi:h<K1.p)(D:PoleData h)(Crt:CRTLift D)
  (i:Fin 2)(B Lpole Dcap w t u g:ℕ):
  Module.finrank L (SingleSeedSlice L i B (h*Lpole) Dcap w t u) ≤
   h*((B+1)*Lpole*triCount Dcap w t u -
    ((B+1)*pluckerU Dcap w t u Lpole g-pluckerG Dcap w t u Lpole g)) +
   Module.finrank L
    (SingleSeedSlice L i B (h*Lpole) Dcap w t u ⊓
     singleBlockPoleSpace Crt i Lpole g:Submodule L Source2):=
 singleSlice_pole_codim_le_of_simple hlo hhi D Crt i B Lpole Dcap w t u g
  ((B+1)*pluckerU Dcap w t u Lpole g-pluckerG Dcap w t u Lpole g)
  (fun a b c' hb=>simple_pole_kernel_finrank_ge GenericField i B Lpole Dcap w t u g a b c' hb)
set_option maxSynthPendingDepth 16 in
theorem singleBlockPole_codim_le
  {h:ℕ}(hlo:0<h)(hhi:h<K1.p)(D:PoleData h)(Crt:CRTLift D)
  (i:Fin 2)(Lpole Dcap w t u g A₀ A₁:ℕ)
  {U:Submodule L Source2} [Module.Finite L U]
  (hU:U≤TriRectAmbient Dcap w t u A₀ A₁):
  let A_act:=if i=0 then A₀ else A₁
  let A_oth:=if i=0 then A₁ else A₀
  Module.finrank L U ≤
   (A_oth+1)*h*((A_act+1)*Lpole*triCount Dcap w t u -
    ((A_act+1)*pluckerU Dcap w t u Lpole g-pluckerG Dcap w t u Lpole g)) +
   Module.finrank L (U⊓singleBlockPoleSliceSpace Crt i Lpole g:Submodule L Source2):=by
 classical
 dsimp only
 set A_act:=if i=0 then A₀ else A₁
 set A_oth:=if i=0 then A₁ else A₀
 have hrect_bounds (s:Exponent) (hs:RectParam A₀ A₁ s):s i≤A_act∧s (otherBlock i)≤A_oth:=by
  fin_cases i
  · simpa[A_act,A_oth,otherBlock,RectParam] using hs
  · simp only[A_act,A_oth,otherBlock,RectParam] at hs ⊢;exact⟨hs.2,hs.1⟩
 let H_pow:Polynomial SeedPoly:=((D.block i).map MvPolynomial.C)^Lpole
 have hH_pow_monic:H_pow.Monic:=((D.monic i).map MvPolynomial.C).pow Lpole
 have hH_pow_deg:H_pow.natDegree=h*Lpole:=by
  rw[Polynomial.natDegree_pow,((D.monic i).natDegree_map MvPolynomial.C).trans (D.degree i),mul_comm]
 let Slice:=SingleSeedSlice L i A_act (h*Lpole) Dcap w t u
 let KerSlice:Submodule L Slice:=
  (Slice⊓singleBlockPoleSpace Crt i Lpole g:Submodule L Source2).comap Slice.subtype
 let sliceMap (m:Fin (A_oth+1)):U →ₗ[L] Slice:=
  { toFun:=fun P=>⟨modPolySource H_pow (otherSlice i m.1 P.1),fun e a s hnz=>by
     rw[sourceCoeff2,coeff_modPolySource H_pow hH_pow_monic] at hnz
     have ha:a<h*Lpole:=by
      by_contra hge;push Not at hge
      apply hnz
      have hlt:=Polynomial.degree_modByMonic_lt ((otherSlice i m.1 P.1).coeff e) hH_pow_monic
      have h0:((otherSlice i m.1 P.1).coeff e %ₘ H_pow).coeff a=0:=by
       by_cases hm0:(otherSlice i m.1 P.1).coeff e %ₘ H_pow=0
       · simp[hm0]
       · apply Polynomial.coeff_eq_zero_of_natDegree_lt
         rw[Polynomial.degree_eq_natDegree hm0,Polynomial.degree_eq_natDegree hH_pow_monic.ne_zero,
          hH_pow_deg] at hlt
         have hlt':((otherSlice i m.1 P.1).coeff e %ₘ H_pow).natDegree<h*Lpole:=by
          exact_mod_cast hlt
         omega
      rw[h0,MvPolynomial.coeff_zero];rfl
     have hP_e:TriSupport Dcap w t u e:=by
      by_contra hnot
      apply hnz
      have he0:(otherSlice i m.1 P.1).coeff e=0:=by
       apply Polynomial.ext;intro b;apply MvPolynomial.ext;intro u0
       change coeffAt2 (otherSlice i m.1 P.1) e b u0=0
       rw[coeffAt2_otherSlice]
       split_ifs
       · exact hU P.2 e b _ (fun hc=>hnot hc.1)
       · rfl
      rw[he0,Polynomial.zero_modByMonic,Polynomial.coeff_zero,MvPolynomial.coeff_zero];rfl
     have hs_ok:s i≤A_act∧s (otherBlock i)=0:=by
      by_contra hnot
      apply hnz
      have hzero_coeff (q:Polynomial SeedPoly) (hq:∀b,(q.coeff b).coeff s=0):
        ((q %ₘ H_pow).coeff a).coeff s=0:=by
       let evS:Polynomial SeedPoly →ₗ[L] Polynomial L:=
        { toFun:=fun r=> ∑b∈r.support,Polynomial.monomial b ((r.coeff b).coeff s)
          map_add':=fun r1 r2=>by
           apply Polynomial.ext;intro b
           have hterm (r:Polynomial SeedPoly):
             (∑x∈r.support,Polynomial.monomial x ((r.coeff x).coeff s)).coeff b=(r.coeff b).coeff s:=by
            rw[Polynomial.finsetSum_coeff]
            simp_rw [Polynomial.coeff_monomial,Finsupp.single_apply]
            rw[Finset.sum_ite_eq']
            split_ifs with hb
            · rfl
            · rw[Polynomial.notMem_support_iff.mp hb,show(0:SeedPoly).coeff s=0 from by simp]
           rw[Polynomial.coeff_add,hterm (r1+r2),hterm r1,hterm r2,
            Polynomial.coeff_add,MvPolynomial.coeff_add]
          map_smul':=fun c r=>by
           apply Polynomial.ext;intro b
           have hterm (q0:Polynomial SeedPoly):
             (∑x∈q0.support,Polynomial.monomial x ((q0.coeff x).coeff s)).coeff b=(q0.coeff b).coeff s:=by
            rw[Polynomial.finsetSum_coeff]
            simp_rw [Polynomial.coeff_monomial,Finsupp.single_apply]
            rw[Finset.sum_ite_eq']
            split_ifs with hb
            · rfl
            · rw[Polynomial.notMem_support_iff.mp hb,show(0:SeedPoly).coeff s=0 from by simp]
           rw[RingHom.id_apply,Polynomial.coeff_smul,hterm (c•r),hterm r,
            Polynomial.coeff_smul,MvPolynomial.coeff_smul] }
       have hevS_coeff (r:Polynomial SeedPoly) (b:ℕ):(evS r).coeff b=(r.coeff b).coeff s:=by
        simp only[evS,LinearMap.coe_mk,AddHom.coe_mk,Polynomial.finsetSum_coeff,
         Polynomial.coeff_monomial,Finsupp.single_apply,Finset.sum_ite_eq']
        split_ifs with hb
        · rfl
        · rw[Polynomial.notMem_support_iff.mp hb,MvPolynomial.coeff_zero];rfl
       have hevS_mul (pL:Polynomial L) (r:Polynomial SeedPoly):
         evS (pL.map MvPolynomial.C*r)=pL*evS r:=by
        apply Polynomial.ext;intro b
        rw[hevS_coeff,Polynomial.coeff_mul,Polynomial.coeff_mul,MvPolynomial.coeff_sum]
        apply Finset.sum_congr rfl;rintro ⟨b1,b2⟩ _
        rw[Polynomial.coeff_map,MvPolynomial.coeff_C_mul,hevS_coeff]
       have hdiv:=Polynomial.modByMonic_add_div q H_pow
       have hev_div:=congrArg evS hdiv
       have hH_eq:H_pow=(D.block i^Lpole).map MvPolynomial.C:=by
        simp[H_pow,Polynomial.map_pow]
       have hmul_div:evS (H_pow*(q /ₘ H_pow))=D.block i^Lpole*evS (q /ₘ H_pow):=by
        rw[hH_eq,hevS_mul]
       rw[map_add,hmul_div] at hev_div
       have hq0:evS q=0:=by apply Polynomial.ext;intro b;rw[hevS_coeff,hq b,Polynomial.coeff_zero]
       rw[hq0] at hev_div
       have hdvd:D.block i^Lpole∣evS (q %ₘ H_pow):=
        ⟨-(evS (q /ₘ H_pow)),by linear_combination hev_div⟩
       have hdeg_lt:(evS (q %ₘ H_pow)).degree<(D.block i^Lpole).degree:=by
        by_cases hz:evS (q %ₘ H_pow)=0
        · rw[hz,Polynomial.degree_zero,
           Polynomial.degree_eq_natDegree (pow_ne_zero _ (D.monic i).ne_zero)]
          exact WithBot.bot_lt_coe _
        · rw[Polynomial.degree_eq_natDegree hz,
           Polynomial.degree_eq_natDegree (pow_ne_zero _ (D.monic i).ne_zero),
           Polynomial.natDegree_pow,D.degree i]
          have hlt':(evS (q %ₘ H_pow)).natDegree<h*Lpole:=by
           by_contra hge;push Not at hge
           have hlc:=Polynomial.leadingCoeff_ne_zero.mpr hz
           rw[Polynomial.leadingCoeff,hevS_coeff] at hlc
           have hltm:=Polynomial.degree_modByMonic_lt q hH_pow_monic
           by_cases hm0:q %ₘ H_pow=0
           · simp[hm0] at hlc
           · rw[Polynomial.degree_eq_natDegree hm0,
              Polynomial.degree_eq_natDegree hH_pow_monic.ne_zero,hH_pow_deg] at hltm
             have hlt_nat:(q %ₘ H_pow).natDegree<h*Lpole:=by exact_mod_cast hltm
             rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),MvPolynomial.coeff_zero] at hlc
             exact hlc rfl
          have hcomm:h*Lpole=Lpole*h:=mul_comm _ _
          exact_mod_cast (by omega:(evS (q %ₘ H_pow)).natDegree<Lpole*h)
       have hrem0:evS (q %ₘ H_pow)=0:=Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg_lt
       simpa[hevS_coeff] using congrArg (fun r:Polynomial L=>r.coeff a) hrem0
      apply hzero_coeff
      intro b
      change coeffAt2 (otherSlice i m.1 P.1) e b s=0
      rw[coeffAt2_otherSlice]
      split_ifs with hs0
      · apply hU P.2 e b (s+Finsupp.single (otherBlock i) m.1)
        intro hc
        have hbd:=hrect_bounds _ hc.2
        have hsi:(s+Finsupp.single (otherBlock i) m.1) i=s i:=by
         have hne:i≠otherBlock i:=by fin_cases i<;>decide
         simp[Finsupp.single_eq_of_ne hne]
        rw[hsi] at hbd
        exact hnot ⟨hbd.1,hs0⟩
      · rfl
     exact⟨hP_e,ha,hs_ok.1,hs_ok.2⟩⟩
    map_add':=fun P Q=>by
     apply Subtype.ext
     change modPolySource H_pow (otherSlice i m.1 (P.1+Q.1)) =
      modPolySource H_pow (otherSlice i m.1 P.1)+modPolySource H_pow (otherSlice i m.1 Q.1)
     rw[map_add,modPolySource_add _ hH_pow_monic]
    map_smul':=fun c P=>by
     apply Subtype.ext
     change modPolySource H_pow (otherSlice i m.1 (c•P.1)) =
      c•modPolySource H_pow (otherSlice i m.1 P.1)
     rw[map_smul,modPolySource_smul _ hH_pow_monic] }
 let Φ:U →ₗ[L] (Fin (A_oth+1)→ Slice ⧸ KerSlice):=
  LinearMap.pi fun m=>KerSlice.mkQ.comp (sliceMap m)
 have hker_le:Module.finrank L (LinearMap.ker Φ) ≤
   Module.finrank L (U⊓singleBlockPoleSliceSpace Crt i Lpole g:Submodule L Source2):=by
  haveI:Module.Finite L (U⊓singleBlockPoleSliceSpace Crt i Lpole g:Submodule L Source2):=
   Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  let incl:LinearMap.ker Φ →ₗ[L]
    (U⊓singleBlockPoleSliceSpace Crt i Lpole g:Submodule L Source2):=
   { toFun:=fun x=>⟨x.1.1,x.1.2,fun m=>by
      by_cases hm:m≤A_oth
      · have hq0:=congrFun (LinearMap.mem_ker.mp x.2) ⟨m,by omega⟩
        have hmem:sliceMap ⟨m,by omega⟩ x.1∈KerSlice:=(Submodule.Quotient.mk_eq_zero _).mp hq0
        have hmod_pole:modPolySource H_pow (otherSlice i m x.1.1)∈singleBlockPoleSpace Crt i Lpole g:=
         hmem.2
        intro r hr
        have hdiff_dvd:(MvPolynomial.C H_pow:Source2) ∣
          (otherSlice i m x.1.1-modPolySource H_pow (otherSlice i m x.1.1)):=by
         refine⟨∑e∈(otherSlice i m x.1.1).support,
          MvPolynomial.monomial e (((otherSlice i m x.1.1).coeff e) /ₘ H_pow), ?_⟩
         apply MvPolynomial.ext;intro e
         rw[MvPolynomial.coeff_sub,coeff_modPolySource H_pow hH_pow_monic,
          MvPolynomial.coeff_C_mul,MvPolynomial.coeff_sum]
         simp only[MvPolynomial.coeff_monomial,Finset.sum_ite_eq',MvPolynomial.mem_support_iff]
         split_ifs with he
         · have hdiv:=Polynomial.modByMonic_add_div ((otherSlice i m x.1.1).coeff e) H_pow
           linear_combination -hdiv
         · have hz:(otherSlice i m x.1.1).coeff e=0:=by simpa using he
           rw[hz,Polynomial.zero_modByMonic,sub_zero,mul_zero]
        have hdiff_hasse:(MvPolynomial.C H_pow:Source2) ∣
          (sourceHasse2 i r (otherSlice i m x.1.1) -
           sourceHasse2 i r (modPolySource H_pow (otherSlice i m x.1.1))):=by
         rw[←map_sub]
         obtain⟨Q0,hQ0⟩:=hdiff_dvd
         refine⟨sourceHasse2 i r Q0, ?_⟩
         apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
         rw[sourceHasse2_eq_gen,sourceHasse2_eq_gen,coeff_sourceHasse2Gen,hQ0,
          MvPolynomial.coeff_C_mul,MvPolynomial.coeff_C_mul,
          show H_pow=(D.block i^Lpole).map MvPolynomial.C from by simp[H_pow,Polynomial.map_pow],
          Polynomial.coeff_mul,Polynomial.coeff_mul,map_sum]
         apply Finset.sum_congr rfl;rintro ⟨a1,a2⟩ _
         rw[Polynomial.coeff_map, ←MvPolynomial.smul_eq_C_mul, ←MvPolynomial.smul_eq_C_mul,
          map_smul,coeff_sourceHasse2Gen]
        have hdiff_fwd:=map_dvd (forward2Gen (D.block i) (singleLift i Crt)).toRingHom hdiff_hasse
        have hC_H:forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.C H_pow) =
          MvPolynomial.C (((D.block i).map (algebraMap L SeedField))^Lpole):=by
         change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C H_pow)=_
         rw[MvPolynomial.eval₂Hom_C,RingHom.comp_apply,Polynomial.coe_mapRingHom]
         congr 1;simp only[H_pow,Polynomial.map_pow,Polynomial.map_map]
         congr 1
        change forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.C H_pow)∣ _ at hdiff_fwd
        rw[hC_H,map_sub] at hdiff_fwd
        simpa[sub_add_cancel] using dvd_add hdiff_fwd (hmod_pole r hr)
      ·
       have hzero:otherSlice i m x.1.1=0:=by
        apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a;apply MvPolynomial.ext;intro s
        change coeffAt2 (otherSlice i m x.1.1) e a s=0
        rw[coeffAt2_otherSlice]
        split_ifs with hs0
        · apply hU x.1.2 e a (s+Finsupp.single (otherBlock i) m)
          intro hc
          have hbd:=(hrect_bounds _ hc.2).2
          simp[hs0] at hbd;omega
        · rfl
       rw[hzero];exact Submodule.zero_mem _⟩
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl }
  have hinj:Function.Injective incl:=fun x y hxy=>
   Subtype.ext (Subtype.ext (congrArg (fun z:(U⊓singleBlockPoleSliceSpace Crt i Lpole g:Submodule L Source2)=>(z:Source2)) hxy))
  exact LinearMap.finrank_le_finrank_of_injective hinj
 haveI:Module.Finite L Slice:=(singleSeedSlice_finite_and_finrank L i A_act (h*Lpole) Dcap w t u).1
 have hquot_le:Module.finrank L (Slice ⧸ KerSlice) ≤
   h*((A_act+1)*Lpole*triCount Dcap w t u -
    ((A_act+1)*pluckerU Dcap w t u Lpole g-pluckerG Dcap w t u Lpole g)):=by
  have hadd:=Submodule.finrank_quotient_add_finrank KerSlice
  have hker_eq:Module.finrank L KerSlice =
    Module.finrank L (Slice⊓singleBlockPoleSpace Crt i Lpole g:Submodule L Source2):=by
   let eqv:KerSlice ≃ₗ[L] (Slice⊓singleBlockPoleSpace Crt i Lpole g:Submodule L Source2):=
    { toFun:=fun x=>⟨x.1.1,x.1.2,x.2.2⟩
      invFun:=fun x=>⟨⟨x.1,x.2.1⟩,x.2⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl }
   exact eqv.finrank_eq
  have hcodim:Module.finrank L Slice ≤
    h*((A_act+1)*Lpole*triCount Dcap w t u -
     ((A_act+1)*pluckerU Dcap w t u Lpole g-pluckerG Dcap w t u Lpole g)) +
    Module.finrank L (Slice⊓singleBlockPoleSpace Crt i Lpole g:Submodule L Source2):=
   singleSlice_pole_codim_le hlo hhi D Crt i A_act Lpole Dcap w t u g
  rw[hker_eq] at hadd
  omega
 haveI:Module.Finite L (Slice ⧸ KerSlice):=Module.Finite.of_surjective KerSlice.mkQ (Submodule.mkQ_surjective _)
 have htarget:Module.finrank L (Fin (A_oth+1)→ Slice ⧸ KerSlice) ≤
   (A_oth+1)*h*((A_act+1)*Lpole*triCount Dcap w t u -
    ((A_act+1)*pluckerU Dcap w t u Lpole g-pluckerG Dcap w t u Lpole g)):=by
  rw[Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
   mul_assoc]
  exact Nat.mul_le_mul_left (A_oth+1) hquot_le
 have hnull:=Φ.finrank_range_add_finrank_ker
 have hrange:=(LinearMap.range Φ).finrank_le.trans htarget
 omega
def triWeightedEligible(D w t u A₀ A₁ k W:ℕ)(e:Fin 3 →₀ ℕ)(a:ℕ)(s:Exponent):Prop:=
 TriSupport D w t u e∧RectParam A₀ A₁ s∧a+grade2 e*k<W+jetOrder2 e
instance instDecidableTriWeightedEligible (D w t u A₀ A₁ k W:ℕ) (e:Fin 3 →₀ ℕ) (a:ℕ) (s:Exponent):
  Decidable (triWeightedEligible D w t u A₀ A₁ k W e a s):=by
 unfold triWeightedEligible;infer_instance
def TriWeightedAmbient(D w t u A₀ A₁ k W:ℕ):Submodule L Source2 where
 carrier:={P | ∀e a s, ¬ triWeightedEligible D w t u A₀ A₁ k W e a s→coeffAt2 P e a s=0}
 zero_mem':=fun _ _ _ _=>Koala6971.Order2.coeffAt2_zero ..
 add_mem':=fun {P Q} hP hQ e a s hne=>by
  rw[Koala6971.Order2.coeffAt2_add,hP e a s hne,hQ e a s hne,add_zero]
 smul_mem':=fun c {P} hP e a s hne=>by
  rw[Koala6971.Order2.coeffAt2_smul,hP e a s hne,mul_zero]
lemma triWeightedAmbient_le_rect(D w t u A₀ A₁ k W:ℕ):
  TriWeightedAmbient D w t u A₀ A₁ k W≤TriRectAmbient D w t u A₀ A₁:=
 fun _ hP e a s hnot=>hP e a s fun hel=>hnot ⟨hel.1,hel.2.1⟩
set_option maxSynthPendingDepth 16 in
lemma triWeightedAmbient_finite_and_finrank(D w t u A₀ A₁ k W:ℕ):
  Module.Finite L (TriWeightedAmbient D w t u A₀ A₁ k W) ∧
   ((A₀+1)*(A₁+1):ℤ) *
    ((W:ℤ)*triCount D w t u-(k:ℤ)*triDegreeSum D w t u+triIndexSum D w t u) ≤
   (Module.finrank L (TriWeightedAmbient D w t u A₀ A₁ k W):ℤ):=by
 classical
 let RectSet:Finset Exponent:=
  ((Finset.range (A₀+1)) ×ˢ (Finset.range (A₁+1))).map
   ⟨fun p=>Finsupp.equivFunOnFinite.symm ![p.1,p.2],by
    intro p₁ p₂ h
    have h0:=congrArg (fun f:Exponent=>f 0) h
    have h1:=congrArg (fun f:Exponent=>f 1) h
    ext<;>simpa using (by first | exact h0 | exact h1)⟩
 have hRect_mem (s:Exponent):s∈RectSet↔RectParam A₀ A₁ s:=by
  simp only[RectSet,Finset.mem_map,Finset.mem_product,Finset.mem_range,
   Function.Embedding.coeFn_mk,RectParam]
  constructor
  · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩;simp;omega
  · rintro ⟨h0,h1⟩;refine⟨(s 0,s 1),⟨by omega,by omega⟩, ?_⟩
    ext j;fin_cases j<;>simp
 let IdxSet:Finset ((Fin 3 →₀ ℕ)×ℕ×Exponent):=
  (triSupportFinset D w t u).biUnion fun e=>
   (Finset.range (W+jetOrder2 e-grade2 e*k)).biUnion fun a=>
    RectSet.image fun s=>(e,a,s)
 have hIdx_mem (e:Fin 3 →₀ ℕ) (a:ℕ) (s:Exponent):
   (e,a,s)∈IdxSet↔triWeightedEligible D w t u A₀ A₁ k W e a s:=by
  simp only[IdxSet,Finset.mem_biUnion,Finset.mem_image,mem_triSupportFinset,Finset.mem_range,
   hRect_mem,triWeightedEligible]
  constructor
  · rintro ⟨e',he',a',ha',s',hs',h⟩
    rcases Prod.mk.inj h with ⟨rfl,h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl,rfl⟩
    exact⟨he',hs',by omega⟩
  · rintro ⟨he,hs,hlt⟩
    exact⟨e,he,a,by omega,s,hs,rfl⟩
 let bFun:IdxSet→TriWeightedAmbient D w t u A₀ A₁ k W:=fun x=>
  ⟨MvPolynomial.monomial x.1.1 (Polynomial.monomial x.1.2.1 (MvPolynomial.monomial x.1.2.2 (1:L))),
   fun e a s hnot=>by
    simp only[coeffAt2,MvPolynomial.coeff_monomial]
    split_ifs with h1
    · subst h1;rw[Polynomial.coeff_monomial,Finsupp.single_apply]
      split_ifs with h2
      · subst h2;rw[MvPolynomial.coeff_monomial]
        split_ifs with h3
        · subst h3;exfalso;exact hnot ((hIdx_mem _ _ _).mp x.2)
        · rfl
      · simp
    · simp⟩
 have hli:LinearIndependent L bFun:=by
  rw[Fintype.linearIndependent_iff]
  intro c hc x
  have hval:=congrArg (fun P:TriWeightedAmbient D w t u A₀ A₁ k W=>
   coeffAt2 P.1 x.1.1 x.1.2.1 x.1.2.2) hc
  simp only[Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_zero,coeffAt2,
   MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,Polynomial.finsetSum_coeff,
   Polynomial.coeff_smul,MvPolynomial.coeff_zero,Polynomial.coeff_zero,smul_eq_mul] at hval
  rw[Finset.sum_eq_single x] at hval
  · simpa[bFun] using hval
  · intro y _ hyx
    by_cases h1:y.1.1=x.1.1
    · by_cases h2:y.1.2.1=x.1.2.1
      · have h3:y.1.2.2≠x.1.2.2:=fun h=>hyx (Subtype.ext (Prod.ext h1 (Prod.ext h2 h)))
        simp[bFun,h1,h2,h3]
      · simp[bFun,h1,h2]
    · simp[bFun,h1]
  · intro h';exact(h' (Finset.mem_univ _)).elim
 have hsp:Submodule.span L (Set.range bFun)= ⊤ := by
  rw[eq_top_iff];intro P _
  have hPsum:P= ∑e∈P.1.support, ∑a∈(P.1.coeff e).support,
    ∑s∈((P.1.coeff e).coeff a).support,
     if hmem:(e,a,s)∈IdxSet then coeffAt2 P.1 e a s•bFun ⟨(e,a,s),hmem⟩ else 0:=by
   apply Subtype.ext;apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a;apply MvPolynomial.ext;intro s
   change coeffAt2 P.1 e a s =
    ((((∑e'∈P.1.support, ∑a'∈(P.1.coeff e').support,
     ∑s'∈((P.1.coeff e').coeff a').support,
      if hmem:(e',a',s')∈IdxSet then coeffAt2 P.1 e' a' s'•bFun ⟨(e',a',s'),hmem⟩ else 0:
      TriWeightedAmbient D w t u A₀ A₁ k W).1).coeff e).coeff a).coeff s
   simp only[Submodule.coe_sum,MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
   by_cases hnz:coeffAt2 P.1 e a s=0
   · rw[hnz,eq_comm]
     refine Finset.sum_eq_zero fun e' _=>Finset.sum_eq_zero fun a' _=>Finset.sum_eq_zero fun s' _=> ?_
     split_ifs with hmem
     · by_cases he:e'=e
       · subst he;by_cases ha:a'=a
         · subst ha;by_cases hs:s'=s
           · subst hs;simp[hnz]
           · simp[bFun,hs]
         · simp[bFun,ha]
       · simp[bFun,he]
     · simp
   · have hs:s∈((P.1.coeff e).coeff a).support:=MvPolynomial.mem_support_iff.mpr hnz
     have ha:a∈(P.1.coeff e).support:=Polynomial.mem_support_iff.mpr fun h=>hnz (by simp[coeffAt2,h])
     have he:e∈P.1.support:=MvPolynomial.mem_support_iff.mpr fun h=>hnz (by simp[coeffAt2,h])
     have hel:(e,a,s)∈IdxSet:=(hIdx_mem e a s).mpr (by by_contra hnot;exact hnz (P.2 e a s hnot))
     rw[Finset.sum_eq_single e]
     · rw[Finset.sum_eq_single a]
       · rw[Finset.sum_eq_single s]
         · simp[bFun,hel]
         · intro s' _ hs';split_ifs<;>simp[bFun,hs']
         · intro h';exact(h' hs).elim
       · intro a' _ ha';refine Finset.sum_eq_zero fun s' _=> ?_;split_ifs<;>simp[bFun,ha']
       · intro h';exact(h' ha).elim
     · intro e' _ he';refine Finset.sum_eq_zero fun a' _=>Finset.sum_eq_zero fun s' _=> ?_
       split_ifs<;>simp[bFun,he']
     · intro h';exact(h' he).elim
  rw[hPsum]
  refine Submodule.sum_mem _ fun _ _=>Submodule.sum_mem _ fun _ _=>Submodule.sum_mem _ fun _ _=> ?_
  split_ifs with hmem
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_,hmem⟩,rfl⟩)
  · exact Submodule.zero_mem _
 let B_basis:=Module.Basis.mk hli (le_of_eq hsp.symm)
 have hfin:Module.Finite L (TriWeightedAmbient D w t u A₀ A₁ k W):=Module.Finite.of_basis B_basis
 have hdim:Module.finrank L (TriWeightedAmbient D w t u A₀ A₁ k W)=IdxSet.card:=by
  rw[Module.finrank_eq_card_basis B_basis,Fintype.card_coe]
 have hcard:IdxSet.card =
   (A₀+1)*(A₁+1) * ∑e∈triSupportFinset D w t u,(W+jetOrder2 e-grade2 e*k):=by
  unfold IdxSet
  rw[Finset.card_biUnion]
  · have hinner (e:Fin 3 →₀ ℕ):
      ((Finset.range (W+jetOrder2 e-grade2 e*k)).biUnion fun a=>RectSet.image fun s=>(e,a,s)).card =
      (A₀+1)*(A₁+1)*(W+jetOrder2 e-grade2 e*k):=by
     rw[Finset.card_biUnion]
     · have hterm (a:ℕ):(RectSet.image fun s=>(e,a,s)).card=(A₀+1)*(A₁+1):=by
        rw[Finset.card_image_of_injective _ (fun s1 s2 h=>by simpa using h)]
        simp[RectSet]
       rw[Finset.sum_congr rfl (fun a _=>hterm a),Finset.sum_const,Finset.card_range,smul_eq_mul,mul_comm]
     · intro a1 _ a2 _ hne
       change Disjoint _ _;rw[Finset.disjoint_left]
       intro x h1 h2;simp only[Finset.mem_image] at h1 h2
       obtain⟨_,_,rfl⟩:=h1;obtain⟨_,_,heq⟩:=h2
       exact hne (congrArg (fun z:(Fin 3 →₀ ℕ)×ℕ×Exponent=>z.2.1) heq).symm
    rw[Finset.sum_congr rfl (fun e _=>hinner e), ←Finset.mul_sum]
  · intro e1 _ e2 _ hne
    change Disjoint _ _;rw[Finset.disjoint_left]
    intro x h1 h2;simp only[Finset.mem_biUnion,Finset.mem_image] at h1 h2
    obtain⟨_,_,_,_,rfl⟩:=h1;obtain⟨_,_,_,_,heq⟩:=h2
    exact hne (congrArg Prod.fst heq).symm
 refine⟨hfin, ?_⟩
 rw[hdim,hcard,Nat.cast_mul,Nat.cast_mul,Nat.cast_sum]
 push_cast
 refine mul_le_mul_of_nonneg_left ?_ (by positivity)
 have hsum_ge:
   ∑e∈triSupportFinset D w t u,((W:ℤ)+(jetOrder2 e:ℤ)-(grade2 e:ℤ)*(k:ℤ)) ≤
   ∑e∈triSupportFinset D w t u,(((W+jetOrder2 e-grade2 e*k:ℕ):ℤ)):=
  Finset.sum_le_sum fun e _=>by omega
 refine le_trans ?_ hsum_ge
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
  ←Finset.sum_mul,grade2,jetOrder2]
 have h1:=congrArg (Nat.cast (R:=ℤ)) (card_triSupportFinset D w t u)
 have h2:=congrArg (Nat.cast (R:=ℤ)) (sum_deg_triSupportFinset D w t u)
 have h3:=congrArg (Nat.cast (R:=ℤ)) (sum_idx_triSupportFinset D w t u)
 push_cast at h1 h2 h3 ⊢
 rw[nsmul_eq_mul,h1,h2,h3];ring_nf;exact le_rfl
lemma sourceHasse2_mem_triWeightedAmbient{D w t u A₀ A₁ k W:ℕ}(i:Fin 2)(r:ℕ)
  {P:Source2}(hP:P∈TriWeightedAmbient D w t u A₀ A₁ k W):
  sourceHasse2 i r P∈TriWeightedAmbient D w t u A₀ A₁ k W:=by
 intro e a s hnot
 rw[nai6,seedCoeff_coeff_eq]
 have hnot':¬ triWeightedEligible D w t u A₀ A₁ k W e a (s+Finsupp.single i r):=by
  intro hel
  apply hnot
  refine⟨hel.1, ?_,hel.2.2⟩
  have hr:=hel.2.1
  unfold RectParam at hr ⊢
  fin_cases i<;>simp at hr<;>omega
 rw[show((P.coeff e).coeff a).coeff (s+Finsupp.single i r)=coeffAt2 P e a (s+Finsupp.single i r) from rfl,
  hP e a _ hnot',mul_zero]
end
end Koala7000.Plucker
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Crop.Pole
noncomputable section
open MvPolynomial Finset
open scoped Classical Pointwise
abbrev J(R:Type*) [CommRing R]:=MvPolynomial (Fin 3) R
abbrev Exp:=Fin 3 →₀ ℕ
def wt(e:Exp):ℕ:=e 0+2*e 1+3*e 2
def idx(e:Exp):ℕ:=e 1+2*e 2
variable{R:Type*} [CommRing R]
def small(P:J R)(n:ℕ):Prop:= ∀e∈P.support,wt e≤n
theorem mon_eq(e:Exp)(c:R):
  monomial e c=C c*MvPolynomial.X 0^e 0*MvPolynomial.X 1^e 1*MvPolynomial.X 2^e 2:=by
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by intro i;simp),Fin.prod_univ_three]
 ring
theorem small_add{P Q:J R}{n:ℕ}(hp:small P n)(hq:small Q n):small (P+Q) n:=by
 intro e he
 rcases mem_union.mp (support_add he) with h | h
 · exact hp _ h
 · exact hq _ h
theorem small_mul{P Q:J R}{n m:ℕ}(hp:small P n)(hq:small Q m):
  small (P*Q) (n+m):=by
 intro e he
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (support_mul _ _ he)
 have ha':=hp _ ha
 have hb':=hq _ hb
 simp only[wt,Finsupp.add_apply] at ha' hb' ⊢
 omega
theorem small_c(c:R)(n:ℕ):small (C c) n:=by
 intro e he
 have he':e=0:=mem_singleton.mp (support_monomial_subset he)
 simp[he',wt]
theorem small_cx(c:R)(i:Fin 3)(n:ℕ)(h:i.val+1≤n):
  small (C c*MvPolynomial.X i) n:=by
 intro e he
 rw[MvPolynomial.X,C_mul_monomial] at he
 have he':e=Finsupp.single i 1:=mem_singleton.mp (support_monomial_subset he)
 subst e
 fin_cases i<;>simp[wt] at h ⊢<;>omega
theorem small_pow{P:J R}{n:ℕ}(h:small P n)(m:ℕ):
  small (P^m) (n*m):=by
 induction m with
 | zero=>simpa using small_c (1:R) 0
 | succ m ih=>
  rw[pow_succ,Nat.mul_succ]
  exact small_mul ih h
def transform(H A B G D E:R):Fin 3→J R:=
 ![C H*MvPolynomial.X 0+C G,
  C H*MvPolynomial.X 1+C A*MvPolynomial.X 0+C D,
  C H*MvPolynomial.X 2+C A*MvPolynomial.X 1+C B*MvPolynomial.X 0+C E]
def fwd(H A B G D E:R):J R →+* J R:=
 eval₂Hom C (transform H A B G D E)
theorem fwd_small(H A B G D E:R){P:J R}{L:ℕ}(hP:small P L):
  small (fwd H A B G D E P) L:=by
 have h0:small (transform H A B G D E 0) 1:=
  small_add (small_cx _ 0 1 (by decide)) (small_c _ _)
 have h1:small (transform H A B G D E 1) 2:=
  small_add (small_add (small_cx _ 1 2 (by decide)) (small_cx _ 0 2 (by decide))) (small_c _ _)
 have h2:small (transform H A B G D E 2) 3:=
  small_add (small_add (small_add (small_cx _ 2 3 (by decide))
   (small_cx _ 1 3 (by decide))) (small_cx _ 0 3 (by decide))) (small_c _ _)
 rw[P.as_sum,map_sum]
 intro e he
 obtain⟨x,hx,hx'⟩:=mem_biUnion.mp (support_sum he)
 simp only[mon_eq,fwd,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X'] at hx'
 have hm:=small_mul (small_mul (small_mul (small_c (P.coeff x) 0)
   (small_pow h0 (x 0))) (small_pow h1 (x 1))) (small_pow h2 (x 2))
 have h:=hm e hx'
 have hxl:=hP _ hx
 unfold wt at hxl
 omega
end
end Atlas71.Crop.Pole
end
