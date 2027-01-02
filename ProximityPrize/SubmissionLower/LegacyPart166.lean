-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart165
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
namespace dRo.dRq
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset
open dRo.dRr (ftm mu2 mu3 fup fuq fur)
open scoped Polynomial BigOperators
set_option maxHeartbeats 1600000
noncomputable def kdT(a b c:ℕ):Fin 3 →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm ![a,b,c]
@[simp] lemma kdW (a b c:ℕ):kdT a b c 0=a:=rfl
@[simp] lemma kdU (a b c:ℕ):kdT a b c 1=b:=rfl
@[simp] lemma kdV (a b c:ℕ):kdT a b c 2=c:=rfl
noncomputable def khd(D w t u:ℕ):Finset (Fin 3 →₀ ℕ):=
 (Finset.range (D+1)).biUnion fun q=>
  let e:=min q t
  (Finset.range (min e (min (w/2) u)+1)).biUnion fun i=>
   (Finset.range (min (e-i) (w-2*i)+1)).image fun e1=>
    kdT (q-e1-i) e1 i
theorem kes{D w t u:ℕ}{e:Fin 3 →₀ ℕ}:
  e∈khd D w t u↔ftm D w t u e:=by
 simp only[khd,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image,ftm]
 constructor
 · rintro ⟨q,hq,i,hi,e1,he1,rfl⟩
   simp only[kdW,kdU,kdV]
   omega
 · rintro ⟨hD,ht,hu,hw⟩
   refine⟨e 0+e 1+e 2,by omega,e 2,by omega,e 1,by omega, ?_⟩
   ext s;fin_cases s<;>simp[kdT]<;>omega
private theorem mvf{α:Type*} [AddCommMonoid α]
  (D w t u:ℕ)(f:(Fin 3 →₀ ℕ)→α):
  ∑e∈khd D w t u,f e =
   ∑q∈Finset.range (D+1),
    let m0:=min q t
    ∑i∈Finset.range (min m0 (min (w/2) u)+1),
     ∑e1∈Finset.range (min (m0-i) (w-2*i)+1),
      f (kdT (q-e1-i) e1 i):=by
 unfold khd
 rw[Finset.sum_biUnion]
 · apply Finset.sum_congr rfl;intro q _
   rw[Finset.sum_biUnion]
   · apply Finset.sum_congr rfl;intro i _
     rw[Finset.sum_image]
     intro a _ b _ h
     have h1:=congrArg (fun g:Fin 3 →₀ ℕ=>g 1) h
     simpa only[kdU] using h1
   · intro i1 _ i2 _ hne
     change Disjoint _ _;rw[Finset.disjoint_left]
     intro e h1 h2
     simp only[Finset.mem_image] at h1 h2
     obtain⟨_,_,rfl⟩:=h1;obtain⟨_,_,heq⟩:=h2
     have h2':=congrArg (fun g:Fin 3 →₀ ℕ=>g 2) heq
     simp only[kdV] at h2'
     exact hne h2'.symm
 · intro q1 _ q2 _ hne
   change Disjoint _ _;rw[Finset.disjoint_left]
   intro e h1 h2
   simp only[Finset.mem_biUnion,Finset.mem_image,Finset.mem_range] at h1 h2
   obtain⟨i1,hi1,e1,he1,rfl⟩:=h1
   obtain⟨i2,hi2,e2,he2,heq⟩:=h2
   have h0:=congrArg (fun g:Fin 3 →₀ ℕ=>g 0) heq
   have h1':=congrArg (fun g:Fin 3 →₀ ℕ=>g 1) heq
   have h2':=congrArg (fun g:Fin 3 →₀ ℕ=>g 2) heq
   simp only[kdW,kdU,kdV] at h0 h1' h2'
   omega
theorem kce(D w t u:ℕ):
  (khd D w t u).card=fup D w t u:=by
 rw[Finset.card_eq_sum_ones,mvf]
 unfold fup mu2
 apply Finset.sum_congr rfl;intro q _
 apply Finset.sum_congr rfl;intro i _
 simp
theorem mvd(D w t u:ℕ):
  ∑e∈khd D w t u,(e 0+e 1+e 2)=fuq D w t u:=by
 rw[mvf]
 unfold fuq mu2
 apply Finset.sum_congr rfl;intro q _
 rw[Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i hi
 rw[Finset.mem_range] at hi
 have hterm:∀e1∈Finset.range (min (min q t-i) (w-2*i)+1),
   kdT (q-e1-i) e1 i 0+kdT (q-e1-i) e1 i 1+kdT (q-e1-i) e1 i 2=q:=by
  intro e1 he1;rw[Finset.mem_range] at he1
  simp only[kdW,kdU,kdV];omega
 rw[Finset.sum_congr rfl hterm,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_comm]
theorem mve(D w t u:ℕ):
  ∑e∈khd D w t u,(e 1+2*e 2)=fur D w t u:=by
 rw[mvf]
 unfold fur mu3
 apply Finset.sum_congr rfl;intro q _
 apply Finset.sum_congr rfl;intro i _
 set m:=min (min q t-i) (w-2*i)
 have hterm:∀e1∈Finset.range (m+1),
   kdT (q-e1-i) e1 i 1+2*kdT (q-e1-i) e1 i 2=e1+2*i:=by
  intro e1 _;simp only[kdU,kdV]
 rw[Finset.sum_congr rfl hterm,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
  smul_eq_mul]
 have hsum: ∑e1∈Finset.range (m+1),e1=m*(m+1)/2:=by
  have h2:=Finset.sum_range_id_mul_two (m+1)
  simp only[Nat.add_sub_cancel] at h2
  rw[mul_comm (m+1) m] at h2
  omega
 rw[hsum];ring
def kca(w t u L q k:ℕ):ℕ:=
 (((Finset.range (min q t+1)) ×ˢ (Finset.range (u+1))).filter
  (fun ji=>ji.2≤ji.1∧ji.1+ji.2≤w∧w≤k+ji.1+ji.2∧k+ji.1+ji.2<w+L)).card
def kfE(w L g q k:ℕ):ℕ:=
 (((Finset.range (q+1)) ×ˢ (Finset.range (q+1))).filter
  (fun yh=>yh.1+yh.2≤q∧yh.1+q+k+2*yh.2<w+L+3*min yh.2 g)).card
def khe(w t u L g q k:ℕ):ℕ:=
 kca w t u L q k-kfE w L g q k
def kdF(c:ℕ→ℕ):ℕ→ℕ→ℕ→ℕ
 | 0,_,_=>0
 | rem+1,q,z=>
  let take:=min z (c q)
  q*take+kdF c rem (q+1) (z-take)
def kdE(c:ℕ→ℕ)(D z:ℕ):ℕ:=
 kdF c (D+1) 0 z
def kdD(D w t u L g k:ℕ):ℕ:=
 ∑q∈Finset.range (D+1),khe w t u L g q k
def kdC(D w t u L g k:ℕ):ℕ:=
 ∑q∈Finset.range (D+1),q*khe w t u L g q k
def kdB(D w t u L g k:ℕ):ℕ:=
 kdC D w t u L g k-kdE (fun q=>kca w t u L q k) D (kdD D w t u L g k)
def fuh(D w t u L g:ℕ):ℕ:=
 ∑k∈Finset.range (w+L),kdD D w t u L g k
def fug(D w t u L g:ℕ):ℕ:=
 ∑k∈Finset.range (w+L),kdB D w t u L g k
private lemma mu7(m:ℕ→ℕ)(rem q Δ:ℕ)
  (hΔ:Δ≤ ∑i∈Finset.range rem,m (q+i)):
  ∃m':ℕ→ℕ,
   (∀i<rem,m' (q+i)≤ m (q+i)) ∧
   (∑i∈Finset.range rem,m' (q+i))+Δ= ∑i∈Finset.range rem,m (q+i):=by
 induction rem generalizing q Δ with
 | zero=>
  simp at hΔ
  exact⟨m,fun _ hi=>(Nat.not_lt_zero _ hi).elim,by simp[hΔ]⟩
 | succ rem ih=>
  rw[Finset.sum_range_succ',add_zero] at hΔ
  let d0:=min Δ (m q)
  have hrem:Δ-d0≤ ∑i∈Finset.range rem,m (q+1+i):=by
   have: ∑i∈Finset.range rem,m (q+1+i)= ∑i∈Finset.range rem,m (q+(i+1)):=
    Finset.sum_congr rfl fun i _=>by congr 1;omega
   rw[this];dsimp only[d0];omega
  obtain⟨m1,hm1_le,hm1_sum⟩:=ih (q+1) (Δ-d0) hrem
  refine⟨fun x=>if x=q then m q-d0 else m1 x, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero=>simp[d0]
    | succ i=>
     have hne:q+(i+1)≠q:=by omega
     dsimp only
     rw[if_neg hne]
     have:=hm1_le i (by omega)
     simpa[Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using this
  · rw[Finset.sum_range_succ',Finset.sum_range_succ']
    simp only[add_zero, ↓reduceIte]
    have hcongr: ∑i∈Finset.range rem,(if q+(i+1)=q then m q-d0 else m1 (q+(i+1))) =
      ∑i∈Finset.range rem,m1 (q+1+i):=by
     apply Finset.sum_congr rfl;intro i _
     rw[if_neg (by omega)];congr 1;omega
    have hcongr2: ∑i∈Finset.range rem,m (q+(i+1)) =
      ∑i∈Finset.range rem,m (q+1+i):=by
     apply Finset.sum_congr rfl;intro i _;congr 1;omega
    rw[hcongr,hcongr2]
    omega
theorem mu8(c:ℕ→ℕ)(rem:ℕ):
  ∀(m:ℕ→ℕ) q z,(∀i<rem,m (q+i)≤c (q+i)) →
   (∑i∈Finset.range rem,m (q+i))=z →
   kdF c rem q z≤ ∑i∈Finset.range rem,(q+i)*m (q+i):=by
 induction rem with
 | zero=>intro _ _ _ _ _;simp[kdF]
 | succ rem ih=>
  intro m q z hle hsum
  rw[Finset.sum_range_succ'] at hsum ⊢
  simp only[add_zero] at hsum ⊢
  unfold kdF
  set take:=min z (c q)
  have hm0:m q≤take:=le_min (by omega) (by simpa using hle 0 (Nat.zero_lt_succ _))
  set Δ:=take-m q
  have hshift_sum: ∑i∈Finset.range rem,m (q+1+i)= ∑i∈Finset.range rem,m (q+(i+1)):=
   Finset.sum_congr rfl fun i _=>by congr 1;omega
  have hΔ:Δ≤ ∑i∈Finset.range rem,m (q+1+i):=by dsimp only[Δ,take];omega
  obtain⟨m',hm'_le,hm'_sum⟩:=mu7 m rem (q+1) Δ hΔ
  have hih:=ih m' (q+1) (z-take)
   (fun i hi=>(hm'_le i hi).trans (by
    have h1:=hle (i+1) (by omega)
    have heq:q+1+i=q+(i+1):=by omega
    rwa[heq]))
   (by dsimp only[Δ,take] at *;omega)
  have hdiff: ∑i∈Finset.range rem,(q+1+i)*m' (q+1+i)+q*Δ ≤
    ∑i∈Finset.range rem,(q+1+i)*m (q+1+i):=by
   have h1:q*Δ= ∑i∈Finset.range rem,q*(m (q+1+i)-m' (q+1+i)):=by
    rw[←Finset.mul_sum]
    congr 1
    have hadd:(∑i∈Finset.range rem,(m (q+1+i)-m' (q+1+i))) +
      (∑i∈Finset.range rem,m' (q+1+i)) =
      ∑i∈Finset.range rem,m (q+1+i):=by
     rw[←Finset.sum_add_distrib]
     exact Finset.sum_congr rfl fun i hi=>Nat.sub_add_cancel (hm'_le i (Finset.mem_range.mp hi))
    omega
   rw[h1, ←Finset.sum_add_distrib]
   apply Finset.sum_le_sum;intro i hi
   have hle_i:=hm'_le i (Finset.mem_range.mp hi)
   have hmul:(q+1+i)*m' (q+1+i)+q*(m (q+1+i)-m' (q+1+i)) ≤
     (q+1+i)*m' (q+1+i)+(q+1+i)*(m (q+1+i)-m' (q+1+i)):=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
   calc (q+1+i)*m' (q+1+i)+q*(m (q+1+i)-m' (q+1+i))
     ≤ (q+1+i)*m' (q+1+i)+(q+1+i)*(m (q+1+i)-m' (q+1+i)):=hmul
    _=(q+1+i)*(m' (q+1+i)+(m (q+1+i)-m' (q+1+i))):=by rw[Nat.mul_add]
    _=(q+1+i)*m (q+1+i):=by rw[Nat.add_sub_cancel' hle_i]
  have hcongr: ∑i∈Finset.range rem,(q+1+i)*m (q+1+i) =
    ∑i∈Finset.range rem,(q+(i+1))*m (q+(i+1)):=
   Finset.sum_congr rfl fun i _=>by
    have:q+1+i=q+(i+1):=by omega
    rw[this]
  have hqtake:q*take=q*m q+q*Δ:=by
   rw[←Nat.mul_add,Nat.add_sub_cancel' hm0]
  dsimp only
  rw[←hcongr]
  change q*take+kdF c rem (q+1) (z-take)≤_
  omega
theorem kdG{R:Type*} [Fintype R][DecidableEq R]
  (D:ℕ)(degR:R→ℕ)(hdeg:∀r:R,degR r≤D)(c:ℕ→ℕ)
  (hc:∀q≤D,(Finset.univ.filter (fun r:R=>degR r=q)).card≤c q)
  {j:ℕ}(σ:Fin j ↪ R):
  kdE c D j≤ ∑k:Fin j,degR (σ k):=by
 let m (q:ℕ):ℕ:=(Finset.univ.filter (fun k:Fin j=>degR (σ k)=q)).card
 have hm_le (q:ℕ) (hq:q<D+1):m q≤c q:=by
  have hinj:(Finset.univ.filter (fun k:Fin j=>degR (σ k)=q)).card ≤
    (Finset.univ.filter (fun r:R=>degR r=q)).card:=by
   have hsub:(Finset.univ.filter (fun k:Fin j=>degR (σ k)=q)).image σ ⊆
     Finset.univ.filter (fun r:R=>degR r=q):=by
    intro r hr
    simp only[Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and] at hr ⊢
    obtain⟨k,hk,rfl⟩:=hr;exact hk
   calc (Finset.univ.filter (fun k:Fin j=>degR (σ k)=q)).card
     = ((Finset.univ.filter (fun k:Fin j=>degR (σ k)=q)).image σ).card:=
      (Finset.card_image_of_injective _ σ.injective).symm
    _≤(Finset.univ.filter (fun r:R=>degR r=q)).card:=Finset.card_le_card hsub
  exact hinj.trans (hc q (by omega))
 have hm_sum: ∑q∈Finset.range (D+1),m q=j:=by
  have hpart:=Finset.card_eq_sum_card_fiberwise
   (s:=(Finset.univ:Finset (Fin j))) (t:=Finset.range (D+1))
   (f:=fun k=>degR (σ k)) (fun k _=>Finset.mem_range.mpr (Nat.lt_succ_of_le (hdeg (σ k))))
  simpa[m] using hpart.symm
 have hm_wsum: ∑q∈Finset.range (D+1),q*m q= ∑k:Fin j,degR (σ k):=by
  have hf:=Finset.sum_fiberwise_of_maps_to
   (s:=(Finset.univ:Finset (Fin j))) (t:=Finset.range (D+1))
   (g:=fun k=>degR (σ k)) (fun k _=>Finset.mem_range.mpr (Nat.lt_succ_of_le (hdeg (σ k))))
   (f:=fun k=>degR (σ k))
  rw[←hf]
  apply Finset.sum_congr rfl;intro q _
  have hc': ∑k∈Finset.univ.filter (fun k:Fin j=>degR (σ k)=q),degR (σ k) =
    ∑_k∈Finset.univ.filter (fun k:Fin j=>degR (σ k)=q),q:=
   Finset.sum_congr rfl fun k hk=>(Finset.mem_filter.mp hk).2
  rw[hc',Finset.sum_const,smul_eq_mul,mul_comm]
 unfold kdE
 have h0:=mu8 c (D+1) m 0 j
  (fun i hi=>by simpa using hm_le i hi)
  (by simpa using hm_sum)
 simpa[hm_wsum] using h0
theorem mu9(D w t u L g k:ℕ):
  kdE (fun q=>kca w t u L q k) D (kdD D w t u L g k)≤kdC D w t u L g k:=by
 unfold kdE kdC kdD
 have h0:=mu8 (fun q=>kca w t u L q k) (D+1) (fun q=>khe w t u L g q k) 0
  (∑q∈Finset.range (D+1),khe w t u L g q k)
  (fun i _=>by simp only[zero_add,khe];omega)
  (by simp only[zero_add])
 simpa only[zero_add] using h0
section PolyColumnReduction
variable{F:Type*} [Field F]
noncomputable def kcw{R:Type*} [Fintype R](v:R→ Polynomial F):ℕ:=
 Finset.univ.sup fun r=>(v r).natDegree
noncomputable def mva{R:Type*} [Fintype R](v:R→ Polynomial F):R→F:=
 fun r=>(v r).coeff (kcw v)
lemma keT{R:Type*} [Fintype R](v:R→ Polynomial F)(r:R):
  (v r).natDegree≤kcw v:=
 Finset.le_sup (f:=fun r=>(v r).natDegree) (Finset.mem_univ r)
theorem kde{R:Type*} [Fintype R][DecidableEq R]
  {j:ℕ}(L:Fin j→R→F)(hL:LinearIndependent F L):
  ∃σ:Fin j ↪ R,(Matrix.of fun k i=>L k (σ i)).det≠0:=by
 classical
 let kcB:R→(Fin j→F):=fun r k=>L k r
 have hspan:Submodule.span F (Set.range kcB)= ⊤ := by
  by_contra hne
  let S:=Submodule.span F (Set.range kcB)
  have hlt:Module.finrank F S<Module.finrank F (Fin j→F):=by
   have hle:=S.finrank_le
   have hne_fin:Module.finrank F S≠Module.finrank F (Fin j→F):=fun heq=>
    hne (Submodule.eq_top_of_finrank_eq heq)
   omega
  have hquot_pos:0<Module.finrank F ((Fin j→F) ⧸ S):=by
   have h:=Submodule.finrank_quotient_add_finrank S
   omega
  have hnt:Nontrivial ((Fin j→F) ⧸ S):=Module.nontrivial_of_finrank_pos hquot_pos
  obtain⟨q0,hq0⟩:=exists_ne (0:(Fin j→F) ⧸ S)
  let bQ:=Module.Basis.ofVectorSpace F ((Fin j→F) ⧸ S)
  obtain⟨idx,hidx⟩:∃idx,bQ.repr q0 idx≠0:=by
   by_contra! h0;exact hq0 (bQ.repr.injective (by ext i;simp[h0 i]))
  let φ:((Fin j→F) ⧸ S) →ₗ[F] F:=(bQ.repr q0 idx)⁻¹•bQ.coord idx
  have hφ:φ q0=1:=by
   change (bQ.repr q0 idx)⁻¹*(bQ.repr q0 idx)=1
   exact inv_mul_cancel₀ hidx
  let ψ:(Fin j→F) →ₗ[F] F:=φ.comp S.mkQ
  let c:Fin j→F:=fun k=>ψ (Pi.single k 1)
  have hc_sum: ∑k:Fin j,c k•L k=0:=by
   ext r
   simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
   have hr:ψ (kcB r)=0:=by
    change φ (Submodule.Quotient.mk (kcB r))=0
    rw[(Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨r,rfl⟩),map_zero]
   have hdecomp:kcB r= ∑k:Fin j,L k r•Pi.single k (1:F):=by
    ext k;simp[kcB,Finset.sum_apply,Pi.single_apply]
   rw[hdecomp,map_sum] at hr
   simpa only[map_smul,smul_eq_mul,c,mul_comm] using hr
  have hc0:=Fintype.linearIndependent_iff.mp hL c hc_sum
  obtain⟨x0,hx0⟩:=Submodule.Quotient.mk_surjective S q0
  have hψ0:ψ x0=0:=by
   have hx:x0= ∑k:Fin j,x0 k•Pi.single k (1:F):=by
    ext k;simp[Finset.sum_apply,Pi.single_apply]
   rw[hx,map_sum]
   apply Finset.sum_eq_zero;intro k _
   rw[map_smul,smul_eq_mul,show ψ (Pi.single k 1)=c k from rfl,hc0 k,mul_zero]
  have hψ1:ψ x0=1:=by change φ (Submodule.Quotient.mk x0)=1;rw[hx0];exact hφ
  exact one_ne_zero (hψ1.symm.trans hψ0)
 obtain⟨s,hs_sub,hs_basis⟩:=exists_linearIndependent F (Set.range kcB)
 have hs_fin:s.Finite:=(Set.finite_range kcB).subset hs_sub
 let sFin:Finset (Fin j→F):=hs_fin.toFinset
 have hli_sFin:LinearIndependent F (fun x:sFin=>(x:Fin j→F)):=by
  let e:sFin ≃ s:=
   ⟨fun x=>⟨x.1,hs_fin.mem_toFinset.mp x.2⟩,
    fun x=>⟨x.1,hs_fin.mem_toFinset.mpr x.2⟩,
    fun _=>rfl,fun _=>rfl⟩
  have hcomp:=hs_basis.2.comp e e.injective
  exact hcomp
 have hcard:sFin.card=j:=by
  have hsp:Submodule.span F (sFin:Set (Fin j→F))= ⊤ := by
   simpa[sFin,hspan] using hs_basis.1
  have hfr:=finrank_span_eq_card hli_sFin
  have hsp':Submodule.span F (Set.range fun x:sFin=>(x:Fin j→F))= ⊤ := by
   simpa[Subtype.range_coe_subtype] using hsp
  rw[hsp',finrank_top,Module.finrank_pi,Fintype.card_fin] at hfr
  simpa[Fintype.card_coe] using hfr.symm
 let eqv:Fin j ≃ sFin:=(Fintype.equivFinOfCardEq (by simpa[Fintype.card_coe] using hcard)).symm
 have hchoose (i:Fin j):∃r:R,kcB r=(eqv i:Fin j→F):=by
  have hmem:(eqv i:Fin j→F)∈s:=hs_fin.mem_toFinset.mp (eqv i).2
  exact hs_sub hmem
 choose f hf using hchoose
 have hfinj:Function.Injective f:=by
  intro i1 i2 h
  have h1:(eqv i1:Fin j→F)=(eqv i2:Fin j→F):=by rw[←hf i1, ←hf i2,h]
  exact eqv.injective (Subtype.ext h1)
 refine⟨⟨f,hfinj⟩, ?_⟩
 let A:Matrix (Fin j) (Fin j) F:=Matrix.of fun k i=>L k (f i)
 have hcol_li:LinearIndependent F (fun i:Fin j=>fun k:Fin j=>A k i):=by
  have hli2:LinearIndependent F (fun i:Fin j=>(eqv i:Fin j→F)):=
   hli_sFin.comp eqv eqv.injective
  convert hli2 using 1
  ext i k;exact congrFun (hf i) k
 have hA_unit:IsUnit A.det:=by
  rw[←Matrix.isUnit_iff_isUnit_det]
  exact(Matrix.linearIndependent_col_iff_isUnit (A:=A)).mp hcol_li
 exact hA_unit.ne_zero
private lemma mu5(p q:Polynomial F){dp dq:ℕ}
  (hp:p.natDegree≤dp)(hq:q.natDegree≤dq):
  (p*q).coeff (dp+dq)=p.coeff dp*q.coeff dq:=by
 rw[Polynomial.coeff_mul,Finset.sum_eq_single (dp,dq)]
 · intro x hx hne
   rw[Finset.mem_antidiagonal] at hx
   by_cases h1:dp<x.1
   · rw[Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1),zero_mul]
   · have h2:dq<x.2:=by
      by_contra hle;apply hne;ext<;>dsimp only<;>omega
     rw[Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2),mul_zero]
 · intro h';exact(h' (Finset.mem_antidiagonal.mpr rfl)).elim
private lemma mu6{α:Type*} [DecidableEq α](s:Finset α)
  (f:α→ Polynomial F)(d:α→ℕ)(hd:∀i∈s,(f i).natDegree≤d i):
  (∏i∈s,f i).coeff (∑i∈s,d i)= ∏i∈s,(f i).coeff (d i):=by
 induction s using Finset.induction_on with
 | empty=>simp
 | insert a s ha ih=>
  rw[Finset.prod_insert ha,Finset.sum_insert ha,Finset.prod_insert ha]
  have hprod_deg:(∏i∈s,f i).natDegree≤ ∑i∈s,d i:=
   (Polynomial.natDegree_prod_le s f).trans (Finset.sum_le_sum fun i hi=>
    hd i (Finset.mem_insert_of_mem hi))
  rw[mu5 (f a) (∏i∈s,f i) (hd a (Finset.mem_insert_self _ _)) hprod_deg,
   ih (fun i hi=>hd i (Finset.mem_insert_of_mem hi))]
private lemma mu4{R:Type*} [Fintype R][DecidableEq R]{j:ℕ}
  (M:Fin j→R→ Polynomial F)(σ:Fin j ↪ R):
  (Matrix.of fun k i=>M k (σ i)).det.coeff (∑k:Fin j,kcw (M k)) =
   (Matrix.of fun k i=>mva (M k) (σ i)).det:=by
 rw[Matrix.det_apply,Matrix.det_apply,Polynomial.finsetSum_coeff]
 apply Finset.sum_congr rfl;intro π _
 rw[Units.smul_def,Units.smul_def,zsmul_eq_mul,zsmul_eq_mul,
  show((π.sign:ℤ):Polynomial F)=Polynomial.C ((π.sign:ℤ):F) from by simp,
  Polynomial.coeff_C_mul]
 congr 1
 have hsum_perm: ∑k:Fin j,kcw (M k)= ∑i:Fin j,kcw (M (π i)):=
  (Equiv.sum_comp π (fun k=>kcw (M k))).symm
 rw[hsum_perm]
 exact mu6 Finset.univ (fun i=>M (π i) (σ i))
  (fun i=>kcw (M (π i))) (fun i _=>keT (M (π i)) (σ i))
theorem kfo {R : Type*} [Fintype R] [DecidableEq R] {j Δ : ℕ}
    (M : Fin j → R → Polynomial F)
    (hnz : ∃ σ : Fin j ↪ R, (Matrix.of fun k i => M k (σ i)).det ≠ 0)
    (hdeg : ∀ σ : Fin j ↪ R, (Matrix.of fun k i => M k (σ i)).det.natDegree ≤ Δ) :
    ∃ N : Fin j → R → Polynomial F,
      (∀ k, ∃ c : Fin j → Polynomial F, ∀ r, N k r = ∑ m, c m * M m r) ∧
      LinearIndependent F (fun k => mva (N k)) ∧
      (∑ k : Fin j, kcw (N k)) ≤ Δ := by
  classical
  suffices hmain : ∀ S : ℕ, ∀ M : Fin j → R → Polynomial F,
      (∑ k : Fin j, kcw (M k)) = S →
      (∃ σ : Fin j ↪ R, (Matrix.of fun k i => M k (σ i)).det ≠ 0) →
      (∀ σ : Fin j ↪ R, (Matrix.of fun k i => M k (σ i)).det.natDegree ≤ Δ) →
      ∃ N : Fin j → R → Polynomial F,
        (∀ k, ∃ c : Fin j → Polynomial F, ∀ r, N k r = ∑ m, c m * M m r) ∧
        LinearIndependent F (fun k => mva (N k)) ∧
        (∑ k : Fin j, kcw (N k)) ≤ Δ from
    hmain (∑ k, kcw (M k)) M rfl hnz hdeg
  intro S
  induction S using Nat.strong_induction_on with
  | ind S ih =>
    intro M hS hnzM hdegM
    by_cases hli : LinearIndependent F (fun k => mva (M k))
    · refine ⟨M, fun k => ⟨fun m => if m = k then 1 else 0, fun r => by simp⟩, hli, ?_⟩
      obtain ⟨σ, hσ⟩ := kde (fun k => mva (M k)) hli
      have hcoeff : (Matrix.of fun k i => M k (σ i)).det.coeff (∑ k, kcw (M k)) ≠ 0 := by
        rw [mu4]; exact hσ
      exact (Polynomial.le_natDegree_of_ne_zero hcoeff).trans (hdegM σ)
    ·
      rw [Fintype.linearIndependent_iff] at hli
      push Not at hli
      obtain ⟨c, hcsum, k1, hk1⟩ := hli
      let Snz : Finset (Fin j) := Finset.univ.filter (fun k => c k ≠ 0)
      have hSnz : Snz.Nonempty := ⟨k1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩⟩
      obtain ⟨k0, hk0_mem, hk0_max⟩ := Finset.exists_max_image Snz (fun k => kcw (M k)) hSnz
      have hck0 : c k0 ≠ 0 := (Finset.mem_filter.mp hk0_mem).2
      let coeffP (k : Fin j) : Polynomial F :=
        if k = k0 then 1
        else Polynomial.C ((c k0)⁻¹ * c k) * Polynomial.X ^ (kcw (M k0) - kcw (M k))
      let M' : Fin j → R → Polynomial F := fun k r =>
        if k = k0 then ∑ m : Fin j, coeffP m * M m r else M k r
      have hspan' (k : Fin j) : ∃ u : Fin j → Polynomial F, ∀ r, M' k r = ∑ m, u m * M m r := by
        by_cases hk : k = k0
        · exact ⟨coeffP, fun r => by simp [M', hk]⟩
        · exact ⟨fun m => if m = k then 1 else 0, fun r => by simp [M', hk]⟩
      have hdet_eq (σ : Fin j ↪ R) :
          (Matrix.of fun k i => M' k (σ i)).det = (Matrix.of fun k i => M k (σ i)).det := by
        let E : Matrix (Fin j) (Fin j) (Polynomial F) := Matrix.of fun k m =>
          if k = k0 then coeffP m else if k = m then 1 else 0
        have hmul : Matrix.of (fun k i => M' k (σ i)) = E * Matrix.of (fun k i => M k (σ i)) := by
          ext k i
          simp only [Matrix.mul_apply, Matrix.of_apply, E, M']
          by_cases hk : k = k0
          · simp [hk]
          · simp [hk]
        have hEdet : E.det = 1 := by
          rw [Matrix.det_apply]
          rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin j))]
          · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
            apply Finset.prod_eq_one; intro k _
            simp only [Matrix.of_apply, E]
            by_cases hk : k = k0 <;> simp [hk, coeffP]
          · intro π _ hπ
            have hex : ∃ i : Fin j, π i ≠ k0 ∧ π i ≠ i := by
              by_contra! hall
              apply hπ; apply Equiv.ext; intro i
              change π i = i
              by_cases hi : π i = k0
              · by_contra hne
                have hk0_ne : π k0 ≠ k0 := fun heq =>
                  hne (hi.trans (π.injective (hi.trans heq.symm)).symm)
                exact hk0_ne (hall k0 hk0_ne)
              · exact hall i hi
            obtain ⟨i, hπi_k0, hπi_i⟩ := hex
            have h0 : E (π i) i = 0 := by
              simp only [Matrix.of_apply, E, hπi_k0, hπi_i, ↓reduceIte]
            have hprod0 : ∏ x : Fin j, E (π x) x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
            rw [hprod0, smul_zero]
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        rw [hmul, Matrix.det_mul, hEdet, one_mul]
      have hdeg_pos : 0 < kcw (M k0) := by
        by_contra h0; push Not at h0
        have hdk0 : kcw (M k0) = 0 := Nat.le_zero.mp h0
        have hM'0 : ∀ r, M' k0 r = 0 := by
          intro r
          have hterm (m : Fin j) : coeffP m * M m r = Polynomial.C ((c k0)⁻¹ * c m * mva (M m) r) := by
            by_cases hm : c m = 0
            · have hne : m ≠ k0 := fun h => hck0 (h ▸ hm)
              simp [coeffP, hne, hm]
            · have hdm : kcw (M m) = 0 := by
                have hle := hk0_max m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
                omega
              have hMmr : M m r = Polynomial.C (mva (M m) r) := by
                have hnd : (M m r).natDegree = 0 := Nat.le_zero.mp ((keT (M m) r).trans_eq hdm)
                rw [Polynomial.eq_C_of_natDegree_eq_zero hnd]; simp [mva, hdm]
              by_cases hmk : m = k0
              · subst hmk; simp [coeffP, hMmr, inv_mul_cancel₀ hck0]
              · simp [coeffP, hmk, hdk0, hdm, hMmr, ← map_mul]
          simp only [M', ↓reduceIte]
          simp_rw [hterm, ← map_sum]
          have hsumr : ∑ m : Fin j, (c k0)⁻¹ * c m * mva (M m) r = 0 := by
            have := congrFun hcsum r
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
            calc ∑ m : Fin j, (c k0)⁻¹ * c m * mva (M m) r
                = (c k0)⁻¹ * ∑ m : Fin j, c m * mva (M m) r := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
              _ = (c k0)⁻¹ * 0 := by rw [this]
              _ = 0 := mul_zero _
          rw [hsumr, map_zero]
        obtain ⟨σ, hσ⟩ := hnzM
        rw [← hdet_eq σ] at hσ
        apply hσ
        apply Matrix.det_eq_zero_of_row_eq_zero k0
        intro i; simp [hM'0]
      have hdrop : kcw (M' k0) < kcw (M k0) := by
        rw [kcw, Finset.sup_lt_iff hdeg_pos]
        intro r _
        have hle_deg : (M' k0 r).natDegree ≤ kcw (M k0) := by
          simp only [M', ↓reduceIte]
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le _, fun m _ => ?_⟩
          by_cases hmk : m = k0
          · subst hmk; simp [coeffP]; exact keT (M m) r
          · by_cases hcm : c m = 0
            · simp [coeffP, hmk, hcm]
            · have hdm : kcw (M m) ≤ kcw (M k0) :=
                hk0_max m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcm⟩)
              have h1 := Polynomial.natDegree_mul_le (p := coeffP m) (q := M m r)
              have h2 : (coeffP m).natDegree ≤ kcw (M k0) - kcw (M m) := by
                simp only [coeffP, hmk, ↓reduceIte]
                exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
              have h3 := keT (M m) r
              dsimp only [Function.comp_apply]
              omega
        have htop0 : (M' k0 r).coeff (kcw (M k0)) = 0 := by
          simp only [M', ↓reduceIte, Polynomial.finsetSum_coeff]
          have hterm (m : Fin j) :
              (coeffP m * M m r).coeff (kcw (M k0)) = (c k0)⁻¹ * c m * mva (M m) r := by
            by_cases hmk : m = k0
            · subst hmk; simp [coeffP, mva, inv_mul_cancel₀ hck0]
            · by_cases hcm : c m = 0
              · simp [coeffP, hmk, hcm]
              · have hdm : kcw (M m) ≤ kcw (M k0) :=
                  hk0_max m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcm⟩)
                simp only [coeffP, hmk, ↓reduceIte, mul_assoc, Polynomial.coeff_C_mul,
                  Polynomial.coeff_X_pow_mul']
                rw [if_pos (by omega : kcw (M k0) - kcw (M m) ≤ kcw (M k0)),
                  Nat.sub_sub_self hdm]; rfl
          simp_rw [hterm]
          have := congrFun hcsum r
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
          calc ∑ m : Fin j, (c k0)⁻¹ * c m * mva (M m) r
              = (c k0)⁻¹ * ∑ m : Fin j, c m * mva (M m) r := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
            _ = 0 := by rw [this, mul_zero]
        by_contra hge; push Not at hge
        have heq : (M' k0 r).natDegree = kcw (M k0) := le_antisymm hle_deg hge
        have hnzr : M' k0 r ≠ 0 := by
          intro hz; rw [hz, Polynomial.natDegree_zero] at heq; omega
        exact Polynomial.leadingCoeff_ne_zero.mpr hnzr (by rw [Polynomial.leadingCoeff, heq]; exact htop0)
      have hS' : ∑ k : Fin j, kcw (M' k) < S := by
        rw [← hS]
        apply Finset.sum_lt_sum
        · intro k _; by_cases hk : k = k0
          · subst hk; exact le_of_lt hdrop
          · simp [M', hk]
        · exact ⟨k0, Finset.mem_univ _, hdrop⟩
      obtain ⟨N, hNspan, hNli, hNdeg⟩ := ih (∑ k, kcw (M' k)) hS' M' rfl
        (let ⟨σ, hσ⟩ := hnzM; ⟨σ, by rwa [hdet_eq σ]⟩)
        (fun σ => by rw [hdet_eq σ]; exact hdegM σ)
      refine ⟨N, ?_, hNli, hNdeg⟩
      intro k
      obtain ⟨u, hu⟩ := hNspan k
      choose v hv using hspan'
      refine ⟨fun n => ∑ m : Fin j, u m * v m n, fun r => ?_⟩
      rw [hu r]
      simp_rw [hv, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro n _
      apply Finset.sum_congr rfl; intro m _; ring
theorem kfH{R:Type*} [Fintype R]{j B:ℕ}
  (N:Fin j→R→ Polynomial F)(hli:LinearIndependent F (fun k=>mva (N k))):
  LinearIndependent F
   (fun p:(Σ k:Fin j,Fin (B+1-kcw (N k)))=>
    fun r:R=>Polynomial.X^(p.2:ℕ)*N p.1 r):=by
 classical
 rw[Fintype.linearIndependent_iff]
 intro g hsum
 let P (k:Fin j):Polynomial F:=
  ∑m:Fin (B+1-kcw (N k)),Polynomial.C (g ⟨k,m⟩)*Polynomial.X^(m:ℕ)
 have hPsum (r:R): ∑k:Fin j,P k*N k r=0:=by
  have h0:=congrFun hsum r
  simp only[Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] at h0
  rw[Fintype.sum_sigma] at h0
  convert h0 using 1
  apply Finset.sum_congr rfl;intro k _
  simp only[P,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro m _
  rw[Polynomial.smul_eq_C_mul];ring
 have hP0:∀k,P k=0:=by
  by_contra! hne
  let T:Finset (Fin j):=Finset.univ.filter (fun k=>P k≠0)
  have hT:T.Nonempty:=let⟨k,hk⟩:=hne;⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  obtain⟨k0,hk0,hk0_max⟩:=Finset.exists_max_image T (fun k=>(P k).natDegree+kcw (N k)) hT
  set Dmax:=(P k0).natDegree+kcw (N k0)
  let c (k:Fin j):F:=
   if P k≠0∧(P k).natDegree+kcw (N k)=Dmax then (P k).leadingCoeff else 0
  have hcrel: ∑k:Fin j,c k•mva (N k)=0:=by
   ext r
   simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
   have hcoeff:=congrArg (fun q:Polynomial F=>q.coeff Dmax) (hPsum r)
   rw[Polynomial.finsetSum_coeff,Polynomial.coeff_zero] at hcoeff
   rw[←hcoeff]
   apply Finset.sum_congr rfl;intro k _
   by_cases hPk:P k=0
   · simp[c,hPk]
   · have hle:(P k).natDegree+kcw (N k)≤Dmax:=
      hk0_max k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hPk⟩)
     by_cases heq:(P k).natDegree+kcw (N k)=Dmax
     · simp only[c,hPk,heq,ne_eq,not_false_eq_true,and_self, ↓reduceIte]
       rw[←heq]
       exact(mu5 (P k) (N k r) (le_refl _) (keT (N k) r)).symm
     · simp only[c,hPk,heq,ne_eq,not_false_eq_true,and_false, ↓reduceIte,zero_mul]
       have hnd:(P k*N k r).natDegree<Dmax:=by
        have h1:=Polynomial.natDegree_mul_le (p:=P k) (q:=N k r)
        have h2:=keT (N k) r
        omega
       exact(Polynomial.coeff_eq_zero_of_natDegree_lt hnd).symm
  have hc0:=Fintype.linearIndependent_iff.mp hli c hcrel k0
  have hPk0:P k0≠0:=(Finset.mem_filter.mp hk0).2
  have hck0_eq:c k0=(P k0).leadingCoeff:=by simp[c,hPk0,Dmax]
  rw[hck0_eq] at hc0
  exact Polynomial.leadingCoeff_ne_zero.mpr hPk0 hc0
 intro ⟨k,m⟩
 have hcoeff:=congrArg (fun q:Polynomial F=>q.coeff (m:ℕ)) (hP0 k)
 simp only[P,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
  Polynomial.coeff_zero] at hcoeff
 rw[Finset.sum_eq_single m] at hcoeff
 · simpa using hcoeff
 · intro m' _ hne
   have hval:(m:ℕ)≠(m':ℕ):=fun h=>hne (Fin.ext h.symm)
   simp[hval]
 · intro h';exact(h' (Finset.mem_univ _)).elim
theorem keU{j:ℕ}(B:ℕ)(δ:Fin j→ℕ):
  j*(B+1)≤(∑k:Fin j,(B+1-δ k)) + ∑k:Fin j,δ k:=by
 rw[←Finset.sum_add_distrib]
 calc j*(B+1)= ∑_k:Fin j,(B+1):=by simp
  _≤ ∑k:Fin j,(B+1-δ k+δ k):=Finset.sum_le_sum fun k _=>by omega
noncomputable def keF(B:ℕ)(a b c':F)(p:Polynomial F):Polynomial F:=
 ∑k∈Finset.range (B+1),
  Polynomial.C (p.coeff k)*(Polynomial.C a*Polynomial.X)^k *
   (Polynomial.C b+Polynomial.C c'*Polynomial.X)^(B-k)
private lemma mvc(q:Polynomial F)(d:ℕ)(hq:q.natDegree≤1):
  (q^d).natDegree≤d:=
 (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left d hq)
theorem keI(B:ℕ)(a b c':F)(p:Polynomial F):
  (keF B a b c' p).natDegree≤B:=by
 unfold keF
 refine(Polynomial.natDegree_sum_le _ _).trans ?_
 rw[Finset.fold_max_le]
 refine⟨Nat.zero_le _,fun k hk=> ?_⟩
 rw[Finset.mem_range] at hk
 have h1:=Polynomial.natDegree_mul_le (p:=Polynomial.C (p.coeff k)*(Polynomial.C a*Polynomial.X)^k)
  (q:=(Polynomial.C b+Polynomial.C c'*Polynomial.X)^(B-k))
 have h2:(Polynomial.C (p.coeff k)*(Polynomial.C a*Polynomial.X)^k).natDegree≤k:=
  (Polynomial.natDegree_C_mul_le _ _).trans
   (mvc _ k ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
 have h3:((Polynomial.C b+Polynomial.C c'*Polynomial.X)^(B-k)).natDegree≤B-k:=
  mvc _ (B-k)
   ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
    ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)))
 dsimp only[Function.comp_apply]
 omega
theorem keG(B:ℕ)(a b c':F)(p q:Polynomial F):
  keF B a b c' (p+q)=keF B a b c' p+keF B a b c' q:=by
 unfold keF
 rw[←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl;intro k _
 rw[Polynomial.coeff_add,map_add];ring
theorem keJ(B:ℕ)(a b c':F)(s:F)(p:Polynomial F):
  keF B a b c' (s•p)=s•keF B a b c' p:=by
 unfold keF
 rw[Finset.smul_sum]
 apply Finset.sum_congr rfl;intro k _
 rw[Polynomial.coeff_smul,smul_eq_mul,map_mul,Polynomial.smul_eq_C_mul];ring
theorem mvb (B : ℕ) (a b c' : F) (p : Polynomial F) (hp : p.natDegree ≤ B) :
    keF B b a (-c') (keF B a b c' p) = (a * b) ^ B • p := by
  let z1 : Polynomial F := Polynomial.C b * Polynomial.X
  let z0 : Polynomial F := Polynomial.C a + Polynomial.C (-c') * Polynomial.X
  have hhom (q : Polynomial F) (hq : q.natDegree ≤ B) :
      keF B b a (-c') q =
        ∑ m ∈ Finset.range (B + 1), Polynomial.C (q.coeff m) * z1 ^ m * z0 ^ (B - m) := rfl
  have hmul_hom (q₁ q₂ : Polynomial F) (d₁ d₂ : ℕ) (h1 : q₁.natDegree ≤ d₁) (h2 : q₂.natDegree ≤ d₂) :
      (∑ m ∈ Finset.range (d₁ + d₂ + 1), Polynomial.C ((q₁ * q₂).coeff m) * z1 ^ m * z0 ^ (d₁ + d₂ - m)) =
      (∑ m₁ ∈ Finset.range (d₁ + 1), Polynomial.C (q₁.coeff m₁) * z1 ^ m₁ * z0 ^ (d₁ - m₁)) *
      (∑ m₂ ∈ Finset.range (d₂ + 1), Polynomial.C (q₂.coeff m₂) * z1 ^ m₂ * z0 ^ (d₂ - m₂)) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hcoeff (m : ℕ) (hm : m < d₁ + d₂ + 1) :
        Polynomial.C ((q₁ * q₂).coeff m) * z1 ^ m * z0 ^ (d₁ + d₂ - m) =
        ∑ m₁ ∈ Finset.range (d₁ + 1), ∑ m₂ ∈ Finset.range (d₂ + 1),
          if m₁ + m₂ = m then
            Polynomial.C (q₁.coeff m₁) * z1 ^ m₁ * z0 ^ (d₁ - m₁) *
              (Polynomial.C (q₂.coeff m₂) * z1 ^ m₂ * z0 ^ (d₂ - m₂))
          else 0 := by
      rw [Polynomial.coeff_mul, map_sum, Finset.sum_mul, Finset.sum_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        Polynomial.C (q₁.coeff i * q₂.coeff j) * z1 ^ m * z0 ^ (d₁ + d₂ - m))]
      symm
      calc ∑ m₁ ∈ Finset.range (d₁ + 1), ∑ m₂ ∈ Finset.range (d₂ + 1),
              (if m₁ + m₂ = m then
                Polynomial.C (q₁.coeff m₁) * z1 ^ m₁ * z0 ^ (d₁ - m₁) *
                  (Polynomial.C (q₂.coeff m₂) * z1 ^ m₂ * z0 ^ (d₂ - m₂)) else 0)
          = ∑ m₁ ∈ Finset.range (d₁ + 1),
              if m₁ ≤ m ∧ m - m₁ ≤ d₂ then
                Polynomial.C (q₁.coeff m₁ * q₂.coeff (m - m₁)) * z1 ^ m * z0 ^ (d₁ + d₂ - m)
              else 0 := by
            apply Finset.sum_congr rfl; intro m₁ hm₁
            rw [Finset.mem_range] at hm₁
            by_cases hcond : m₁ ≤ m ∧ m - m₁ ≤ d₂
            · rw [if_pos hcond, Finset.sum_eq_single (m - m₁)]
              · rw [if_pos (by omega), map_mul]
                have hp1 : z1 ^ m₁ * z1 ^ (m - m₁) = z1 ^ m := by rw [← pow_add]; congr 1; omega
                have hp2 : z0 ^ (d₁ - m₁) * z0 ^ (d₂ - (m - m₁)) = z0 ^ (d₁ + d₂ - m) := by
                  rw [← pow_add]; congr 1; omega
                calc Polynomial.C (q₁.coeff m₁) * z1 ^ m₁ * z0 ^ (d₁ - m₁) *
                        (Polynomial.C (q₂.coeff (m - m₁)) * z1 ^ (m - m₁) * z0 ^ (d₂ - (m - m₁)))
                    = Polynomial.C (q₁.coeff m₁) * Polynomial.C (q₂.coeff (m - m₁)) *
                        (z1 ^ m₁ * z1 ^ (m - m₁)) * (z0 ^ (d₁ - m₁) * z0 ^ (d₂ - (m - m₁))) := by ring
                  _ = Polynomial.C (q₁.coeff m₁) * Polynomial.C (q₂.coeff (m - m₁)) * z1 ^ m * z0 ^ (d₁ + d₂ - m) := by
                      rw [hp1, hp2]
              · intro m₂ _ hne; rw [if_neg (by omega)]
              · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
            · rw [if_neg hcond]
              apply Finset.sum_eq_zero; intro m₂ hm₂
              rw [Finset.mem_range] at hm₂; rw [if_neg (by omega)]
        _ = ∑ m₁ ∈ Finset.range (m + 1),
              Polynomial.C (q₁.coeff m₁ * q₂.coeff (m - m₁)) * z1 ^ m * z0 ^ (d₁ + d₂ - m) := by
            have h1 : ∀ m₁, m₁ > d₁ → q₁.coeff m₁ = 0 := fun m₁ hm₁ =>
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 hm₁)
            have h2 : ∀ m₁, m - m₁ > d₂ → q₂.coeff (m - m₁) = 0 := fun m₁ hm₁ =>
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h2 hm₁)
            have hs1 : ∑ m₁ ∈ Finset.range (d₁ + 1),
                (if m₁ ≤ m ∧ m - m₁ ≤ d₂ then
                  Polynomial.C (q₁.coeff m₁ * q₂.coeff (m - m₁)) * z1 ^ m * z0 ^ (d₁ + d₂ - m) else 0) =
                ∑ m₁ ∈ Finset.range (max (d₁ + 1) (m + 1)),
                  (if m₁ ≤ m ∧ m - m₁ ≤ d₂ ∧ m₁ ≤ d₁ then
                    Polynomial.C (q₁.coeff m₁ * q₂.coeff (m - m₁)) * z1 ^ m * z0 ^ (d₁ + d₂ - m) else 0) := by
              rw [← Finset.sum_subset (Finset.range_mono (le_max_left _ _))]
              · apply Finset.sum_congr rfl; intro m₁ hm₁; rw [Finset.mem_range] at hm₁
                by_cases hc : m₁ ≤ m ∧ m - m₁ ≤ d₂
                · rw [if_pos hc, if_pos ⟨hc.1, hc.2, by omega⟩]
                · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, h.2.1⟩)]
              · intro m₁ _ hnot; rw [Finset.mem_range] at hnot
                rw [if_neg (by omega)]
            have hs2 : ∑ m₁ ∈ Finset.range (m + 1),
                Polynomial.C (q₁.coeff m₁ * q₂.coeff (m - m₁)) * z1 ^ m * z0 ^ (d₁ + d₂ - m) =
                ∑ m₁ ∈ Finset.range (max (d₁ + 1) (m + 1)),
                  (if m₁ ≤ m ∧ m - m₁ ≤ d₂ ∧ m₁ ≤ d₁ then
                    Polynomial.C (q₁.coeff m₁ * q₂.coeff (m - m₁)) * z1 ^ m * z0 ^ (d₁ + d₂ - m) else 0) := by
              rw [← Finset.sum_subset (Finset.range_mono (le_max_right _ _))]
              · apply Finset.sum_congr rfl; intro m₁ hm₁; rw [Finset.mem_range] at hm₁
                by_cases hc : m - m₁ ≤ d₂ ∧ m₁ ≤ d₁
                · rw [if_pos ⟨by omega, hc.1, hc.2⟩]
                · rw [if_neg (fun h => hc ⟨h.2.1, h.2.2⟩)]
                  by_cases hA : m₁ ≤ d₁
                  · rw [h2 m₁ (by omega), mul_zero, map_zero, zero_mul, zero_mul]
                  · rw [h1 m₁ (by omega), zero_mul, map_zero, zero_mul, zero_mul]
              · intro m₁ _ hnot; rw [Finset.mem_range] at hnot
                rw [if_neg (by omega)]
            rw [hs1, ← hs2]
    rw [Finset.sum_congr rfl (fun m hm => hcoeff m (Finset.mem_range.mp hm)), Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m₁ hm₁
    rw [Finset.mem_range] at hm₁
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m₂ hm₂
    rw [Finset.mem_range] at hm₂
    rw [Finset.sum_eq_single (m₁ + m₂)]
    · rw [if_pos rfl]
    · intro m _ hne; rw [if_neg (Ne.symm hne)]
    · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
  have hpow_hom (q : Polynomial F) (d : ℕ) (hq : q.natDegree ≤ 1) :
      (∑ m ∈ Finset.range (d + 1), Polynomial.C ((q ^ d).coeff m) * z1 ^ m * z0 ^ (d - m)) =
      (Polynomial.C (q.coeff 0) * z0 + Polynomial.C (q.coeff 1) * z1) ^ d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, hmul_hom (q ^ d) q d 1 (mvc q d hq) hq,
        ih, pow_succ]
      congr 1
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp
  have hlin : keF B b a (-c') (keF B a b c' p) =
      ∑ k ∈ Finset.range (B + 1),
        Polynomial.C (p.coeff k) *
          keF B b a (-c') ((Polynomial.C a * Polynomial.X) ^ k *
            (Polynomial.C b + Polynomial.C c' * Polynomial.X) ^ (B - k)) := by
    unfold keF
    simp_rw [Polynomial.finsetSum_coeff, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _
    rw [mul_assoc (Polynomial.C (p.coeff k)), Polynomial.coeff_C_mul, map_mul]; ring
  rw [hlin]
  have hterm (k : ℕ) (hk : k ∈ Finset.range (B + 1)) :
      keF B b a (-c') ((Polynomial.C a * Polynomial.X) ^ k *
        (Polynomial.C b + Polynomial.C c' * Polynomial.X) ^ (B - k)) =
      Polynomial.C ((a * b) ^ B) * Polynomial.X ^ k := by
    rw [Finset.mem_range] at hk
    set d2 := B - k
    have hBk : k + d2 = B := Nat.add_sub_cancel' (by omega)
    have hlin1 : (Polynomial.C a * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le a Polynomial.X).trans Polynomial.natDegree_X_le
    have hlin2 : (Polynomial.C b + Polynomial.C c' * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    have h1 : ((Polynomial.C a * Polynomial.X) ^ k).natDegree ≤ k :=
      mvc _ k hlin1
    have h2 : ((Polynomial.C b + Polynomial.C c' * Polynomial.X) ^ d2).natDegree ≤ d2 :=
      mvc _ d2 hlin2
    change ∑ m ∈ Finset.range (B + 1),
      Polynomial.C (((Polynomial.C a * Polynomial.X) ^ k *
        (Polynomial.C b + Polynomial.C c' * Polynomial.X) ^ d2).coeff m) * z1 ^ m * z0 ^ (B - m) = _
    rw [← hBk, hmul_hom _ _ k d2 h1 h2, hpow_hom _ k hlin1, hpow_hom _ d2 hlin2]
    have hc1 : Polynomial.C ((Polynomial.C a * Polynomial.X).coeff 0) * z0 +
        Polynomial.C ((Polynomial.C a * Polynomial.X).coeff 1) * z1 =
        Polynomial.C (a * b) * Polynomial.X := by
      simp [z1, map_mul]; ring
    have hc2 : Polynomial.C ((Polynomial.C b + Polynomial.C c' * Polynomial.X).coeff 0) * z0 +
        Polynomial.C ((Polynomial.C b + Polynomial.C c' * Polynomial.X).coeff 1) * z1 =
        Polynomial.C (a * b) := by
      simp [z0, z1, map_mul, map_neg]; ring
    rw [hc1, hc2, mul_pow, ← map_pow, ← map_pow]
    calc Polynomial.C ((a * b) ^ k) * Polynomial.X ^ k * Polynomial.C ((a * b) ^ d2)
        = (Polynomial.C ((a * b) ^ k) * Polynomial.C ((a * b) ^ d2)) * Polynomial.X ^ k := by ring
      _ = Polynomial.C ((a * b) ^ (k + d2)) * Polynomial.X ^ k := by rw [← map_mul, ← pow_add]
  have hsum_eq : ∑ k ∈ Finset.range (B + 1),
      Polynomial.C (p.coeff k) *
        keF B b a (-c') ((Polynomial.C a * Polynomial.X) ^ k *
          (Polynomial.C b + Polynomial.C c' * Polynomial.X) ^ (B - k)) =
      ∑ k ∈ Finset.range (B + 1), Polynomial.C (p.coeff k) * (Polynomial.C ((a * b) ^ B) * Polynomial.X ^ k) :=
    Finset.sum_congr rfl fun k hk => by rw [hterm k hk]
  rw [hsum_eq, Polynomial.smul_eq_C_mul]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _; ring
theorem keH(B:ℕ){a b:F}(ha:a≠0)(hb:b≠0)(c':F)
  {p q:Polynomial F}(hp:p.natDegree≤B)(hq:q.natDegree≤B)
  (heq:keF B a b c' p=keF B a b c' q):p=q:=by
 have h1:=congrArg (keF B b a (-c')) heq
 rw[mvb B a b c' p hp,mvb B a b c' q hq] at h1
 have hab:(a*b)^B≠0:=pow_ne_zero B (mul_ne_zero ha hb)
 exact smul_right_injective (Polynomial F) hab h1
end PolyColumnReduction
end dRo.dRq
