import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
set_option Elab.async false

set_option linter.all false

section UnitAbSpread60
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
section
attribute [local irreducible] Ndom
namespace Twin
variable {S:KerD45Syzygy D}
theorem shift60 (f:Twin S) (y:K):
  op (D.gj 2) f.κ (Ndom*(D.gj 1*(S.R+delta S*C y)^2+
   (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2)) =
    loc (highPlaneSites S)^4*f.E:=by
 obtain ⟨Δ,hd⟩:=(derivative_eq_zero_iff_sq _).mp
  (show (delta S).derivative=0 from derivative_comp_square _)
 have dd:Δ^2=delta S:=hd.symm
 rw[←f.oe]
 unfold OpSite
 change _=op _ _ (Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2))
 rw[show Ndom*(D.gj 1*(S.R+delta S*C y)^2+
     (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2) =
    Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)+(Δ*C y)^4*(D.gj 2*Ndom) by
      rw[add_pow_char _ _ 2,←dd]
      linear_combination Ndom*D.gj 1*(C y)^2*Δ^4*CharTwo.two_eq_zero (R:=K[X]),
   op_add,op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
   op_aM _ _ _ f.mh,mul_zero,add_zero]
variable {F:Type*} [Field F] [CharP F 2] (f:Twin S) (i:K →+* F) (x:F)
theorem valuation60:
 v4 i x (D.gj 2)-v4 i x (D.gj 2)%2≤v4 i x f.E:=by
 have n:=vnode i x
 have hs:=vsplit i x S
 have nl:=vnn i x (loc (low D))
 have no:=vnn i x (loc (off S))
 have nn:=vnn i x f.E
 suffices b:2*v4 i x (D.gj 2)-2≤v4 i x f.E by omega
 by_cases high:0<v4 i x (loc (highPlaneSites S))
 ·obtain ⟨j,hj,hx⟩:=vloc i x high
  obtain ⟨mem,jk⟩:=Finset.mem_filter.mp hj
  have val:=in_plane_value S mem
  have rr:At4 i x (S.R+delta S*C (D.y j)) 1:=by
   intro nz
   have pos:0<v4 i x (S.R+delta S*C (D.y j)):=by
    apply (vroot i x nz).mpr
    rw[hx,veval,eval_add,eval_mul,eval_C,val]
    simp[delta,CharTwo.add_self_eq_zero]
   omega
  let ℓ:=X-C (BinaryIRSProfile.domain j)
  have ln:ℓ≠0:=X_sub_C_ne_zero _
  have lt:0<v4 i x ℓ:=by
   apply (vroot i x ln).mpr
   rw[hx,veval];simp[ℓ]
  have div (n:ℕ) (g:K[X]) (d:ℓ^n∣g):At4 i x g (n:ℤ):=by
   intro gn
   have h:=vdvd i x gn d
   rw[vpow i x ln] at h
   exact (le_mul_of_one_le_right (Int.natCast_nonneg n) lt).trans h
  have aa:=div 3 _ ((pow_dvd_pow _ (by omega:3≤2*D.k j-1)).trans (recv47 D j))
  have bb:=div 1 _ ((pow_dvd_pow _ (by omega:1≤2*D.k j-3)).trans
    (B6407HighThreeProfile.native_middle_contact (D:=D) j))
  let J:=Ndom*(D.gj 1*(S.R+delta S*C (D.y j))^2+
   (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
  have he:op (D.gj 2) f.κ J=loc (highPlaneSites S)^4*f.E:=f.shift60 (D.y j)
  have hn:op (D.gj 2) f.κ J≠0:=by rw[he];exact mul_ne_zero (pow_ne_zero _ (loc_nonzero _)) f.en
  have jn:J≠0:=by intro z;simp[z,op] at hn
  have jv:At4 i x J 4:=by
   have a1:=bb.mul (rr.pow 2)
   have b1:=aa.mul ((a40 i x (delta S)).pow 2)
   norm_num at a1 b1
   exact ((a4 i x Ndom).mul (a1.add b1)).weaken (by omega)
  have j4:=jv jn
  have ov:=vop i x (D.gj 2) f.κ J hn
  rw[he,vmul i x (pow_ne_zero _ (loc_nonzero _)) f.en,vpow i x (loc_nonzero _)] at ov
  norm_num at ov
  omega
 have nz:=mul_ne_zero (pow_ne_zero 4 (loc_nonzero (highPlaneSites S))) f.en
 have hd:OpSite S f.κ≠0:=f.oe ▸ nz
 let J:=Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)
 have ho:2*v4 i x (D.gj 2)-2+v4 i x J≤v4 i x (OpSite S f.κ):=vop i x (D.gj 2) f.κ J hd
 have:=vnn i x J
 rw[f.oe,vmul i x (pow_ne_zero _ (loc_nonzero _)) f.en,vpow i x (loc_nonzero _)] at ho
 norm_num at ho
 omega
include f in
theorem even60:
 (cost D:ℤ)-(denominator (D.gj 2)).natDegree+2097166+8*(D.n3:ℤ)≤
  7*cost D+8*((D.n0:ℤ)+D.n1):=by
 let j:=algebraMap K (AlgebraicClosure K)
 let M:=((D.gj 2).map j).roots.toFinset
 have odd:=reduced_leading_degree_eq_odd_sum j (D.gj 2) D.g2_ne_zero M Finset.Subset.rfl
 have val:(∑x∈M,v4 j x (D.gj 2)%2)=((denominator (D.gj 2)).natDegree:ℤ):=by
  rw[odd,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold v4 mult
  omega
 have h:=(Finset.sum_le_sum (s:=M) (fun x _=>f.valuation60 j x)).trans (vSum j f.E M)
 rw[Finset.sum_sub_distrib,val,vFull j _ M Finset.Subset.rfl] at h
 have bd:=(degABC D).1
 have b:=f.slack
 have d:=f.cap.syz
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 omega

/-- At a triple site the even part of the leading order survives the
three compulsory zeros.  In the order-two case remove a common square
before applying the fourth-power invariance of the operator. -/
private theorem order_two67 {a κ J g:K[X]} (ag:g^2∣a) (jg:g^6∣J):
    g^10∣op a κ J:=by
 obtain ⟨u,rfl⟩:=ag
 obtain ⟨w,rfl⟩:=jg
 rw[show g^6*w=g^2*(g^4*w) by ring, B6407ZeroMiddle.op_common_factor,
    op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _)]
 exact ⟨op u κ w,by ring⟩

private theorem pull_order67 {p:K[X]} (pn:p≠0) (y:K) (hy:x=i y)
    (m:ℕ) (hm:(m:ℤ)≤v4 i x p): (X-C y)^m∣p:=by
 apply (le_rootMultiplicity_iff pn).mp
 rw[eq_rootMultiplicity_map i.injective,←hy]
 unfold v4 mult at hm
 exact Int.ofNat_le.mp hm

theorem joined67:
 v4 i x (D.gj 2)-v4 i x (D.gj 2)%2+3*v4 i x (loc (Frame.triple49 D))≤v4 i x f.E:=by
 by_cases hit:0<v4 i x (loc (Frame.triple49 D))
 case neg => have h:=f.valuation60 i x;omega
 obtain ⟨vn,vt⟩:=Frame.vtriple49 i x hit
 have te:=f.tE60 i x hit
 have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
  rw[f.mm];exact mul_ne_zero ndomN f.m0)
 obtain ⟨j,hj,hx⟩:=vloc i x hit
 obtain ⟨r,c,b,a⟩:=Frame.shiftCore52 (S:=S) i x bn j hx (Finset.mem_filter.mp hj).2
 let J:=Ndom*(D.gj 1*(S.R+delta S*C (D.y j))^2+
   (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
 have he:op (D.gj 2) f.κ J=loc (highPlaneSites S)^4*f.E:=f.shift60 (D.y j)
 have hn:op (D.gj 2) f.κ J≠0:=by
  rw[he];exact mul_ne_zero (pow_ne_zero _ (loc_nonzero _)) f.en
 have jn:J≠0:=by intro z;simp[z,op] at hn
 have va:=vnn i x (loc (low D))
 have vb:=vnn i x (loc (off S))
 have vc:=vnn i x (loc (highPlaneSites S))
 have vs:=vsplit i x S
 have vj:4+2*v4 i x (loc (highPlaneSites S))≤v4 i x J:=by
  have b2:=(a4 i x (D.gj 1)).mul (r.pow 2)
  have c2:=c.mul ((a40 i x (delta S)).pow 2)
  have hv:=((a4 i x Ndom).mul ((b2.weaken (min_le_left _ _)).add (c2.weaken (min_le_right _ _)))) jn
  unfold J
  norm_num at hv
  omega
 have vo:=vop i x (D.gj 2) f.κ J hn
 have eq:=congrArg (v4 i x) he
 rw[vmul i x (pow_ne_zero _ (loc_nonzero _)) f.en,vpow i x (loc_nonzero _)] at eq
 norm_num at eq
 by_cases special:v4 i x (D.gj 2)=2∧v4 i x (loc (highPlaneSites S))=1
 case neg => omega
 let g:=X-C (BinaryIRSProfile.domain j)
 have gn:g≠0:=X_sub_C_ne_zero _
 have gt:0<v4 i x g:=by
  apply (vroot i x gn).mpr
  rw[hx,veval];simp[g]
 have dv:g^10∣op (D.gj 2) f.κ J:=order_two67
  (pull_order67 i x D.g2_ne_zero _ hx 2 (by omega))
  (pull_order67 i x jn _ hx 6 (by omega))
 have w:=vdvd i x hn dv
 rw[vpow i x gn] at w
 norm_num at w
 omega

include f in
theorem even67:
 (cost D:ℤ)-(denominator (D.gj 2)).natDegree+2097166+11*(D.n3:ℤ)≤
  7*cost D+8*((D.n0:ℤ)+D.n1):=by
 let j:=algebraMap K (AlgebraicClosure K)
 let M:=((D.gj 2).map j).roots.toFinset ∪ ((loc (Frame.triple49 D)).map j).roots.toFinset
 have odd:=reduced_leading_degree_eq_odd_sum j (D.gj 2) D.g2_ne_zero M Finset.subset_union_left
 have val:(∑x∈M,v4 j x (D.gj 2)%2)=((denominator (D.gj 2)).natDegree:ℤ):=by
  rw[odd,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold v4 mult
  omega
 have h:=(Finset.sum_le_sum (s:=M) (fun x _=>f.joined67 j x)).trans (vSum j f.E M)
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,val,vFull j _ M Finset.subset_union_left,
    ← Finset.mul_sum,vFull j _ M Finset.subset_union_right,Frame.triple_degree49] at h
 have bd:=(degABC D).1
 have b:=f.slack
 have d:=f.cap.syz
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 omega
end Twin
end
section
attribute [local irreducible] Ndom
namespace Twin
variable {S:KerD45Syzygy D} (f:Twin S) {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]
include f
omit f in
private theorem parityCharge71 {a n c e h j:ℤ}
  (ab:0≤a) (nb:0≤n) (nt:n≤1) (cb:0≤c) (eb:0≤e)
  (op:2*a-2-3*n≤e) (hc:a≤h+c)
  (sq:a+e=2*h ∨ a+e=n+2*j ∨ 2*h≤a+e):
  a≤(if 0<a then n else 0)+c+e:=by
 split <;> omega

/-- The square identity controls the full order, including a repeated
root that disappears from the logarithmic derivative. At an uncharged
root the two possible leading orders have incompatible parity. -/
private theorem siteCharge71 (i:K →+* F) (x:F)
    (hc:D.gj 2∣f.H*f.C0):
    v4 i x (D.gj 2) ≤ (if x∈marked47 i D then 1 else 0:ℤ) +
      v4 i x (loc (low D)) + v4 i x f.C0 + v4 i x f.E:=by
 have hn:=f.Hn
 have nn:=mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en
 have nv:=vnode i x
 have va:=vnn i x (D.gj 2)
 have nl:=vnn i x (loc (low D))
 have hc':=vdvd i x (mul_ne_zero hn f.cn) hc
 rw[vmul i x hn f.cn] at hc'
 have le:v4 i x (D.gj 2)≤(if 0<v4 i x (D.gj 2) then v4 i x Ndom else 0)+v4 i x f.C0+v4 i x f.E:=by
  refine parityCharge71 (j:=v4 i x f.J) va (vnn i x _) nv (vnn i x _) (vnn i x _) ?_ hc' ?_
  ·have op:=f.ve_bound i x
   have no:=vnn i x (loc (off S))
   omega
  have val:v4 i x (C f.μ*D.gj 2*f.E)=v4 i x (D.gj 2)+v4 i x f.E:=by
   rw[vmul i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en,
       vmul i x (C_ne_zero.mpr f.mn) D.g2_ne_zero,vconst,zero_add]
  by_cases jn:f.J=0
  ·have eq:=f.Hsq
   rw[jn,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero] at eq
   rw[eq,vpow i x hn] at val
   left;norm_num at val;exact val.symm
  have tr:=vtri i x nn (pow_ne_zero 2 hn) (mul_ne_zero ndomN (pow_ne_zero 2 jn)) f.Hsq
  rw[val,vpow i x hn,vmul i x ndomN (pow_ne_zero 2 jn),vpow i x jn] at tr
  norm_num at tr
  obtain ⟨lo,eq⟩:=tr
  by_cases same:2*v4 i x f.H=v4 i x Ndom+2*v4 i x f.J
  ·omega
  specialize eq same
  omega
 split
 ·split at le <;> omega
 ·rename_i miss
  by_contra! high
  apply miss
  exact marked_site i x (by split at le <;> omega) (by split at le <;> omega)
    (by split at le <;> omega)

private theorem fullBound71 (i:K →+* F) (hc:D.gj 2∣f.H*f.C0):
    (D.gj 2).natDegree+2*D.n3≤(tags47 D).card+f.C0.natDegree+f.E.natDegree:=by
 let b:=D.gj 2
 let P:=loc (Frame.triple49 D)
 let s:=(b.map i).roots.toFinset ∪ (P.map i).roots.toFinset
 have localBound (x:F) (_:x∈s):v4 i x b+2*v4 i x P≤
     (if x∈marked47 i D then 1 else 0:ℤ)+v4 i x f.C0+v4 i x f.E:=by
  dsimp only [b,P]
  have old:=f.siteCharge71 i x hc
  have joined:=f.joined67 i x
  have vp:=vnn i x (loc (Frame.triple49 D))
  have lp:=vnn i x (loc (low D))
  have cp:=vnn i x f.C0
  have ep:=vnn i x f.E
  have sp:(0:ℤ)≤(if x∈marked47 i D then 1 else 0:ℤ):=by split <;> decide
  by_cases lo:0<v4 i x (loc (low D))
  ·have op:=f.ve_bound i x
   have high:=vnn i x (loc (highPlaneSites S))
   have offp:=vnn i x (loc (off S))
   have vs:=vsplit i x S
   have vn:=vnode i x
   omega
  omega
 have ms:(∑ x∈s,(if x∈marked47 i D then 1 else 0:ℤ))≤(tags47 D).card:=by
  rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have ss:(s.filter fun x=> x∈marked47 i D) ⊆ marked47 i D:=fun _ hx=> (Finset.mem_filter.mp hx).2
  have sc:=Finset.card_le_card ss
  have mc:(marked47 i D).card≤(tags47 D).card:=Finset.card_image_le
  omega
 have h:=Finset.sum_le_sum localBound
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,vFull i b s Finset.subset_union_left,
    vFull i P s Finset.subset_union_right] at h
 have vp:P.natDegree=D.n3:=Frame.triple_degree49
 have c:=vSum i f.C0 s
 have e:=vSum i f.E s
 change b.natDegree+2*D.n3≤_
 omega

omit f in
private theorem charge65 {t l v d u T e c s τ a:ℤ}
  (cap:Caps t l v d u T e)
  (cd:c+d+2*u+T+5≤2*t+2*l)
  (bound:a+2*v≤s+c+e) (den:τ≤a) (top:a≤t) (tags:s+2*v≤268799)
  (slack:e≤2*a+t-2097156+2*(d+2*(l+u)+T))
  (small:1000000*t+1233000*l+59310*s≤300628369966+1119310*v+59310*τ):False:=by
 rcases cap with ⟨_,l0,v0,_,_,_,hi,_,syz,raw⟩
 omega

theorem endContradiction65 (i:K →+* F) (tags:(tags47 D).card+2*D.n3≤268799)
    (small:1000000*cost D+1233000*(D.n0+D.n1)+59310*(tags47 D).card≤300628369966+1119310*D.n3+59310*(denominator (D.gj 2)).natDegree)
    (nz:f.C0.derivative≠0):False:=by
 have hc:D.gj 2 ∣ f.H*f.C0:=by
  refine ⟨loc (off S)^2*f.Δ*loc (low D)*f.B*f.C0.derivative,?_⟩
  apply mul_left_cancel₀ f.γn
  rw[←mul_assoc (C f.γ) f.H,f.HK nz,←f.dd]
  linear_combination (loc (off S))^2*f.Δ*(f.KC nz)
 have upper:=f.fullBound71 i hc
 have den:(denominator (D.gj 2)).natDegree≤(D.gj 2).natDegree:=by
  apply natDegree_le_of_dvd _ D.g2_ne_zero
  obtain ⟨g,_,_,hg⟩:=denominator_factor (D.gj 2) D.g2_ne_zero
  exact ⟨g,by rw[mul_comm];exact hg.symm⟩
 have cd:=f.cd
 have l:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 apply charge65 (a:=((D.gj 2).natDegree:ℤ)) (c:=(f.C0.natDegree:ℤ)) (s:=((tags47 D).card:ℤ))
   (τ:=((denominator (D.gj 2)).natDegree:ℤ)) f.cap
 ·exact_mod_cast cd
 ·exact_mod_cast upper
 ·exact_mod_cast den
 ·exact_mod_cast (degABC D).1
 ·exact_mod_cast tags
 ·exact f.slack
 ·rw[l];exact_mod_cast small
end Twin
end
section
open B6407NativeLabelAssembly
theorem tags_small {u₀ u₁:I→ K} {q:ℕ} {f:B6402HardFactor.Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (cap: ∀ i,d.D.k i≤3) (charge:B6407LabelAlphabet.charge f<268800):
  (tags47 d.D).card≤268799:=by
 have sub:tags47 d.D ⊆ B6407LabelAlphabet.exceptions f ∪ B6407LabelAlphabet.forced f:=by
  intro i hi
  obtain ⟨hb,ha⟩:=(Finset.mem_filter.mp hi).2
  have hc:=cap i
  by_cases h:d.D.k i=2
  ·refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ h,?_⟩)
   exact (d.slopeFibre i).mp ((slope_fibre_zero_iff_of_positive (D:=d.D) i (by omega)
    (by omega)).mpr ⟨ha,native_middle_root_of_high_site (D:=d.D) i hb⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];omega⟩)
 have:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
 unfold B6407LabelAlphabet.charge at charge
 omega
private theorem middle_nonzero72 (bn:D.gj 1≠0)
    (gate:cost D+2*(D.n0+D.n1)<518826) :
    (D.gj 2*D.gj 1).derivative≠0 := by
 intro zero
 obtain ⟨g,sq⟩:=(derivative_eq_zero_iff_sq _).mp zero
 have gn:g≠0:=by
  intro z
  exact (mul_ne_zero D.g2_ne_zero bn) (sq.trans (by simp [z]))
 have site (i:I) (hi:i∈nativeHighSites D):(X-C (BinaryIRSProfile.domain i))^1∣g:=by
  rw[pow_one]
  apply dvd_iff_isRoot.mpr
  have v:=congrArg (eval (BinaryIRSProfile.domain i)) sq
  rw[eval_mul,eval_pow,native_middle_root_of_high_site i (Finset.mem_filter.mp hi).2,mul_zero] at v
  exact sq_eq_zero_iff.mp v.symm
 have bound:=sum_ord_le_natDegree_of_dvd (nativeHighSites D) BinaryIRSProfile.domain
  BinaryIRSProfile.domain.injective g gn (fun _=> 1) site
 simp only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one,nativeHighSites_card] at bound
 have deg:=congrArg natDegree sq
 rw[natDegree_mul D.g2_ne_zero bn,natDegree_pow] at deg
 have a:=D.natDegree_gj_le 2
 have b:=D.natDegree_gj_le 1
 have n:=D.n_sum_eq_N
 have lo:=D.hWF_lo
 unfold cost at gate
 norm_num [wY,N] at gate a b n lo
 omega

theorem roots72 (bn:D.gj 1≠0) (gate:cost D+2*(D.n0+D.n1)<518826) :
  ∃ p q r:K[X],q≠0∧p^2=(D.gj 2*D.gj 0).derivative ∧
   q^2=(D.gj 2*D.gj 1).derivative∧r^2=(D.gj 1*D.gj 0).derivative:=by
 have square (a:K[X]):∃ b:K[X],a.derivative=b^2:=
  (derivative_eq_zero_iff_sq _).mp (derivative_twice_zero a)
 obtain ⟨q,hq⟩:=square (D.gj 2*D.gj 1)
 obtain ⟨p,hp⟩:=square (D.gj 2*D.gj 0)
 obtain ⟨r,hr⟩:=square (D.gj 1*D.gj 0)
 exact ⟨p,q,r,fun z=>middle_nonzero72 bn gate (hq.trans (by simp [z])),hp.symm,hq.symm,hr.symm⟩

theorem middle_zero_op (D:KerD45Data) (κ:K[X]) (mid:D.gj 1=0)
  (sh:cost D+2*(D.n0+D.n1)<518826)
  (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative) (kd:κ.natDegree≤0):
  op (D.gj 2) κ (Ndom*D.gj 0)=0:=by
 by_contra hn
 let T:=nativeHighSites D
 have dv (i:I) (hi:i∈T):(X-C (BinaryIRSProfile.domain i))^4 ∣
   op (D.gj 2) κ (Ndom*D.gj 0):=by
  have d:2≤ D.k i:=(Finset.mem_filter.mp hi).2
  have h:=op_local_dvd (D.gj 2) (D.gj 1) (D.gj 0) 1 (C (D.y i)) Ndom κ mh
   (by simp) (BinaryIRSProfile.domain i) (D.y i) (locator_root i) (by simp)
   (by simp[mid]) ((pow_dvd_pow _ (by omega:3≤2*D.k i-1)).trans (recv47 D i))
  simpa [mid] using h
 have low:=sum_ord_le_natDegree_of_dvd T BinaryIRSProfile.domain
  BinaryIRSProfile.domain.injective _ hn (fun _=> 4) dv
 simp only[Finset.sum_const,smul_eq_mul,T,nativeHighSites_card] at low
 have ub:=op_degree (D.gj 2) κ (Ndom*D.gj 0) (cost D) (2097152+(D.gj 0).natDegree)
  (degABC D).1 kd (by exact natDegree_mul_le.trans (by rw[locator_degree]))
 have c:=(degABC D).2.2
 have card:=D.n_sum_eq_N
 have few:=D.n3_2nt_le
 norm_num[wY,N] at c card few
 unfold cost at *
 norm_num[wY] at *
 omega
theorem middle_zero_opSite (S:KerD45Syzygy D) (κ:K[X]) (mid:D.gj 1=0)
  (sh:cost D+2*(D.n0+D.n1)<518826)
  (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative) (kd:κ.natDegree≤0):
  OpSite S κ=0:=by
 unfold OpSite
 rw[mid,zero_mul,zero_add,←mul_assoc,mul_comm (Ndom*D.gj 0),
  op_mul_flat _ _ _ _ (derivative_square _) (by rw[hasse2_square,derivative_comp_square];simp),
  middle_zero_op D κ mid sh mh kd,mul_zero]
theorem op_zero_p0 (cross:ShortCross64 D) (S:KerD45Syzygy D) (p0:S.P0=0) (κ:K[X])
  (sh:1000*cost D+1280*(D.n0+D.n1)≤314511000+1210*D.n3)
  (sh63:1000*cost D+1268*(D.n0+D.n1)≤314895000+1186*D.n3)
  (plane:cost D+2*(D.n0+D.n1)<518826) (small:2097163+11*D.n3≤7*cost D+8*(D.n0+D.n1)→26*cost D+30*(D.n0+D.n1)+2*(tags47 D).card≤8388648+32*D.n3)
  (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative) (kd:κ.natDegree≤0):
  OpSite S κ=0:=by
 by_cases mid:D.gj 1=0
 ·exact middle_zero_opSite S κ mid plane mh kd
 obtain ⟨p,q,r,qn,p2,q2,r2⟩:=roots72 mid plane
 by_contra h
 obtain ⟨f⟩:=frame47 S p q r κ p0 p2 q2 r2 sh sh63 mh kd h
 have fn:f.q≠0:=by
  intro z
  apply middle_nonzero72 mid plane
  rw[←f.q2,z,zero_pow (by decide)]
 obtain ⟨a⟩:=f.panel_nonzero cross mid fn
 apply a.noPanel (algebraMap K (AlgebraicClosure K))
 apply small
 have xs:=f.cap.syz
 have high:=f.cap.high
 have raw:=f.cap.raw
 rw[loc_deg,low_card] at xs raw
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
open B6407NativeLabelAssembly
open B6407GateOrdinary (count)
attribute [local irreducible] Ndom
section
theorem Twin.deriv_zero {S:KerD45Syzygy D} (f:Twin S) (tags:(tags47 D).card+2*D.n3≤268799) (small:1000000*cost D+1233000*(D.n0+D.n1)+59310*(tags47 D).card≤300628369966+1119310*D.n3+59310*(denominator (D.gj 2)).natDegree):
  f.C0.derivative=0:=by
 by_contra nz
 exact f.endContradiction65 (algebraMap K (AlgebraicClosure K)) tags small nz
theorem form47 (D:KerD45Data) (cross:ShortCross64 D)
  (sh:1000*cost D+1280*(D.n0+D.n1)≤314511000+1210*D.n3)
  (sh63:1000*cost D+1268*(D.n0+D.n1)≤314895000+1186*D.n3)
  (plane:cost D+2*(D.n0+D.n1)<518826) (small:2097163+11*D.n3≤7*cost D+8*(D.n0+D.n1)→26*cost D+30*(D.n0+D.n1)+2*(tags47 D).card≤8388648+32*D.n3):
  FourthForm47 D:=by
 intro S
 by_cases gate:FourthGate47 S
 ·exact Or.inl gate
 obtain ⟨κ,kd,mh⟩:=locator_operator_coefficient
 have pass:OpSite S κ=0→FourthGate47 S:=fun h=> ⟨κ,kd,mh,h⟩
 by_cases p0:S.P0=0
 ·exact Or.inl (pass (op_zero_p0 cross S p0 κ sh sh63 plane small mh kd))
 by_cases mid:D.gj 1=0
 ·exact Or.inl (pass (middle_zero_opSite S κ mid plane mh kd))
 obtain ⟨p,q,r,qn,p2,q2,r2⟩:=roots72 mid plane
 by_cases hn:OpSite S κ=0
 ·exact Or.inl (pass hn)
 obtain ⟨f⟩:=twin47 S p q r κ p0 p2 q2 r2 mid qn sh sh63 mh kd hn
 refine Or.inr ⟨p0,?_,mid,gate⟩
 intro sq
 unfold FourthSquare47 at sq
 have coeff:C (Ndom.coeff 1)=C f.μ:=locator_structure.1.symm.trans f.md
 rw[coeff,←f.q2] at sq
 have eq:(f.q*loc (low D))^2=C f.μ*D.gj 2*f.m:=by
  apply mul_left_cancel₀ ndomN
  linear_combination -(loc (low D))^2*sq+C f.μ*D.gj 2*f.mm
 have kill:Ndom*f.g^2=0:=by linear_combination eq-f.qq
 exact mul_ne_zero ndomN (pow_ne_zero _ f.gn) kill
open B6407H16Total (exceptionalCount)
open B6407MixedTotal (regular)
theorem tags_tight48 {u₀ u₁:I→ K} {q:ℕ} {f:B6402HardFactor.Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (cap: ∀ i,d.D.k i≤3):
  (tags47 d.D).card≤ exceptionalCount f+count f.k 3:=by
 have sub:tags47 d.D ⊆ B6407LabelAlphabet.exceptions f ∪ B6407LabelAlphabet.forced f:=by
  intro i hi
  obtain ⟨hb,ha⟩:=(Finset.mem_filter.mp hi).2
  have hc:=cap i
  by_cases h:d.D.k i=2
  ·refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ h,?_⟩)
   exact (d.slopeFibre i).mp ((slope_fibre_zero_iff_of_positive (D:=d.D) i (by omega)
    (by omega)).mpr ⟨ha,native_middle_root_of_high_site (D:=d.D) i hb⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];omega⟩)
 have:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (B6407LabelFibre.exceptional f)
 have e:B.filter (B6407LabelFibre.exceptional f)=B6407LabelAlphabet.exceptions f:=by
  unfold B B6407LabelAlphabet.exceptions
  rw[Finset.filter_filter]
 have r:B.filter (fun i=> ¬ B6407LabelFibre.exceptional f i)=regular f:=by
  unfold B regular
  rw[Finset.filter_filter]
 rw[e,r] at eq
 have he:exceptionalCount f=B.card-(regular f).card:=rfl
 change (tags47 d.D).card≤(B6407LabelAlphabet.exceptions f).card+count f.k 3 at this
 omega
theorem native47 {u₀ u₁:I→ K} {q:ℕ} {f:B6402HardFactor.Model u₀ u₁ q}
  (charge:B6407LabelAlphabet.charge f<268800)
  (short:1000*(f.WF-5242874)+1280*(2*count f.k 0+count f.k 1)≤314511000+1210*count f.k 3)
  (short63:1000*(f.WF-5242874)+1268*(2*count f.k 0+count f.k 1)≤314895000+1186*count f.k 3)
  (pl:f.WF-5242874+2*(count f.k 0+count f.k 1)≤518825)
  (save:2097163+11*count f.k 3≤7*(f.WF-5242874)+8*(count f.k 0+count f.k 1) →
   26*(f.WF-5242874)+30*(count f.k 0+count f.k 1)+2*(exceptionalCount f+count f.k 3)≤8388648+32*count f.k 3)
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (cap: ∀ i,d.D.k i≤3) (cross:ShortCross64 d.D):FourthForm47 d.D:=by
 have hc: ∀i,f.k i≤3:=fun i=> d.orders ▸ cap i
 have hs:=B6407GateOrdinary.same_counts d hc
 refine form47 _ cross ?_ ?_ ?_ ?_
 ·rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
  norm_num[wY];omega
 ·rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
  norm_num[wY];omega
 ·rw[cost,d.weight,hs.1,hs.2.1]
  norm_num[wY];omega
 ·intro j
  have tg:=tags_tight48 d cap
  rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2] at j
  norm_num[wY] at j
  specialize save (by omega)
  rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
  norm_num[wY];omega
end

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitAbSpread60

section UnitGroupOfFourthMatrixJets47
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 850000
noncomputable def zc47 (q:ℕ) (z:K):K[X]:=C (z^q)^2
noncomputable def cubic47 (x a b c d:K[X]):K[X]:=a+x*b+x^2*c+x^3*d
theorem zc47_unit {q:ℕ} (hq:q=1∨q=2) {y z:K} (h:y≠z):
  IsUnit (zc47 q y-zc47 q z):=by
 rw[zc47,zc47,← map_pow,← map_pow,← map_sub,isUnit_C,isUnit_iff_ne_zero,sub_ne_zero]
 intro eq
 have e:y^q=z^q:=frobenius_inj K 2 (by simpa only [frobenius_def] using eq)
 rcases hq with rfl|rfl
 ·exact h (by simpa only [pow_one] using e)
 exact h (frobenius_inj K 2 (by simpa only [frobenius_def] using e))
theorem zc47_const (q:ℕ) (z:K):zc47 q z=C ((z^q)^2):=(map_pow _ _ _).symm
theorem zc47_deg (q:ℕ) (z:K):(zc47 q z).natDegree=0:=by
 rw[zc47_const,natDegree_C]
theorem cubic47_closed {q:ℕ} (hq:q=1∨q=2) {S:Finset K} (hs:4≤ S.card)
  (P:K[X]→ Prop) (sub: ∀{u v},P u→P v→P (u-v))
  (mul: ∀(x:K[X]) {u},x.natDegree=0→P u→P (x*u))
  (cancel: ∀ {x u},IsUnit x→P (x*u)→P u)
  {a b c d:K[X]} (f: ∀ z∈S,P (cubic47 (zc47 q z) a b c d)):
  P a∧P b∧P c∧P d:=by
 obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega:0< S.card)
 have f2: ∀ z∈S.erase i,P (b+zc47 q i*c+(zc47 q i)^2*d+
   zc47 q z*(c+zc47 q i*d)+(zc47 q z)^2*d):=by
  intro z hz
  obtain ⟨n,m⟩:=Finset.mem_erase.mp hz
  apply cancel (zc47_unit hq n)
  convert sub (f z m) (f i hi) using 1
  unfold cubic47
  ring
 have h2:=Finset.card_erase_of_mem hi
 obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega:0<(S.erase i).card)
 have f1: ∀ z∈(S.erase i).erase j,P (c+zc47 q i*d+zc47 q j*d+zc47 q z*d):=by
  intro z hz
  obtain ⟨n,m⟩:=Finset.mem_erase.mp hz
  apply cancel (zc47_unit hq n)
  convert sub (f2 z m) (f2 j hj) using 1
  ring
 have h1:=Finset.card_erase_of_mem hj
 obtain ⟨k,hk⟩:=Finset.card_pos.mp (by omega:0<((S.erase i).erase j).card)
 have h0:=Finset.card_erase_of_mem hk
 obtain ⟨l,hl⟩:=Finset.card_pos.mp (by omega:0<(((S.erase i).erase j).erase k).card)
 obtain ⟨n,m⟩:=Finset.mem_erase.mp hl
 have hd:P d:=by
  apply cancel (zc47_unit hq n)
  convert sub (f1 l m) (f1 k hk) using 1
  ring
 have dp: ∀ z,P (zc47 q z*d):=fun z=> mul _ (zc47_deg q z) hd
 have hc:P c:=by
  convert sub (sub (sub (f1 k hk) (dp k)) (dp j)) (dp i) using 1
  ring
 have hb:P b:=by
  convert sub (sub (sub (sub (sub (f2 j hj) (mul _ (zc47_deg q j) (dp j)))
   (mul _ (zc47_deg q j) (dp i))) (mul _ (zc47_deg q j) hc))
   (mul _ (zc47_deg q i) (dp i))) (mul _ (zc47_deg q i) hc) using 1
  ring
 refine ⟨?_,hb,hc,hd⟩
 convert sub (sub (sub (f i hi) (mul _ (zc47_deg q i) hb))
  (mul _ (zc47_deg q i) (mul _ (zc47_deg q i) hc)))
  (mul _ (zc47_deg q i) (mul _ (zc47_deg q i) (dp i))) using 1
 unfold cubic47
 ring
theorem cubic47_dvd {q:ℕ} (hq:q=1∨q=2) {S:Finset K} (hs:4≤ S.card)
  {M a b c d:K[X]} (f: ∀ z∈S,M∣cubic47 (zc47 q z) a b c d):
  M∣a∧M∣b∧M∣c∧M∣d:=
 cubic47_closed hq hs (fun u=> M∣u) (fun u v=> dvd_sub u v)
  (fun x _ _ h=> dvd_mul_of_dvd_right h x) (fun n=> n.dvd_mul_left.mp) f
theorem cubic47_deg {q:ℕ} (hq:q=1∨q=2) {S:Finset K} (hs:4≤ S.card)
  {n:ℕ} {a b c d:K[X]} (f: ∀z∈S,(cubic47 (zc47 q z) a b c d).natDegree≤ n):
  a.natDegree≤ n∧b.natDegree≤ n∧c.natDegree≤ n∧d.natDegree≤ n:=by
 refine cubic47_closed hq hs (fun u=> u.natDegree≤ n)
  (fun {u v} hu hv=> (natDegree_sub_le u v).trans (max_le hu hv)) ?_ ?_ f
 ·intro x u hx hu
  exact (natDegree_mul_le.trans (by omega):(x*u).natDegree≤ n)
 ·intro x u hx hu
  by_cases hz:u=0
  ·simp[hz]
  rw[natDegree_mul hx.ne_zero hz] at hu
  omega
private theorem cubic47_diff {q:ℕ} (hq:q=1∨q=2) {S:Finset K}
  (i:K) (F:K→K[X]):
  ∃ G:K→K[X],∀ z∈S.erase i,F i+(zc47 q z-zc47 q i)*G z=F z:=by
 have e: ∀ z,∃ v:K[X],z∈S.erase i→F i+(zc47 q z-zc47 q i)*v=F z:=by
  intro z
  by_cases h:z∈S.erase i
  ·obtain ⟨v,hv⟩:=(show zc47 q z-zc47 q i∣F z-F i from (zc47_unit hq (Finset.mem_erase.mp h).1).dvd)
   exact ⟨v,fun _=> by rw[←hv];abel⟩
  exact ⟨0,fun h'=> (h h').elim⟩
 choose G h using e
 exact ⟨G,h⟩
theorem cubic47_solve {q:ℕ} (hq:q=1∨q=2) {S:Finset K} (hs:4≤ S.card) (F:K→K[X]):
  ∃ a b c d:K[X],∃ U⊆S,4≤ U.card∧∀ z∈U,cubic47 (zc47 q z) a b c d=F z:=by
 obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega:0< S.card)
 have h2:=Finset.card_erase_of_mem hi
 obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega:0<(S.erase i).card)
 have h1:=Finset.card_erase_of_mem hj
 obtain ⟨k,hk⟩:=Finset.card_pos.mp (by omega:0<((S.erase i).erase j).card)
 have h0:=Finset.card_erase_of_mem hk
 obtain ⟨l,hl⟩:=Finset.card_pos.mp (by omega:0<(((S.erase i).erase j).erase k).card)
 obtain ⟨G,hg⟩:=cubic47_diff (S:=S) hq i F
 obtain ⟨H,hh⟩:=cubic47_diff (S:=S.erase i) hq j G
 obtain ⟨J,hu⟩:=cubic47_diff (S:=(S.erase i).erase j) hq k H
 simp only[Finset.mem_erase] at hj hk hl
 let c:=H k-zc47 q k*J l
 let a:=G j-zc47 q j*c
 let b:=c-zc47 q j*J l
 refine ⟨F i-zc47 q i*a,a-zc47 q i*b,b-zc47 q i*J l,J l,{i,j,k,l},?_,?_,?_⟩
 ·intro z hz
  simp only[Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with h|h|h|h<;>subst z
  exact hi
  exact hj.2
  exact hk.2.2
  exact hl.2.2.2
 ·have ij:=Ne.symm hj.1
  have ik:=Ne.symm hk.2.1
  have il:=Ne.symm hl.2.2.1
  have jk:=Ne.symm hk.1
  have jl:=Ne.symm hl.2.1
  have kl:=Ne.symm hl.1
  simp[ij,ik,il,jk,jl,kl]
 intro z hz
 have pack:cubic47 (zc47 q z) (F i-zc47 q i*a) (a-zc47 q i*b) (b-zc47 q i*J l) (J l) =
   F i+(zc47 q z-zc47 q i)*(G j+(zc47 q z-zc47 q j)*(H k+(zc47 q z-zc47 q k)*J l)):=by
  unfold cubic47 a b c
  ring
 rw[pack]
 simp only[Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz with h|h|h|h<;>subst z
 ·simp
 ·simp only[sub_self,zero_mul,add_zero]
  exact hg _ (Finset.mem_erase.mpr hj)
 ·rw[sub_self,zero_mul,add_zero,hh _ (by simpa only [Finset.mem_erase] using hk)]
  exact hg _ (Finset.mem_erase.mpr hk.2)
 ·rw[hu _ (by simpa only [Finset.mem_erase] using hl),
   hh _ (by simpa only [Finset.mem_erase] using hl.2)]
  exact hg _ (Finset.mem_erase.mpr hl.2.2)
end
section
open B6401ContactKerD B6401QuotInterp
private theorem dcontact (D:KerD45Data):
  D.f0.eval D.P+D.P.derivative*D.f1.eval D.P=0:=by
 have hFdeg:D.F.natDegree≤1:=by
  unfold F
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _=> ?_)
  dsimp only[Function.comp_apply]
  have hm:=(mem_kerDIdxFinset_iff wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  refine natDegree_mul_le.trans ?_
  have h1:(cC (D.f_coord e)).natDegree=0:=by unfold cC;simp
  have h2:(kerDBasisPoly (A:=Fld) e.1).natDegree≤ e.1.1+e.1.2.1:=by
   unfold kerDBasisPoly cR cY cX
   refine natDegree_mul_le.trans ?_
   have hb:((C X^2:ContactPoly Fld)^e.1.2.2.1).natDegree=0:=by
    rw[← map_pow,← map_pow,natDegree_C]
   rw[hb,add_zero]
   refine natDegree_mul_le.trans ?_
   have ha:((C (C X)^2:ContactPoly Fld)^e.1.2.2.2).natDegree=0:=by
    rw[← map_pow,← map_pow,natDegree_C]
   rw[ha,add_zero]
   refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le _) ?_)
   refine natDegree_pow_le.trans ?_
   have hlin:(C X+C (C X)*X:ContactPoly Fld).natDegree≤1:=
    (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
   simpa only [mul_one] using (Nat.mul_le_mul_left e.1.2.1 hlin)
  omega
 have hv:evalContact D.F D.P=0:=by unfold F;exact D.hFvan
 rw[B6407ScalarSecant.eval_linear D.F hFdeg] at hv
 rw[mul_comm D.P.derivative];unfold f0 f1;exact hv
theorem fp_eq (D:KerD45Data):
  D.f1.eval D.P=D.gj 2*D.P^4+D.gj 1*D.P^2+D.gj 0:=by
 rw[D.f1_eq_sum,Fin.sum_univ_three]
 norm_num[eval_add,eval_mul,eval_C,eval_X]
 ring
theorem up_fp (S:KerD45Syzygy D):(S.UP*D.f1.eval D.P).derivative=0:=by
 have one (j:Fin 3):(S.UP*D.gj j).derivative=
   delta S*((D.Pj j).comp (X^2)+D.P*(D.Bj j).comp (X^2)+D.P.derivative*D.gj j):=by
  rw[UP,add_mul,mul_comm S.R,derivative_add,syzygy_derivative,derivative_mul,
    derivative_mul,derivative_comp_square,gj_derivative]
  unfold delta;ring
 have two:=dcontact D
 rw[D.f0_eq_sum,Fin.sum_univ_three,fp_eq] at two
 norm_num[eval_add,eval_mul,eval_C,eval_X] at two
 rw[fp_eq,mul_add,mul_add,←mul_assoc,←mul_assoc S.UP,
   derivative_add,derivative_add,derivative_mul,derivative_fourth,one,
   derivative_mul,derivative_square,one,one]
 linear_combination delta S*two
noncomputable def fits47 (S:KerD45Syzygy D):=highPlaneSites S ∩ D.Az
structure Shift (S:KerD45Syzygy D) where
 L0:K[X]
 T0:K[X]
 ln:L0≠0
 tn:T0≠0
 lu:S.UP=loc (fits47 S)*L0
 tf:D.f1.eval D.P=loc (fits47 S)^3*T0
 ltflat:(L0*T0).derivative=0
 ld:(loc (fits47 S)).natDegree+L0.natDegree≤(delta S).natDegree+wY+over47 S
 td:3*(loc (fits47 S)).natDegree+T0.natDegree≤4*wY+cost D
theorem shift47 (S:KerD45Syzygy D):Nonempty (Shift S):=by
 have lu:loc (fits47 S)∣S.UP:=by
  rw[←pow_one (loc (fits47 S))]
  apply loc_dvd_pow
  intro j h
  obtain ⟨u,a⟩:=Finset.mem_inter.mp h
  rw[pow_one]
  exact S.dvd_UP_of_isU0 j a (Finset.mem_filter.mp (Finset.mem_filter.mp u).1).2
 have tf:loc (fits47 S)^3∣D.f1.eval D.P:=by
  apply loc_dvd_pow
  intro j h
  obtain ⟨u,a⟩:=Finset.mem_inter.mp h
  have:=(Finset.mem_filter.mp u).2
  exact (pow_dvd_pow _ (by omega:3≤2*D.k j-1)).trans (D.pow_dvd_f1_eval_P j a)
 obtain ⟨L0,hL⟩:=lu
 obtain ⟨T0,hT⟩:=tf
 have an:=loc_nonzero (fits47 S)
 have ln:=right_ne_zero_of_mul (show loc (fits47 S)*L0≠0 by rw[←hL];exact S.UP_ne_zero)
 have tn:=right_ne_zero_of_mul (show loc (fits47 S)^3*T0≠0 by rw[←hT];exact D.f1_eval_P_ne_zero)
 refine ⟨⟨L0,T0,ln,tn,hL,hT,?_,?_,?_⟩⟩
 ·have eq:=up_fp S
  rw[hL,hT,show loc (fits47 S)*L0*(loc (fits47 S)^3*T0)=loc (fits47 S)^4*(L0*T0) by ring,
    derivative_mul,derivative_fourth,zero_mul,zero_add] at eq
  exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ an)
 ·have e:=S.natDegree_UP_le_max
  rw[hL,natDegree_mul an ln] at e
  unfold delta over47;unfold delta
  rw[natDegree_comp_X_sq];omega
 ·have e:=D.natDegree_f1_eval_P_le
  rw[hT,natDegree_mul (pow_ne_zero _ an) tn,natDegree_pow] at e
  have:=D.hWF_lo
  unfold cost;norm_num[wY] at *;omega
end
section
set_option maxHeartbeats 650000
open B6407NativeLabelAssembly
structure Family47 (S:Finset K) (q:ℕ) where
 a:K→K[X]
 b:K→K[X]
 c:K→K[X]
 H:K[X]
 Y0:K[X]
 Y1:K[X]
 hn:H≠0
 hd:2005064≤ H.natDegree
 hu:H.natDegree≤2097152
 hs:Squarefree H
 an: ∀ z∈S,a z≠0
 ad: ∀ z∈S,(a z).natDegree≤361975
 bd: ∀ z∈S,(b z).natDegree≤361975
 cd: ∀ z∈S,(c z).natDegree≤4556275
 cf: ∀z∈S,(c z).natDegree≤2459123+H.natDegree
 fit: ∀ z∈S,H^3∣c z+a z*(Y0+C (z^q)*Y1)^4+H*b z*(Y0+C (z^q)*Y1)^2
 support: ∀ z∈S,(a z).natDegree+1735177≤H.natDegree
 noRoot: ∀ z∈S,∀ N T:K[X],T≠0→a z*N^4+H*b z*T^2*N^2+c z*T^4=0→False
 roots52:K[X]
 rootRows52:∀z∈S,roots52∣a z∧roots52^2∣b z ∧
  (a z).natDegree≤(min 322279 (314511+21*roots52.natDegree/100))+roots52.natDegree∧(b z).natDegree≤(min 322279 (314511+21*roots52.natDegree/100))+roots52.natDegree
 support53:∀z∈S,(a z).natDegree+2097152≤(min 322279 (314511+21*roots52.natDegree/100))+roots52.natDegree+H.natDegree
 cf60:∀z∈S,(c z).natDegree≤2097148+(min 322279 (314511+21*roots52.natDegree/100))+roots52.natDegree+H.natDegree
 rootsHigh64:∀ z∈S,roots52∣H
 fit67:∀z∈S,H^3*roots52^2∣c z+a z*(Y0+C (z^q)*Y1)^4+H*b z*(Y0+C (z^q)*Y1)^2
 tight70:∀z∈S,0≤2097152-H.natDegree→
  (a z).natDegree+2097152≤((3222790-3*(2097152-H.natDegree))/10)+roots52.natDegree+H.natDegree ∧
  (c z).natDegree≤2097148+((3222790-3*(2097152-H.natDegree))/10)+roots52.natDegree+H.natDegree
namespace Family47
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
def Dependent:Prop:=
 ∃ U V R T:K[X],(U≠0∨V≠0∨R≠0∨T≠0) ∧
   ∀ z∈S,f.a z*(U+C (z^q)^4*V)=f.b z*(R+C (z^q)^2*T)
def Linear:Prop:=
 ∃ U V R:K[X],R≠0∧∀ z∈S,f.a z*(U+C (z^q)^2*V)=f.b z*R
end Family47
end
section
set_option maxHeartbeats 850000
namespace Family47
section
theorem unit47 {p:K[X]} (pn:p≠0):IsUnit p↔p.natDegree=0:=by
 rw[isUnit_iff_degree_eq_zero,degree_eq_natDegree pn]
 simp
theorem reduce47 (a b:K[X]) (an:a≠0∨b≠0):
  ∃ c A B:K[X],c≠0∧a=c*A∧b=c*B∧IsCoprime A B:=by
 let c:=EuclideanDomain.gcd a b
 obtain ⟨A,hA⟩:c∣a:=EuclideanDomain.gcd_dvd_left ..
 obtain ⟨B,hB⟩:c∣b:=EuclideanDomain.gcd_dvd_right ..
 have cn:c≠0:=by
  intro z
  rw[z,zero_mul] at hA hB
  exact an.elim (fun h=> h hA) (fun h=> h hB)
 refine ⟨c,A,B,cn,hA,hB,EuclideanDomain.gcdA a b,EuclideanDomain.gcdB a b,?_⟩
 apply mul_left_cancel₀ cn
 rw[mul_one]
 calc
  _=a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b:=by
   linear_combination -(EuclideanDomain.gcdA a b)*hA-(EuclideanDomain.gcdB a b)*hB
  _=c:=(EuclideanDomain.gcd_eq_gcd_ab a b).symm
theorem sumDiv47 {S:Finset K} (M:K[X]) (mn:M≠0) (d:K→ K[X])
  (hd: ∀z∈S,d z∣M)
  (few: ∀ p:K[X],¬IsUnit p→(S.filter fun z=> p∣d z).card≤3):
  ∑ z∈S,(d z).natDegree≤3*M.natDegree:=by
 by_cases u:IsUnit M
 ·have eq: ∑ z∈S,(d z).natDegree=0:=Finset.sum_eq_zero fun z hz=> by
   have n:=isUnit_of_dvd_unit (hd z hz) u
   exact (unit47 n.ne_zero).mp n
  omega
 obtain ⟨p,hp,c,mc⟩:=WfDvdMonoid.exists_irreducible_factor u mn
 have pn:=hp.ne_zero
 have cn:c≠0:=right_ne_zero_of_mul (mc ▸ mn:p*c≠0)
 have pd:0< p.natDegree:=Nat.pos_of_ne_zero (mt (unit47 pn).mpr hp.not_isUnit)
 have md:M.natDegree=p.natDegree+c.natDegree:=by rw[mc,natDegree_mul pn cn]
 have drop: ∀z∈S,∃ v:K[X],v∣c∧v∣d z ∧
   (d z).natDegree=v.natDegree+(if p∣d z then p.natDegree else 0):=by
  intro z hz
  have dM:=hd z hz
  have dn:=ne_zero_of_dvd_ne_zero mn dM
  rw[mc] at dM
  by_cases h:p∣d z
  ·obtain ⟨v,hv⟩:=h
   rw[hv] at dM dn
   refine ⟨v,(mul_dvd_mul_iff_left pn).mp dM,hv ▸ dvd_mul_left _ _,?_⟩
   rw[ite_eq_left (show p∣d z from ⟨v,hv⟩),hv,natDegree_mul pn (right_ne_zero_of_mul dn)]
   omega
  ·have hcop:=(hp.coprime_iff_not_dvd.mpr h).symm
   exact ⟨d z,hcop.dvd_of_dvd_mul_left dM,dvd_refl _,by rw[ite_eq_right h,Nat.add_zero]⟩
 choose! e ed ed' he using drop
 have hh: ∀ t:K[X],¬IsUnit t→(S.filter fun z=> t∣e z).card≤3:=by
  intro t ht
  apply le_trans _ (few t ht)
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hz,he'⟩:=Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hz,he'.trans (ed' z hz)⟩
 have hsum:=sumDiv47 (S:=S) c cn e ed hh
 rw[Finset.sum_congr rfl he,Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,
   smul_eq_mul]
 have lim:=Nat.mul_le_mul_right p.natDegree (few p hp.not_isUnit)
 omega
termination_by M.natDegree
decreasing_by omega
theorem manyUnit47 {S:Finset K} {M:K[X]} (mn:M≠0) (d:K→ K[X])
  (hd: ∀z∈S,d z∣M)
  (few: ∀ p:K[X],¬IsUnit p→(S.filter fun z=> p∣d z).card≤3):
  S.card≤(S.filter fun z=> IsUnit (d z)).card+3*M.natDegree:=by
 have e:(S.filter fun z=> ¬IsUnit (d z)).card≤3*M.natDegree:=by
  apply le_trans _ (sumDiv47 M mn d hd few)
  have pt (z:K) (hz:z∈S):
    (if ¬IsUnit (d z) then 1 else 0)≤(d z).natDegree:=by
   split
   ·rename_i h
    have:=mt (unit47 (ne_zero_of_dvd_ne_zero mn (hd z hz))).mpr h
    omega
   exact Nat.zero_le _
  simpa only [Finset.sum_boole,Nat.cast_id] using Finset.sum_le_sum pt
 have:=Finset.card_filter_add_card_filter_not (s:=S) (fun z=> IsUnit (d z))
 omega
end
section
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable def ax47 (x R T:K[X]):=R+x*T
noncomputable def bx47 (x U V W:K[X]):=U+x*V+x^2*W
noncomputable def rs47 (R T U V W:K[X]):=T^2*U-R*T*V+R^2*W
theorem rs47_ideal (x R T U V W:K[X]):
  rs47 R T U V W=T^2*bx47 x U V W+ax47 x R T*((R-x*T)*W-T*V):=by
 unfold ax47 bx47 rs47
 ring
structure Pair47 (lin:Prop) (R T U V W:K[X]):Prop where
 active: ∀z∈S,ax47 (zc47 q z) R T≠0
 rel: ∀z∈S,f.a z*bx47 (zc47 q z) U V W=f.b z*ax47 (zc47 q z) R T
 low:lin→T=0∧W=0
 high: ¬lin→V=0∧rs47 R T U V W≠0
def primitivePair47 (R T U V W:K[X]):Prop:=
 ∀d:K[X],d∣R→d∣T→d∣U→d∣V→d∣W→IsUnit d
variable {f} {R T U V W:K[X]} {lin:Prop}
theorem primitive47 {R T U V W:K[X]} (s:Pair47 f lin R T U V W) (hs:4≤ S.card):
  ∃ r t u v w:K[X],Pair47 f lin r t u v w∧primitivePair47 r t u v w:=by
 by_cases ok:primitivePair47 R T U V W
 ·exact ⟨R,T,U,V,W,s,ok⟩
 unfold primitivePair47 at ok
 push Not at ok
 obtain ⟨d,⟨r,rfl⟩,⟨t,rfl⟩,⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩,nd⟩:=ok
 have ha (x:K[X]):ax47 x (d*r) (d*t)=d*ax47 x r t:=by unfold ax47;ring
 have hb (x:K[X]):bx47 x (d*u) (d*v) (d*w)=d*bx47 x u v w:=by unfold bx47;ring
 obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega:0< S.card)
 have dn:d≠0:=by
  have:=s.active i hi
  rw[ha] at this
  exact left_ne_zero_of_mul this
 have sx:Pair47 f lin r t u v w:=by
  constructor
  ·intro z hz
   have:=s.active z hz
   rw[ha] at this
   exact right_ne_zero_of_mul this
  ·intro z hz
   have e:=s.rel z hz
   rw[ha,hb,mul_left_comm,mul_left_comm (f.b z)] at e
   exact mul_left_cancel₀ dn e
  ·intro h
   obtain ⟨a,b⟩:=s.low h
   exact ⟨(mul_eq_zero.mp a).resolve_left dn,(mul_eq_zero.mp b).resolve_left dn⟩
  ·intro h
   obtain ⟨a,b⟩:=s.high h
   refine ⟨(mul_eq_zero.mp a).resolve_left dn,fun z=> b ?_⟩
   calc
    _=d^3*rs47 r t u v w:=by unfold rs47;ring
    _=0:=by rw[z,mul_zero]
 have dp:0< d.natDegree:=Nat.pos_of_ne_zero (mt (unit47 dn).mpr nd)
 have lt:max r.natDegree t.natDegree < max (d*r).natDegree (d*t).natDegree:=by
  by_cases rn:r=0
  ·have nn:t≠0:=by
    intro z
    have:=sx.active i hi
    simp[ax47,rn,z] at this
   rw[rn,natDegree_zero,natDegree_mul dn nn]
   omega
  by_cases tn:t=0
  ·rw[tn,natDegree_zero,natDegree_mul dn rn]
   omega
  rw[natDegree_mul dn rn,natDegree_mul dn tn]
  omega
 exact primitive47 sx hs
termination_by max R.natDegree T.natDegree
decreasing_by subst_vars;exact lt
theorem Pair47.control (s:Pair47 f lin R T U V W) (hq:q=1∨q=2) (hs:4≤ S.card):
  ∃ M:K[X],M≠0∧M.natDegree≤361975+3*max R.natDegree T.natDegree ∧
   ∀z∈S,∀d:K[X],d∣ax47 (zc47 q z) R T→d∣bx47 (zc47 q z) U V W→d∣M:=by
 by_cases l:lin
 ·obtain ⟨ht,_⟩:=s.low l
  obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega:0< S.card)
  have h:=s.active i hi
  rw[ax47,ht,mul_zero,add_zero] at h
  refine ⟨R,h,by omega,?_⟩
  intro z hz d a b
  simpa only [ax47,ht,mul_zero,add_zero] using a
 obtain ⟨v,n⟩:=s.high l
 let k:=361975+max R.natDegree T.natDegree
 have cap (z:K) (hz:z∈S):
   (cubic47 (zc47 q z) U V W 0).natDegree≤ k:=by
  have hz0:(ax47 (zc47 q z) R T).natDegree≤ max R.natDegree T.natDegree:=by
   unfold ax47
   apply (natDegree_add_le _ _).trans
   exact max_le_max le_rfl (by rw[zc47_const];exact natDegree_C_mul_le _ _)
  have hp:(f.a z*bx47 (zc47 q z) U V W).natDegree≤ k:=by
   rw[s.rel z hz]
   exact natDegree_mul_le.trans (Nat.add_le_add (f.bd z hz) hz0)
  rw[cubic47,mul_zero,add_zero]
  change (bx47 (zc47 q z) U V W).natDegree≤ k
  by_cases nn:bx47 (zc47 q z) U V W=0
  ·simp[nn]
  rw[natDegree_mul (f.an z hz) nn] at hp
  omega
 obtain ⟨bu,_,bw,_⟩:=cubic47_deg hq hs cap
 refine ⟨rs47 R T U V W,n,?_,?_⟩
 ·rw[rs47,v,mul_zero,sub_zero]
  have a1:=natDegree_mul_le (p:=T^2) (q:=U)
  have a2:=natDegree_mul_le (p:=R^2) (q:=W)
  rw[natDegree_pow] at a1 a2
  dsimp[k] at bu bw
  exact (natDegree_add_le _ _).trans (by omega)
 ·intro z hz d a b
  rw[rs47_ideal (zc47 q z)]
  exact dvd_add (dvd_mul_of_dvd_right b _) (dvd_mul_of_dvd_left a _)
end
section
theorem scale47 (a b E D:K[X]) (an:a≠0) (en:E≠0) (eq:a*D=b*E):
  ∃ n d:K[X],n≠0∧d≠0∧n*E=d*a∧n*D=d*b∧IsCoprime d n∧d∣E∧d∣D:=by
 obtain ⟨m,n,d,mn,h1,h2,cop⟩:=reduce47 a E (Or.inl an)
 have dn:d≠0:=right_ne_zero_of_mul (h2 ▸ en:m*d≠0)
 have nn:n≠0:=right_ne_zero_of_mul (h1 ▸ an:m*n≠0)
 have e:n*D=d*b:=by
  apply mul_left_cancel₀ mn
  rw[←mul_assoc,←mul_assoc,←h1,←h2,eq,mul_comm]
 exact ⟨n,d,nn,dn,by rw[h1,h2];ring,e,cop.symm,by rw[h2];exact dvd_mul_left _ _,
  cop.symm.dvd_of_dvd_mul_left ⟨b,e⟩⟩
theorem factor47 {a b E D n d:K[X]} (one:IsUnit d) (e:n*E=d*a) (r:n*D=d*b):
  ∃ v:K[X],a=v*E∧b=v*D:=by
 obtain ⟨v,hv⟩:=(show d∣n from one.dvd)
 rw[hv,mul_assoc] at e r
 exact ⟨v,((one.mul_right_inj).mp e).symm,((one.mul_right_inj).mp r).symm⟩
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
variable {R T U V W:K[X]} {lin:Prop}
theorem Pair47.many (s:Pair47 f lin R T U V W) (hq:q=1∨q=2) (hs:100000000≤ S.card)
  (prim:primitivePair47 R T U V W):
  ∃ Xs⊆S,S.card≤ Xs.card+4343700 ∧
   ∀z∈Xs,∃ v:K[X],f.a z=v*ax47 (zc47 q z) R T∧f.b z=v*bx47 (zc47 q z) U V W:=by
 obtain ⟨M,mn,md,mf⟩:=s.control hq (by omega)
 have vals (z:K) (hz:z∈S):=scale47 _ _ _ _ (f.an z hz) (s.active z hz) (s.rel z hz)
 choose! n d nn dn left right cop da db using vals
 have div (z:K) (hz:z∈S):=mf z hz (d z) (da z hz) (db z hz)
 have few (p:K[X]) (np: ¬IsUnit p):(S.filter fun z=> p∣d z).card≤3:=by
  by_contra! h
  let B:=S.filter fun z=> p∣d z
  have e (z:K) (hz:z∈B):p∣cubic47 (zc47 q z) R T 0 0:=by
   obtain ⟨i,j⟩:=Finset.mem_filter.mp hz
   simpa only [cubic47,ax47,mul_zero,add_zero] using j.trans (da z i)
  have v (z:K) (hz:z∈B):p∣cubic47 (zc47 q z) U V W 0:=by
   obtain ⟨i,j⟩:=Finset.mem_filter.mp hz
   simpa only [cubic47,bx47,mul_zero,add_zero] using j.trans (db z i)
  have hb:4≤ B.card:=h
  obtain ⟨i,j,_⟩:=cubic47_dvd hq hb e
  obtain ⟨k,l,m,_⟩:=cubic47_dvd hq hb v
  exact np (prim p i j k l m)
 have sm:=sumDiv47 M mn d div few
 let k:=3*M.natDegree/99999997
 let A:=S.filter fun z=> (d z).natDegree≤ k
 have hA:4≤ A.card:=by
  by_contra! no
  let B:=S.filter fun z=> ¬(d z).natDegree≤ k
  have size:A.card+B.card=S.card:=Finset.card_filter_add_card_filter_not ..
  have low:99999997*(k+1)≤3*M.natDegree:=calc
   _≤ B.card*(k+1):=Nat.mul_le_mul_right _ (by omega)
   _ = ∑ _z∈B,(k+1):=by rw[Finset.sum_const,smul_eq_mul]
   _ ≤ ∑ z∈B,(d z).natDegree:=by
     apply Finset.sum_le_sum
     intro z hz
     exact Nat.lt_of_not_ge (Finset.mem_filter.mp hz).2
   _ ≤ ∑ z∈S,(d z).natDegree:=Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
   _≤3*M.natDegree:=sm
  unfold k at low
  omega
 have bound (z:K) (hz:z∈A):
   (cubic47 (zc47 q z) R T 0 0).natDegree≤ k+361975:=by
  obtain ⟨i,j⟩:=Finset.mem_filter.mp hz
  have le:(n z*ax47 (zc47 q z) R T).natDegree≤ k+361975:=by
   rw[left z i]
   exact natDegree_mul_le.trans (Nat.add_le_add j (f.ad z i))
  rw[natDegree_mul (nn z i) (s.active z i)] at le
  simp only[cubic47,mul_zero,add_zero]
  unfold ax47 at le
  omega
 obtain ⟨r,t,_⟩:=cubic47_deg hq hA bound
 have cost:3*M.natDegree≤4343700:=by unfold k at r t;omega
 refine ⟨_,Finset.filter_subset (fun z=> IsUnit (d z)) S,
  (manyUnit47 mn d div few).trans (Nat.add_le_add_left cost _),?_⟩
 intro z hz
 obtain ⟨i,j⟩:=Finset.mem_filter.mp hz
 exact factor47 j (left z i) (right z i)
end
section
theorem cubic47_transfer {q:ℕ} (hq:q=1∨q=2) {S:Finset K} (hs:4≤ S.card)
  {M a b c d:K[X]} (f: ∀z∈S,M∣cubic47 (zc47 q z) a b c d) (x:K[X]):
  M∣cubic47 x a b c d:=by
 obtain ⟨i,j,k,l⟩:=cubic47_dvd hq hs f
 exact dvd_add (dvd_add (dvd_add i (dvd_mul_of_dvd_right j _)) (dvd_mul_of_dvd_right k _))
  (dvd_mul_of_dvd_right l _)
theorem degCubic47 (q:ℕ) (z:K) {a b c d:K[X]} {n:ℕ}
  (ad:a.natDegree≤ n) (bd:b.natDegree≤ n) (cd:c.natDegree≤ n) (dd:d.natDegree≤ n):
  (cubic47 (zc47 q z) a b c d).natDegree≤ n:=by
 have cz:=zc47_deg q z
 have z1:=natDegree_mul_le (p:=zc47 q z) (q:=b)
 have z2:=natDegree_mul_le (p:=zc47 q z^2) (q:=c)
 have z3:=natDegree_mul_le (p:=zc47 q z^3) (q:=d)
 rw[natDegree_pow] at z2 z3
 exact (natDegree_add_le _ _).trans (max_le
  ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ad (by omega)))
   (by omega))) (by omega))
theorem vanish47 {H zz:K[X]} (hd:2005064≤ H.natDegree)
  (zd:zz.natDegree≤6004175) (h:H^3∣zz):zz=0:=by
 by_contra n
 have:=natDegree_le_of_dvd h n
 rw[natDegree_pow] at this
 omega
theorem linCubic47 (x a b c d g p r u v:K[X]):
  cubic47 x a b c d+g*cubic47 x p r u v =
  cubic47 x (a+g*p) (b+g*r) (c+g*u) (d+g*v):=by
 unfold cubic47
 ring
theorem cubic47_scale (x a b c d g:K[X]):
  cubic47 x (g*a) (g*b) (g*c) (g*d)=g*cubic47 x a b c d:=by
 unfold cubic47
 ring
theorem cog47 {q:ℕ} (hq:q=1∨q=2) {S:Finset K} (hs:4≤ S.card)
  {H g a b c d p r u v:K[X]}
  (e: ∀z∈S,H^3∣cubic47 (zc47 q z) a b c d+g*cubic47 (zc47 q z) p r u v)
  (x:K[X]):H^3∣cubic47 x a b c d+g*cubic47 x p r u v:=by
 simp only[linCubic47] at e ⊢
 exact cubic47_transfer hq hs e x
def Token47 (H p r u v g a b c d:K[X]):Prop:=
 g≠0∧g.natDegree≤1447900 ∧
 a.natDegree≤5642200∧b.natDegree≤5642200∧c.natDegree≤5642200∧d.natDegree≤5642200 ∧
 ∀ x:K[X],H^3∣cubic47 x a b c d+g*cubic47 x p r u v
variable {S:Finset K} {q:ℕ} {f:Family47 S q} {J:Finset K} {h:K→ K[X]} {p r u v:K[X]}
theorem mkToken47 (hq:q=1∨q=2) (s:J⊆S) (hs:4≤ J.card)
  (hn: ∀ z∈J,h z≠0) (hd: ∀ z∈J,(h z).natDegree≤361975)
  (fit: ∀ z∈J,f.H^3∣f.c z+h z*cubic47 (zc47 q z) p r u v):
  ∃ g a b c d:K[X],Token47 f.H p r u v g a b c d:=by
 obtain ⟨L,lj,lc⟩:=Finset.exists_subset_card_eq hs
 let g:= ∏ z∈L,h z
 let j:=fun z:K=> ∏ y∈L.erase z,h y
 have pd (U:Finset K) (sub:U⊆J):(∏ i∈U,h i).natDegree≤ U.card*361975:=by
  apply (natDegree_prod_le U h).trans
  have d:=Finset.sum_le_sum (s:=U) (f:=fun i=> (h i).natDegree) (g:=fun _=> 361975)
   (fun z hz=> hd z (sub hz))
  rw[Finset.sum_const,smul_eq_mul] at d
  exact d
 obtain ⟨a,b,c,d,T,tl,tc,sol⟩:=cubic47_solve hq (le_of_eq lc.symm) (fun z=> j z*f.c z)
 have bound (z:K) (hz:z∈T):(cubic47 (zc47 q z) a b c d).natDegree≤5642200:=by
  rw[sol z hz]
  have jd:=pd (L.erase z) ((Finset.erase_subset z L).trans lj)
  rw[Finset.card_erase_of_mem (tl hz),lc] at jd
  exact natDegree_mul_le.trans (Nat.add_le_add jd (f.cd z (s (lj (tl hz)))))
 obtain ⟨ad,bd,cd,dd⟩:=cubic47_deg hq tc bound
 refine ⟨g,a,b,c,d,Finset.prod_ne_zero_iff.mpr (fun z hz=> hn z (lj hz)),
  ?_,ad,bd,cd,dd,?_⟩
 ·have:=pd L lj
  rw[lc] at this
  exact this
 apply cog47 hq tc
 intro z hz
 have gg:g=j z*h z:=(Finset.prod_erase_mul L h (tl hz)).symm
 rw[sol z hz,gg,mul_assoc,←mul_add]
 exact dvd_mul_of_dvd_right (fit z (lj (tl hz))) _
theorem mulCap47 {g a:K[X]} {n:ℕ} (gn:g≠0) (h:(g*a).natDegree≤ n):
  a.natDegree≤ n:=by
 by_cases an:a=0
 ·simp[an]
 rw[natDegree_mul gn an] at h
 omega
theorem Token47.identity {g a b c d:K[X]} (t:Token47 f.H p r u v g a b c d)
  {z:K} (hz:z∈S) {h:K[X]} (hd:h.natDegree≤361975)
  (fit:f.H^3∣f.c z+h*cubic47 (zc47 q z) p r u v):
  g*f.c z=h*cubic47 (zc47 q z) a b c d:=by
 obtain ⟨_,gd,ad,bd,cd,dd,et⟩:=t
 apply sub_eq_zero.mp
 apply vanish47 f.hd
 ·exact (natDegree_sub_le _ _).trans (max_le
   (natDegree_mul_le.trans (Nat.add_le_add gd (f.cd z hz)))
   (natDegree_mul_le.trans (Nat.add_le_add hd (degCubic47 q z ad bd cd dd))))
 convert dvd_sub (dvd_mul_of_dvd_right fit g) (dvd_mul_of_dvd_right (et (zc47 q z)) h) using 1
 ring
end
section
variable {S:Finset K} {q:ℕ} {f:Family47 S q} {J:Finset K} {h:K→ K[X]} {p r u v:K[X]}
theorem exactCubic47 (hq:q=1∨q=2) (s:J⊆S) (hs:4≤ J.card)
  (hn: ∀ z∈J,h z≠0) (hd: ∀ z∈J,(h z).natDegree≤361975)
  (fit: ∀ z∈J,f.H^3∣f.c z+h z*cubic47 (zc47 q z) p r u v):
  ∃ g a b c d:K[X],Token47 f.H p r u v g a b c d ∧
   ∃ L⊆J,J.card≤ L.card+4343700∧∀ z∈L,∃ w:K[X],
    h z=w*g∧f.c z=w*cubic47 (zc47 q z) a b c d:=by
 obtain ⟨g₀,a₀,b₀,c₀,d₀,t₀⟩:=mkToken47 hq s hs hn hd fit
 let P:=fun k:ℕ=> ∃g a b c d:K[X],Token47 f.H p r u v g a b c d∧g.natDegree=k
 have ex: ∃k,P k:=⟨_,_,_,_,_,_,t₀,rfl⟩
 obtain ⟨g,a,b,c,d,tk,gd⟩:=Nat.find_spec ex
 have gn:=tk.1
 have rc (z:K) (hz:z∈J):=reduce47 (h z) g (Or.inr gn)
 choose! l n m ln lh lg co using rc
 have div (z:K) (hz:z∈J):m z∣g:=by rw[lg z hz];exact dvd_mul_left _ _
 have iden (z:K) (hz:z∈J):
   m z*f.c z=n z*cubic47 (zc47 q z) a b c d:=by
  have e:=Token47.identity tk (s hz) (hd z hz) (fit z hz)
  rw[lg z hz,lh z hz,mul_assoc,mul_assoc] at e
  exact mul_left_cancel₀ (ln z hz) e
 have few (e:K[X]) (no: ¬IsUnit e):(J.filter fun z=> e∣m z).card≤3:=by
  by_contra! hsz
  let B:=J.filter fun z=> e∣m z
  have cb:4≤ B.card:=hsz
  obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< B.card)
  obtain ⟨i,j⟩:=Finset.mem_filter.mp hy
  obtain ⟨G,eq⟩:=j.trans (div y i)
  have en:e≠0:=left_ne_zero_of_mul (eq ▸ gn:e*G≠0)
  have nn:G≠0:=right_ne_zero_of_mul (eq ▸ gn:e*G≠0)
  have hc (z:K) (hz:z∈B):e∣cubic47 (zc47 q z) a b c d:=by
   obtain ⟨hz,zv⟩:=Finset.mem_filter.mp hz
   exact zv.trans ((co z hz).symm.dvd_of_dvd_mul_left ⟨f.c z,(iden z hz).symm⟩)
  obtain ⟨⟨a',ha⟩,⟨b',hb⟩,⟨c',hc'⟩,⟨d',hd'⟩⟩:=cubic47_dvd hq cb hc
  have mini:P G.natDegree:=by
   obtain ⟨_,gm,am,bm,cm,dm,tk'⟩:=tk
   rw[eq] at gm;rw[ha] at am;rw[hb] at bm;rw[hc'] at cm;rw[hd'] at dm
   refine ⟨G,a',b',c',d',⟨nn,mulCap47 en gm,mulCap47 en am,mulCap47 en bm,
    mulCap47 en cm,mulCap47 en dm,?_⟩,rfl⟩
   apply cog47 hq cb
   intro z hz
   obtain ⟨hz,zv⟩:=Finset.mem_filter.mp hz
   obtain ⟨m',hh⟩:=zv
   have rel:=iden z hz
   rw[ha,hb,hc',hd',cubic47_scale,hh,mul_assoc,mul_left_comm (n z)] at rel
   have rel':=mul_left_cancel₀ en rel
   have g':G=l z*m':=by
    apply mul_left_cancel₀ en
    rw[←eq,lg z hz,hh,mul_left_comm]
   have h':(n z)*(cubic47 (zc47 q z) a' b' c' d'+G*cubic47 (zc47 q z) p r u v) =
     m'*(f.c z+h z*cubic47 (zc47 q z) p r u v):=by
    rw[mul_add,←rel',g',lh z hz]
    ring
   have f1:=dvd_mul_of_dvd_right (fit z hz) m'
   rw[←h'] at f1
   have f2:=tk' (zc47 q z)
   rw[eq,ha,hb,hc',hd',cubic47_scale,mul_assoc,←mul_add] at f2
   obtain ⟨i',j',cj⟩:=co z hz
   rw[hh] at cj
   have cp:IsCoprime (n z) e:=⟨i',j'*m',by rw[←cj];ring⟩
   obtain ⟨α,β,o⟩:=cp
   convert dvd_add (dvd_mul_of_dvd_right f1 α) (dvd_mul_of_dvd_right f2 β) using 1
   linear_combination -(cubic47 (zc47 q z) a' b' c' d'+G*cubic47 (zc47 q z) p r u v)*o
  have hl:=Nat.find_min' ex mini
  have ed:0< e.natDegree:=Nat.pos_of_ne_zero (mt (unit47 en).mpr no)
  rw[eq,natDegree_mul en nn] at gd
  omega
 have nb:=manyUnit47 gn m div few
 have cap:=tk.2.1
 refine ⟨g,a,b,c,d,tk,_,Finset.filter_subset (fun z=> IsUnit (m z)) J,by omega,?_⟩
 intro z hz
 obtain ⟨hz,hu⟩:=Finset.mem_filter.mp hz
 exact factor47 hu (by rw[lh z hz,lg z hz];ring:n z*g=m z*h z) (iden z hz).symm
end
section
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
structure Pack47 (lin:Prop) where
 R:K[X]
 T:K[X]
 U:K[X]
 V:K[X]
 W:K[X]
 c₀:K[X]
 c₁:K[X]
 c₂:K[X]
 c₃:K[X]
 I₀:Finset K
 sub:I₀⊆S
 card:S.card≤ I₀.card+8687400
 low:lin→T=0∧W=0
 high: ¬lin→V=0∧rs47 R T U V W≠0
 active: ∀z∈I₀,ax47 (zc47 q z) R T≠0
 factor: ∀z∈I₀,∃h:K[X],f.a z=h*ax47 (zc47 q z) R T∧f.b z=h*bx47 (zc47 q z) U V W ∧
  f.c z=h*cubic47 (zc47 q z) c₀ c₁ c₂ c₃
 contact: ∀ z:K,f.H^3∣cubic47 (zc47 q z) c₀ c₁ c₂ c₃+
  ax47 (zc47 q z) R T*(f.Y0+C (z^q)*f.Y1)^4+
  f.H*bx47 (zc47 q z) U V W*(f.Y0+C (z^q)*f.Y1)^2
 rd:R.natDegree≤361975
 td:T.natDegree≤361975
 ud:U.natDegree≤361975
 vd:V.natDegree≤361975
 wd:W.natDegree≤361975
 c0d:c₀.natDegree≤4556275
 c1d:c₁.natDegree≤4556275
 c2d:c₂.natDegree≤4556275
 c3d:c₃.natDegree≤4556275
 c0f:c₀.natDegree≤2459123+f.H.natDegree
 c1f:c₁.natDegree≤2459123+f.H.natDegree
 c2f:c₂.natDegree≤2459123+f.H.natDegree
 c3f:c₃.natDegree≤2459123+f.H.natDegree
theorem formCubic47 (x Y₀ Y₁ H R T U V W:K[X]):
  ax47 (x^2) R T*(Y₀+x*Y₁)^4+H*bx47 (x^2) U V W*(Y₀+x*Y₁)^2 =
  cubic47 (x^2) (R*Y₀^4+H*U*Y₀^2) (T*Y₀^4+H*(U*Y₁^2+V*Y₀^2))
   (R*Y₁^4+H*(V*Y₁^2+W*Y₀^2)) (T*Y₁^4+H*W*Y₁^2):=by
 rw[show (Y₀+x*Y₁)^4=((Y₀+x*Y₁)^2)^2 by ring,add_pow_char _ _ 2,add_pow_char _ _ 2]
 unfold ax47 bx47 cubic47
 ring
variable {f} {R T U V W:K[X]} {lin:Prop}
theorem Pair47.pack (s:Pair47 f lin R T U V W) (hq:q=1∨q=2) (hs:100000000≤ S.card):
  Nonempty (Pack47 f lin):=by
 obtain ⟨r,t,u,v,w,l,pr⟩:=primitive47 s (by omega)
 obtain ⟨J,sub,sz,hh⟩:=l.many hq hs pr
 choose! h ha hb using hh
 have hn (z:K) (hz:z∈J):h z≠0:=by
  have e:=f.an z (sub hz)
  rw[ha z hz] at e
  exact left_ne_zero_of_mul e
 have hd (z:K) (hz:z∈J):(h z).natDegree≤361975:=by
  have e:=f.ad z (sub hz)
  rw[ha z hz,mul_comm (h z)] at e
  exact mulCap47 (l.active z (sub hz)) e
 have fit (z:K) (hz:z∈J):
   f.H^3∣f.c z+h z*cubic47 (zc47 q z)
    (r*f.Y0^4+f.H*u*f.Y0^2) (t*f.Y0^4+f.H*(u*f.Y1^2+v*f.Y0^2))
    (r*f.Y1^4+f.H*(v*f.Y1^2+w*f.Y0^2)) (t*f.Y1^4+f.H*w*f.Y1^2):=by
  unfold zc47
  rw[←formCubic47]
  have e:=f.fit z (sub hz)
  rw[ha z hz,hb z hz] at e
  unfold zc47 at e
  convert e using 1
  ring
 obtain ⟨g,a,b,c,d,tk,L,lj,ln,cp⟩:=exactCubic47 hq sub (by omega) hn hd fit
 have gn:=tk.1
 have hs':4≤ L.card:=by omega
 have factor: ∀z∈L,∃j:K[X],f.a z=j*ax47 (zc47 q z) (g*r) (g*t) ∧
   f.b z=j*bx47 (zc47 q z) (g*u) (g*v) (g*w)∧f.c z=j*cubic47 (zc47 q z) a b c d:=by
  intro z hz
  obtain ⟨i,hi,ci⟩:=cp z hz
  refine ⟨i,?_,?_,ci⟩
  ·rw[ha z (lj hz),hi];unfold ax47;ring
  ·rw[hb z (lj hz),hi];unfold bx47;ring
 have dn (z:K) (hz:z∈L):
   (cubic47 (zc47 q z) (g*r) (g*t) 0 0).natDegree≤361975 ∧
   (cubic47 (zc47 q z) (g*u) (g*v) (g*w) 0).natDegree≤361975 ∧
   (cubic47 (zc47 q z) a b c d).natDegree≤4556275 ∧
   (cubic47 (zc47 q z) a b c d).natDegree≤2459123+f.H.natDegree:=by
  obtain ⟨i,x,y,z'⟩:=factor z hz
  have m:=sub (lj hz)
  have ihn:=f.an z m
  have ia:=f.ad z m
  have ib:=f.bd z m
  have ic:=f.cd z m
  have icf:=f.cf z m
  rw[x] at ihn ia
  rw[y] at ib
  rw[z'] at ic icf
  have nn:=left_ne_zero_of_mul ihn
  refine ⟨?_,?_,mulCap47 nn ic,mulCap47 nn icf⟩
  ·simpa only [cubic47,ax47,mul_zero,add_zero] using mulCap47 nn ia
  ·simpa only [cubic47,bx47,mul_zero,add_zero] using mulCap47 nn ib
 obtain ⟨ra,ta,_⟩:=cubic47_deg hq hs' (fun z hz=> (dn z hz).1)
 obtain ⟨ua,va,wa,_⟩:=cubic47_deg hq hs' (fun z hz=> (dn z hz).2.1)
 obtain ⟨ad,bd,cd,dd⟩:=cubic47_deg hq hs' (fun z hz=> (dn z hz).2.2.1)
 obtain ⟨af,bf,cf,df⟩:=cubic47_deg hq hs' (fun z hz=> (dn z hz).2.2.2)
 refine ⟨g*r,g*t,g*u,g*v,g*w,a,b,c,d,L,lj.trans sub,by omega,?_,?_,?_,factor,?_,
  ra,ta,ua,va,wa,ad,bd,cd,dd,af,bf,cf,df⟩
 ·intro j;obtain ⟨e₁,e₂⟩:=l.low j
  rw[e₁,e₂,mul_zero];exact ⟨rfl,rfl⟩
 ·intro j;obtain ⟨e₁,e₂⟩:=l.high j
  refine ⟨by rw[e₁,mul_zero],?_⟩
  have eq:rs47 (g*r) (g*t) (g*u) (g*v) (g*w)=g^3*rs47 r t u v w:=by unfold rs47;ring
  rw[eq];exact mul_ne_zero (pow_ne_zero _ gn) e₂
 ·intro z hz
  obtain ⟨j,e,_⟩:=factor z hz
  have n:=f.an z (sub (lj hz))
  rw[e] at n
  exact right_ne_zero_of_mul n
 ·intro z
  have m:=tk.2.2.2.2.2.2 (C (z^q)^2)
  rw[←formCubic47] at m
  unfold zc47
  convert m using 1
  unfold ax47 bx47
  ring
end
end Family47
end
section
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
section
noncomputable def row (z:K):Fin 4→K[X]:=
 ![f.a z,C (z^q)^4*f.a z,f.b z,C (z^q)^2*f.b z]
private theorem update_eq (A:Matrix (Fin 4) (Fin 4) K[X]) (i:Fin 4) (r:Fin 4→K[X]):
  (A.updateRow i r).det=(A.transpose.adjugate i) ⬝ᵥ r:=by
 rw[←cramer_transpose_apply,cramer_eq_adjugate_mulVec]
 rfl
theorem update_row (no: ¬f.Dependent) (A:Matrix (Fin 4) (Fin 4) K[X])
  (an:A.det≠0) (i:Fin 4): ∃ z∈S,(A.updateRow i (f.row z)).det≠0:=by
 let L:=A.transpose.adjugate i
 have hn:L 0≠0∨L 1≠0∨L 2≠0∨L 3≠0:=by
  by_contra! h
  apply an
  have e:=update_eq A i (A i)
  rw[Matrix.updateRow_eq_self] at e
  rw[e]
  change L ⬝ᵥ A i=0
  simp[dotProduct,Fin.sum_univ_four,h]
 by_contra! h
 apply no
 refine ⟨L 0,L 1,L 2,L 3,hn,?_⟩
 intro z hz
 have e:=h z hz
 rw[update_eq] at e
 change L ⬝ᵥ f.row z=0 at e
 simp[dotProduct,Fin.sum_univ_four,row,-map_pow] at e
 linear_combination e-f.b z*(L 2+C (z^q)^2*L 3)*CharTwo.two_eq_zero (R:=K[X])
theorem select_rows (no: ¬f.Dependent):
  ∃ (A:Matrix (Fin 4) (Fin 4) K[X]),A.det≠0∧∀ i,∃ z∈S,A i=f.row z:=by
 have get (m:ℕ) (hm:m≤4):
   ∃ (A:Matrix (Fin 4) (Fin 4) K[X]),A.det≠0 ∧
    ∀ i:Fin 4,i.val< m → ∃ z∈S,A i=f.row z:=by
  induction m with
  | zero=> exact ⟨1,by rw[Matrix.det_one];exact one_ne_zero,fun i hi=> by omega⟩
  | succ m ih=>
   obtain ⟨A,an,old⟩:=ih (by omega)
   let j:Fin 4:=⟨m,hm⟩
   obtain ⟨z,hz,n⟩:=f.update_row no A an j
   refine ⟨_,n,?_⟩
   intro i hi
   by_cases h:i=j
   ·subst i
    exact ⟨z,hz,Matrix.updateRow_self⟩
   ·have lt:i.val< m:=by
     have:i.val≠m:=fun e=> h (Fin.ext e)
     omega
    obtain ⟨y,hy,e⟩:=old i lt
    exact ⟨y,hy,(Matrix.updateRow_ne h).trans e⟩
 obtain ⟨A,n,e⟩:=get 4 le_rfl
 exact ⟨A,n,fun i=> e i i.isLt⟩
end
section
theorem det_degree (A:Matrix (Fin 4) (Fin 4) K[X]) (k:Fin 4→ℕ)
  (bounds: ∀ i j,(A i j).natDegree≤ k j):
  A.det.natDegree≤∑ j,k j:=by
 rw[Matrix.det_apply']
 apply natDegree_sum_le_of_forall_le
 intro σ _
 refine natDegree_mul_le.trans ?_
 have h:((↑(↑(Equiv.Perm.sign σ):ℤ)):K[X]).natDegree=0:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h<;>simp[h]
 rw[h,zero_add]
 exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _=> bounds (σ i) i)
theorem cramer_degree (h:ℕ) (A:Matrix (Fin 4) (Fin 4) K[X]) (B:Fin 4→K[X])
  (bounds: ∀ i j,(A i j).natDegree≤361975)
  (rhs: ∀ i,(B i).natDegree≤2459123+h):
  A.det.natDegree≤1447900∧∀ j,(A.cramer B j).natDegree≤3545048+h:=by
 constructor
 ·exact (det_degree A (fun _=> 361975) bounds).trans (by decide)
 intro j
 rw[Matrix.cramer_apply]
 apply (det_degree _ (fun i=> if i=j then 2459123+h else 361975) ?_).trans
 ·fin_cases j<;>simp[Fin.sum_univ_four]<;>omega
 intro i l
 by_cases e:l=j
 ·subst l
  rw[ite_eq_left rfl,Matrix.updateCol_self]
  exact rhs i
 rw[ite_eq_right e,Matrix.updateCol_ne e]
 exact bounds i l
theorem row_degree (z:K) (hz:z∈S) (i:Fin 4):
  (f.row z i).natDegree≤361975:=by
 have aux (n:ℕ) {p:K[X]} (d:p.natDegree≤361975):
   (C (z^q)^n*p).natDegree≤361975:=by
  apply natDegree_mul_le.trans
  rw[←map_pow,natDegree_C,zero_add]
  exact d
 fin_cases i
 ·exact f.ad z hz
 ·exact aux 4 (f.ad z hz)
 ·exact f.bd z hz
 ·exact aux 2 (f.bd z hz)
noncomputable def target:Fin 4→K[X]:= ![f.Y0^4,f.Y1^4,f.H*f.Y0^2,f.H*f.Y1^2]
theorem row_fit (z:K) (hz:z∈S):
  f.H^3∣f.c z+f.row z ⬝ᵥ f.target:=by
 have e:=f.fit z hz
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2] at e
 convert e using 1
 simp[row,target,dotProduct,Fin.sum_univ_four]
 ring
theorem rowJet67 (z:K) (hz:z∈S):
  f.H^3*f.roots52^2∣f.c z+f.row z ⬝ᵥ f.target:=by
 have e:=f.fit67 z hz
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2] at e
 convert e using 1
 simp[row,target,dotProduct,Fin.sum_univ_four]
 ring
theorem cramer_fit (A:Matrix (Fin 4) (Fin 4) K[X]) (B:Fin 4→K[X])
  (h: ∀ i,f.H^3∣B i+A i ⬝ᵥ f.target):
  ∀ j,f.H^3∣A.cramer B j+A.det*f.target j:=by
 have h':A.cramer B+A.det • f.target=A.adjugate *ᵥ (B+A *ᵥ f.target):=by
  rw[Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_add,Matrix.mulVec_mulVec,
    Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
 intro j
 change f.H^3∣(A.cramer B+A.det • f.target) j
 rw[h']
 change f.H^3∣∑ i,A.adjugate j i*(B i+A i ⬝ᵥ f.target)
 apply Finset.dvd_sum
 intro i _
 exact dvd_mul_of_dvd_right (h i) _
end
section
noncomputable def recv:Fin 2→K[X]:= ![f.Y0,f.Y1]
structure Span47 where
 D:K[X]
 dn:D≠0
 dd:D.natDegree≤1447900
 U:Fin 2→K[X]
 V:Fin 2→K[X]
 u:Fin 2→K[X]
 v:Fin 2→K[X]
 ud: ∀ i,(U i).natDegree≤3545048
 vd: ∀ i,(V i).natDegree≤5642200
 sharpU: ∀ i,(U i).natDegree+4194304≤3545048+2*f.H.natDegree
 sharpV: ∀ i,(V i).natDegree≤3545048+f.H.natDegree
 ui: ∀ i,U i=D*(f.recv i)^2+f.H^2*u i
 vi: ∀ i,V i=D*(f.recv i)^4+f.H^3*v i
private theorem v_aux (p D y:K[X]) (h:f.H^3∣p+D*y^4):
  ∃ v,p=D*y^4+f.H^3*v:=by
 obtain ⟨v,e⟩:=h
 exact ⟨v,by rw[←e,add_left_comm,CharTwo.add_self_eq_zero,add_zero]⟩
private theorem u_aux (p D y:K[X]) (h:f.H^3∣p+D*(f.H*y^2))
  (d:p.natDegree+4194304≤3545048+3*f.H.natDegree):
  ∃ U u,U=D*y^2+f.H^2*u∧U.natDegree+4194304≤3545048+2*f.H.natDegree ∧
   f.H*U=p∧p+D*(f.H*y^2)=f.H^3*u:=by
 obtain ⟨u,e⟩:=h
 let U:=D*y^2+f.H^2*u
 have E:f.H*U=p:=by
  unfold U
  linear_combination -e+D*f.H*y^2*CharTwo.two_eq_zero (R:=K[X])
 refine ⟨U,u,rfl,?_,E,e⟩
 have b:=f.hd
 by_cases n:U=0
 ·rw[n,natDegree_zero];omega
 rw[←E,natDegree_mul f.hn n] at d
 omega
private theorem cramerFence53 (A:Matrix (Fin 4) (Fin 4) K[X]) (z:Fin 4→K) (hz:∀ i,z i∈S)
  (e:∀ i,A i=f.row (z i)) (B:Fin 4→K[X]) (fit:∀i,f.H^3*f.roots52^2∣B i+A i ⬝ᵥ f.target)
  (j:Fin 4) (hi:j=2∨j=3) (u:K[X]) (eq:A.cramer B j+A.det*f.target j=f.H^3*u):
  f.roots52^6∣u:=by
 let C0:=B+A *ᵥ f.target
 have cp:A.cramer C0=A.cramer B+A.det • f.target:=by
  unfold C0
  rw[Matrix.cramer_eq_adjugate_mulVec,Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
 have d0 (i:Fin 4):f.roots52∣A i 0:=by
  rw[e i]
  exact (f.rootRows52 _ (hz i)).1
 have d1 (i:Fin 4):f.roots52∣A i 1:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (hz i)).1 (C ((z i)^q)^4)
 have d2 (i:Fin 4):f.roots52^2∣A i 2:=by
  rw[e i]
  exact (f.rootRows52 _ (hz i)).2.1
 have d3 (i:Fin 4):f.roots52^2∣A i 3:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (hz i)).2.1 (C ((z i)^q)^2)
 have dv:f.H^3*f.roots52^6∣A.cramer C0 j:=by
  rw[Matrix.cramer_apply,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw[Fin.prod_univ_four]
  have rhs (i:Fin 4):f.H^3*f.roots52^2∣C0 i:=fit i
  rcases hi with rfl|rfl
  ·rw[Matrix.updateCol_ne (by decide:(0:Fin 4)≠2),
     Matrix.updateCol_ne (by decide:(1:Fin 4)≠2),Matrix.updateCol_self,
     Matrix.updateCol_ne (by decide:(3:Fin 4)≠2),
     show f.H^3*f.roots52^6=f.roots52*f.roots52*(f.H^3*f.roots52^2)*f.roots52^2 by ring]
   exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (d0 _) (d1 _)) (rhs _)) (d3 _)
  ·rw[Matrix.updateCol_ne (by decide:(0:Fin 4)≠3),
     Matrix.updateCol_ne (by decide:(1:Fin 4)≠3),
     Matrix.updateCol_ne (by decide:(2:Fin 4)≠3),Matrix.updateCol_self,
     show f.H^3*f.roots52^6=f.roots52*f.roots52*f.roots52^2*(f.H^3*f.roots52^2) by ring]
   exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (d0 _) (d1 _)) (d2 _)) (rhs _)
 rw[cp] at dv
 change f.H^3*f.roots52^6∣A.cramer B j+A.det*f.target j at dv
 rw[eq] at dv
 obtain ⟨q,hq⟩:=dv
 rw[mul_assoc] at hq
 exact ⟨q,mul_left_cancel₀ (pow_ne_zero 3 f.hn) hq⟩
private theorem cramerV64 (A:Matrix (Fin 4) (Fin 4) K[X]) (z:Fin 4→K) (hz:∀ i,z i∈S)
  (e:∀ i,A i=f.row (z i)) (B:Fin 4→K[X]) (fit:∀i,f.H^3∣B i+A i ⬝ᵥ f.target)
  (j:Fin 4) (hi:j=0∨j=1) (u:K[X]) (eq:A.cramer B j+A.det*f.target j=f.H^3*u):
  f.roots52^5∣u:=by
 let C0:=B+A *ᵥ f.target
 have cp:A.cramer C0=A.cramer B+A.det • f.target:=by
  unfold C0
  rw[Matrix.cramer_eq_adjugate_mulVec,Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
 have d0 (i:Fin 4):f.roots52∣A i 0:=by
  rw[e i]
  exact (f.rootRows52 _ (hz i)).1
 have d1 (i:Fin 4):f.roots52∣A i 1:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (hz i)).1 (C ((z i)^q)^4)
 have d2 (i:Fin 4):f.roots52^2∣A i 2:=by
  rw[e i]
  exact (f.rootRows52 _ (hz i)).2.1
 have d3 (i:Fin 4):f.roots52^2∣A i 3:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (hz i)).2.1 (C ((z i)^q)^2)
 have dv:f.H^3*f.roots52^5∣A.cramer C0 j:=by
  rw[Matrix.cramer_apply,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw[Fin.prod_univ_four]
  have rhs (i:Fin 4):f.H^3∣C0 i:=fit i
  rcases hi with rfl|rfl
  ·rw[Matrix.updateCol_self,Matrix.updateCol_ne (by decide:(1:Fin 4)≠0),
     Matrix.updateCol_ne (by decide:(2:Fin 4)≠0),Matrix.updateCol_ne (by decide:(3:Fin 4)≠0),
     show f.H^3*f.roots52^5=f.H^3*f.roots52*f.roots52^2*f.roots52^2 by ring]
   exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (rhs _) (d1 _)) (d2 _)) (d3 _)
  ·rw[Matrix.updateCol_ne (by decide:(0:Fin 4)≠1),Matrix.updateCol_self,
     Matrix.updateCol_ne (by decide:(2:Fin 4)≠1),Matrix.updateCol_ne (by decide:(3:Fin 4)≠1),
     show f.H^3*f.roots52^5=f.roots52*f.H^3*f.roots52^2*f.roots52^2 by ring]
   exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (d0 _) (rhs _)) (d2 _)) (d3 _)
 rw[cp] at dv
 change f.H^3*f.roots52^5∣A.cramer B j+A.det*f.target j at dv
 rw[eq] at dv
 obtain ⟨q,hq⟩:=dv
 rw[mul_assoc] at hq
 exact ⟨q,mul_left_cancel₀ (pow_ne_zero 3 f.hn) hq⟩
private theorem detFence52 (A:Matrix (Fin 4) (Fin 4) K[X]) (z:Fin 4→K) (hz:∀ i,z i∈S)
  (e:∀ i,A i=f.row (z i)) (bd:∀ i j,(A i j).natDegree≤361975)
  (col:∀ i j,j=0∨j=1 → (A i j).natDegree≤f.H.natDegree-1735177) :
  f.roots52^6∣A.det:=by
 have d0 (i:Fin 4):f.roots52∣A i 0:=by
  rw[e i]
  exact (f.rootRows52 _ (hz i)).1
 have d1 (i:Fin 4):f.roots52∣A i 1:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (hz i)).1 (C ((z i)^q)^4)
 have d2 (i:Fin 4):f.roots52^2∣A i 2:=by
  rw[e i]
  exact (f.rootRows52 _ (hz i)).2.1
 have d3 (i:Fin 4):f.roots52^2∣A i 3:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (hz i)).2.1 (C ((z i)^q)^2)
 rw[Matrix.det_apply',show f.roots52^6=f.roots52*f.roots52*f.roots52^2*f.roots52^2 by ring]
 apply Finset.dvd_sum
 intro σ _
 apply dvd_mul_of_dvd_right
 rw[Fin.prod_univ_four]
 exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (d0 _) (d1 _)) (d2 _)) (d3 _)
private theorem detTwo52 (A:Matrix (Fin 4) (Fin 4) K[X]) (r s:ℕ)
  (bd:∀ i j,(A i j).natDegree≤ s)
  (col:∀ i j,j=0∨j=1 → (A i j).natDegree≤ r) :
  A.det.natDegree≤ r+r+s+s:=by
 have w:∀ i j,(A i j).natDegree≤(![r,r,s,s]:Fin 4→ℕ) j:=by
  intro i j
  fin_cases j
  ·exact col _ _ (.inl rfl)
  ·exact col _ _ (.inr rfl)
  ·exact bd _ _
  ·exact bd _ _
 have h:=det_degree A _ w
 simpa [Fin.sum_univ_four] using h
private theorem detNarrow52 (A:Matrix (Fin 4) (Fin 4) K[X])
  (bd:∀ i j,(A i j).natDegree≤361975)
  (col:∀ i j,j=0∨j=1 → (A i j).natDegree≤f.H.natDegree-1735177) :
  A.det.natDegree+4194304≤1447900+2*f.H.natDegree:=by
 have b:=detTwo52 A _ _ bd col
 have hd:=f.hd
 omega
private theorem detLocal52 (A:Matrix (Fin 4) (Fin 4) K[X]) (z:Fin 4→K) (hz:∀ i,z i∈S)
  (e:∀ i,A i=f.row (z i)) (bd:∀ i j,(A i j).natDegree≤361975)
  (col:∀ i j,j=0∨j=1 → (A i j).natDegree≤f.H.natDegree-1735177) :
  A.det.natDegree+4194304≤4*(min 322279 (314511+21*f.roots52.natDegree/100))+4*f.roots52.natDegree+2*f.H.natDegree:=by
 have w:∀ i j,(A i j).natDegree≤(min 322279 (314511+21*f.roots52.natDegree/100))+f.roots52.natDegree:=by
  intro i j
  obtain ⟨_,_,a,b⟩:=f.rootRows52 _ (hz i)
  rw[e i]
  fin_cases j
  ·exact a
  ·exact natDegree_mul_le.trans (by rw[←map_pow,natDegree_C,zero_add];exact a)
  ·exact b
  ·exact natDegree_mul_le.trans (by rw[←map_pow,natDegree_C,zero_add];exact b)
 have c (i j:Fin 4) (u:j=0∨j=1):(A i j).natDegree≤
    (min 322279 (314511+21*f.roots52.natDegree/100))+f.roots52.natDegree+f.H.natDegree-2097152:=by
  have da:=(f.support53 _ (hz i))
  rw[e i]
  rcases u with rfl|rfl
  ·change (f.a (z i)).natDegree≤_;omega
  change (C ((z i)^q)^4*f.a (z i)).natDegree≤_
  apply natDegree_mul_le.trans
  rw[←map_pow,natDegree_C,zero_add]
  omega
 have b:=detTwo52 A _ _ w c
 have:=f.hd
 omega
structure Span47.Initial52 {S:Finset K} {q:ℕ} {f:Family47 S q} (s:f.Span47):Prop where
 triple52:f.roots52^6∣s.D
 narrow52:s.D.natDegree+4194304≤1447900+2*f.H.natDegree
 local52:s.D.natDegree+4194304≤4*(min 322279 (314511+21*f.roots52.natDegree/100))+4*f.roots52.natDegree+2*f.H.natDegree
 vroot64:∀i,f.roots52^5∣s.v i
 uroot53:∀i,f.roots52^6∣s.u i
 udeg53:∀i,(s.U i).natDegree+4194304≤2097148+4*(min 322279 (314511+21*f.roots52.natDegree/100))+4*f.roots52.natDegree+2*f.H.natDegree
 vdeg60:∀i,(s.V i).natDegree≤2097148+4*(min 322279 (314511+21*f.roots52.natDegree/100))+4*f.roots52.natDegree+f.H.natDegree
theorem span47 (no: ¬f.Dependent):∃s:f.Span47,s.Initial52:=by
 obtain ⟨A,an,rows⟩:=f.select_rows no
 choose z hz e using rows
 let B:Fin 4→K[X]:=fun i=> f.c (z i)
 have bd: ∀ i j,(A i j).natDegree≤361975:=by
  intro i j
  rw[e i]
  exact f.row_degree _ (hz i) _
 have fit: ∀ i,f.H^3∣B i+A i ⬝ᵥ f.target:=by
  intro i
  rw[e i]
  exact f.row_fit _ (hz i)
 have full67:∀i,f.H^3*f.roots52^2∣B i+A i ⬝ᵥ f.target:=by
  intro i
  rw[e i]
  exact f.rowJet67 _ (hz i)
 have col (i j:Fin 4) (low:j=0∨j=1):
   (A i j).natDegree≤f.H.natDegree-1735177:=by
  have lim:=f.support (z i) (hz i)
  rw[e i]
  rcases low with rfl|rfl
  ·change (f.a (z i)).natDegree≤_
   omega
  ·change (C ((z i)^q)^4*f.a (z i)).natDegree≤_
   apply natDegree_mul_le.trans
   rw[←map_pow,natDegree_C,zero_add]
   omega
 have uc (j:Fin 4) (hi:j=2∨j=3):
   (A.cramer B j).natDegree+4194304≤3545048+3*f.H.natDegree:=by
  let load:Fin 4→ℕ:=fun l=> if l=j then 2459123+f.H.natDegree
   else if l=0∨l=1 then f.H.natDegree-1735177 else 361975
  have db (i l:Fin 4):((A.updateCol j B) i l).natDegree≤load l:=by
   by_cases eq:l=j
   ·subst l
    rw[Matrix.updateCol_self]
    exact (f.cf _ (hz i)).trans (by simp[load])
   rw[Matrix.updateCol_ne eq]
   dsimp only[load]
   rw[ite_eq_right eq]
   split
   ·exact col _ _ (by assumption)
   ·exact bd _ _
  rw[Matrix.cramer_apply]
  have v:=det_degree _ load db
  have hd:=f.hd
  rcases hi with rfl|rfl<;>simp[load,Fin.sum_univ_four] at v<;>omega
 have uc53 (j:Fin 4) (hi:j=2∨j=3) (U:K[X]) (eq:f.H*U=A.cramer B j):
   U.natDegree+4194304≤2097148+4*(min 322279 (314511+21*f.roots52.natDegree/100))+4*f.roots52.natDegree+2*f.H.natDegree:=by
  let m:=(min 322279 (314511+21*f.roots52.natDegree/100))+f.roots52.natDegree
  let load:Fin 4→ℕ:=fun l=> if l=j then 2097148+(min 322279 (314511+21*f.roots52.natDegree/100))+f.roots52.natDegree+f.H.natDegree
   else if l=0∨l=1 then f.H.natDegree+m-2097152 else m
  have db (i l:Fin 4):((A.updateCol j B) i l).natDegree≤load l:=by
   by_cases eq:l=j
   ·subst l
    rw[Matrix.updateCol_self]
    exact (f.cf60 _ (hz i)).trans (by simp[load])
   rw[Matrix.updateCol_ne eq,e i]
   have da:(f.a (z i)).natDegree≤f.H.natDegree+m-2097152:=by
    have:=f.support53 _ (hz i)
    unfold m
    omega
   have db':(f.b (z i)).natDegree≤m:=(f.rootRows52 _ (hz i)).2.2.2
   dsimp only[load]
   rw[ite_eq_right eq]
   fin_cases l<;>simp[row,-map_pow]
   ·exact da
   ·exact natDegree_mul_le.trans (by rw[←map_pow,natDegree_C,zero_add];exact da)
   ·exact db'
   ·exact natDegree_mul_le.trans (by rw[←map_pow,natDegree_C,zero_add];exact db')
  have hd:=f.hd
  by_cases un:U=0
  ·rw[un,natDegree_zero];omega
  rw[Matrix.cramer_apply] at eq
  have v:=det_degree _ load db
  rw[←eq,natDegree_mul f.hn un] at v
  rcases hi with rfl|rfl<;>simp[load,m,Fin.sum_univ_four] at v<;>omega
 have vc60 (j:Fin 4):(A.cramer B j).natDegree≤2097148+4*(min 322279 (314511+21*f.roots52.natDegree/100))+4*f.roots52.natDegree+f.H.natDegree:=by
  rw[Matrix.cramer_apply]
  apply (det_degree _ (fun i=> if i=j then 2097148+(min 322279 (314511+21*f.roots52.natDegree/100))+f.roots52.natDegree+f.H.natDegree else (min 322279 (314511+21*f.roots52.natDegree/100))+f.roots52.natDegree) ?_).trans
  ·fin_cases j<;>simp[Fin.sum_univ_four]<;>omega
  intro i l
  by_cases eq:l=j
  ·subst l
   rw[ite_eq_left rfl,Matrix.updateCol_self]
   exact f.cf60 _ (hz i)
  rw[ite_eq_right eq,Matrix.updateCol_ne eq,e i]
  have a:=(f.rootRows52 _ (hz i)).2.2.1
  have b:=(f.rootRows52 _ (hz i)).2.2.2
  fin_cases l<;>simp[row,-map_pow]
  ·exact a
  ·exact natDegree_mul_le.trans (by rw[←map_pow,natDegree_C,zero_add];exact a)
  ·exact b
  ·exact natDegree_mul_le.trans (by rw[←map_pow,natDegree_C,zero_add];exact b)
 have cap:=cramer_degree f.H.natDegree A B bd (fun i=> f.cf _ (hz i))
 have sol:=f.cramer_fit A B fit
 obtain ⟨v0,vh0⟩:=f.v_aux _ _ f.Y0 (sol 0)
 obtain ⟨v1,vh1⟩:=f.v_aux _ _ f.Y1 (sol 1)
 obtain ⟨U0,u0,uh0,ud0,ue0,coord0⟩:=f.u_aux _ _ f.Y0 (sol 2) (uc 2 (.inl rfl))
 obtain ⟨U1,u1,uh1,ud1,ue1,coord1⟩:=f.u_aux _ _ f.Y1 (sol 3) (uc 3 (.inr rfl))
 have v:=And.intro (f.detFence52 A z hz e bd col)
  (And.intro (f.detNarrow52 A bd col) (f.detLocal52 A z hz e bd col))
 refine ⟨⟨A.det,an,cap.1,![U0,U1],![A.cramer B 0,A.cramer B 1],![u0,u1],![v0,v1],?_,?_,?_,?_,?_,?_⟩ ,⟨v.1,v.2.1,v.2.2,?_,?_,?_,?_⟩⟩
 ·intro i
  have hu:=f.hu
  fin_cases i
  ·change U0.natDegree≤3545048; omega
  ·change U1.natDegree≤3545048; omega
 ·intro i;fin_cases i
  ·exact (cap.2 0).trans (Nat.add_le_add_left f.hu _)
  ·exact (cap.2 1).trans (Nat.add_le_add_left f.hu _)
 ·intro i;fin_cases i
  ·exact ud0
  ·exact ud1
 ·intro i;fin_cases i
  ·exact cap.2 0
  ·exact cap.2 1
 ·intro i;fin_cases i
  ·exact uh0
  ·exact uh1
 ·intro i;fin_cases i
  ·exact vh0
  ·exact vh1
 ·intro i;fin_cases i
  ·apply f.cramerV64 A z hz e B fit 0 (.inl rfl) v0
   change A.cramer B 0+A.det*f.Y0^4=f.H^3*v0
   rw[vh0,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  ·apply f.cramerV64 A z hz e B fit 1 (.inr rfl) v1
   change A.cramer B 1+A.det*f.Y1^4=f.H^3*v1
   rw[vh1,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
 ·intro i;fin_cases i
  ·exact f.cramerFence53 A z hz e B full67 2 (.inl rfl) u0 coord0
  ·exact f.cramerFence53 A z hz e B full67 3 (.inr rfl) u1 coord1
 ·intro i;fin_cases i
  ·exact uc53 2 (.inl rfl) U0 ue0
  ·exact uc53 3 (.inr rfl) U1 ue1
 ·intro i;fin_cases i
  ·exact vc60 0
  ·exact vc60 1
end
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
section
def part (A:Fin 2→K[X]) (t:K[X]):=A 0+t*A 1
theorem part_deg {A:Fin 2→K[X]} {n:ℕ} (d: ∀ i,(A i).natDegree≤ n)
  (z:K) (k:ℕ):(part A (C z^k)).natDegree≤ n:=by
 refine (natDegree_add_le _ _).trans (max_le (d 0) (natDegree_mul_le.trans ?_))
 rw[←map_pow,natDegree_C,zero_add]
 exact d 1
theorem u_part (x:K[X]):
  part s.U (x^2)=s.D*(f.Y0+x*f.Y1)^2+f.H^2*part s.u (x^2):=by
 rw[part,s.ui,s.ui,add_pow_char _ _ 2]
 simp[recv,part]
 ring
theorem v_part (x:K[X]):
  part s.V (x^4)=s.D*(f.Y0+x*f.Y1)^4+f.H^3*part s.v (x^4):=by
 rw[part,s.vi,s.vi,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2]
 simp[recv,part]
 ring
theorem eq_row (z:K) (hz:z∈S):
  f.a z*part s.V (C (z^q)^4)+f.H*f.b z*part s.U (C (z^q)^2)=s.D*f.c z ∧
  s.D∣f.a z*part s.v (C (z^q)^4)+f.b z*part s.u (C (z^q)^2):=by
 obtain ⟨J,fit⟩:=f.fit z hz
 let R:=f.a z*part s.V (C (z^q)^4)+f.H*f.b z*part s.U (C (z^q)^2)
 let r:=f.a z*part s.v (C (z^q)^4)+f.b z*part s.u (C (z^q)^2)
 have e:R+s.D*f.c z=f.H^3*(r+s.D*J):=by
  unfold R r
  rw[s.u_part,s.v_part]
  linear_combination s.D*fit
 have E:r+s.D*J=0:=by
  by_contra n
  have d:=congrArg natDegree e
  rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
  have d1:=((natDegree_add_le _ _).trans (max_le_max
    (natDegree_mul_le.trans (Nat.add_le_add (f.ad _ hz) (part_deg s.vd (z^q) 4)))
    (natDegree_mul_le.trans (Nat.add_le_add
     (natDegree_mul_le.trans (Nat.add_le_add f.hu (f.bd _ hz))) (part_deg s.ud (z^q) 2)))))
  have d2:=(natDegree_add_le R (s.D*f.c z)).trans (max_le_max d1
    (natDegree_mul_le.trans (Nat.add_le_add s.dd (f.cd z hz))))
  have:=f.hd
  omega
 rw[E,mul_zero] at e
 constructor
 ·change R=s.D*f.c z
  linear_combination e-s.D*f.c z*CharTwo.two_eq_zero (R:=K[X])
 ·change s.D∣r
  exact ⟨J,by linear_combination E-s.D*J*CharTwo.two_eq_zero (R:=K[X])⟩
end
section
def W (i:Fin 2):=f.H*(s.u i)^2+s.D*s.v i
def T (i:Fin 2):=(s.D*s.u i).derivative
theorem W_eq (i:Fin 2):
  f.H^3*s.W i=(s.U i)^2+s.D*s.V i:=by
 rw[W,s.ui,s.vi,add_pow_char _ _ 2]
 linear_combination -s.D^2*(f.recv i)^4*CharTwo.two_eq_zero (R:=K[X])
theorem T_eq (i:Fin 2):
  f.H^2*s.T i=(s.D*s.U i).derivative:=by
 rw[s.ui,show s.D*(s.D*(f.recv i)^2+f.H^2*s.u i)=
   (s.D*f.recv i)^2+f.H^2*(s.D*s.u i) by ring,derivative_add,derivative_square,
   derivative_mul,derivative_square,zero_mul,zero_add,zero_add]
 rfl
theorem T_flat (i:Fin 2):(s.T i).derivative=0:=derivative_twice_zero _
theorem W_narrow52 (root:s.Initial52) (i:Fin 2):(s.W i).natDegree≤798644:=by
 by_cases n:s.W i=0
 ·simp[n]
 have d:=congrArg natDegree (s.W_eq i)
 rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
 have b:=natDegree_add_le ((s.U i)^2) (s.D*s.V i)
 rw[natDegree_pow] at b
 have b1:=s.sharpU i
 have up:=f.hu
 have b2:=natDegree_mul_le (p:=s.D) (q:=s.V i)
 have:=s.sharpV i
 have:=root.narrow52
 have:=f.hd
 omega
theorem W_local54 (root:s.Initial52) (i:Fin 2):(s.W i).natDegree≤8*(min 322279 (314511+21*f.roots52.natDegree/100))+8*f.roots52.natDegree-2097156:=by
 by_cases n:s.W i=0
 ·simp[n]
 have d:=congrArg natDegree (s.W_eq i)
 rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
 have b:=natDegree_add_le ((s.U i)^2) (s.D*s.V i)
 rw[natDegree_pow] at b
 have b1:=root.udeg53 i
 have up:=f.hu
 have b2:=natDegree_mul_le (p:=s.D) (q:=s.V i)
 have:=root.vdeg60 i
 have:=root.local52
 omega
theorem T_deg (i:Fin 2) (n:s.T i≠0):
  (s.T i).natDegree+649257≤ s.D.natDegree:=by
 have d:=congrArg natDegree (s.T_eq i)
 rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
 have b:=natDegree_derivative_le (s.D*s.U i)
 have b1:=s.sharpU i
 have b2:=natDegree_mul_le (p:=s.D) (q:=s.U i)
 have:=f.hd
 omega
theorem T_exact64 (root:s.Initial52) (i:Fin 2) (n:s.T i≠0):
  (s.T i).natDegree+2097157≤s.D.natDegree+4*(min 322279 (314511+21*f.roots52.natDegree/100))+4*f.roots52.natDegree:=by
 have d:=congrArg natDegree (s.T_eq i)
 rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
 have b:=natDegree_derivative_le (s.D*s.U i)
 have b1:=root.udeg53 i
 have b2:=natDegree_mul_le (p:=s.D) (q:=s.U i)
 have:=f.hd
 omega
theorem T_local53 (root:s.Initial52) (i:Fin 2) (n:s.T i≠0):
  (s.T i).natDegree+808041≤s.D.natDegree+4*f.roots52.natDegree:=by
 have d:=congrArg natDegree (s.T_eq i)
 rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
 have b:=natDegree_derivative_le (s.D*s.U i)
 have b1:=root.udeg53 i
 have b2:=natDegree_mul_le (p:=s.D) (q:=s.U i)
 have:=f.hd
 omega
theorem T_sieve53 (root:s.Initial52) (i:Fin 2):f.roots52^12∣s.T i:=by
 have fl:(f.roots52^12).derivative=0:=by
  rw[show (12:ℕ)=6*2 from rfl,pow_mul,derivative_square]
 have v:f.roots52^12∣s.D*s.u i:=by
  rw[show f.roots52^12=f.roots52^6*f.roots52^6 by ring]
  exact mul_dvd_mul root.triple52 (root.uroot53 i)
 obtain ⟨p,e⟩:=v
 rw[T,e,derivative_mul,fl,zero_mul,zero_add]
 exact dvd_mul_right _ _
theorem W_pair (root:s.Initial52) (i j:Fin 2):
  s.W i*(s.T j)^2=s.W j*(s.T i)^2:=by
 have dvd:s.D*f.roots52^29∣s.W i*(s.T j)^2+s.W j*(s.T i)^2:=by
  let V:=s.v i*(s.T j)^2+s.v j*(s.T i)^2+
   f.H*s.D*((s.u i)^2*(s.u j).derivative^2+(s.u j)^2*(s.u i).derivative^2)
  have q:s.W i*(s.T j)^2+s.W j*(s.T i)^2=s.D*V:=by
   unfold V W T
   rw[derivative_mul,derivative_mul,add_pow_char _ _ 2,add_pow_char _ _ 2]
   linear_combination f.H*(s.u i)^2*(s.u j)^2*s.D.derivative^2*CharTwo.two_eq_zero (R:=K[X])
  have sq (k:Fin 2):f.roots52^24∣(s.T k)^2:=by
   rw[show (24:ℕ)=12*2 from rfl,pow_mul]
   exact pow_dvd_pow_of_dvd (s.T_sieve53 root k) 2
  have esc (k l:Fin 2):f.roots52^24∣(s.u k)^2*(s.u l).derivative^2:=by
   obtain ⟨p,hp⟩:=root.uroot53 k
   obtain ⟨q,hq⟩:=root.uroot53 l
   have hd:(f.roots52^6).derivative=0:=by
    rw[show (6:ℕ)=3*2 from rfl,pow_mul,derivative_square]
   rw[hp,hq,derivative_mul,hd,zero_mul,zero_add]
   exact ⟨p^2*q.derivative^2,by ring⟩
  have vsq (k l:Fin 2):f.roots52^29∣s.v k*(s.T l)^2:=by
   rw[show f.roots52^29=f.roots52^5*f.roots52^24 by ring]
   exact mul_dvd_mul ((pow_dvd_pow _ (by decide:(5:ℕ)≤5)).trans (root.vroot64 k)) (sq l)
  rw[q]
  exact mul_dvd_mul_left _ (dvd_add (dvd_add (vsq i j) (vsq j i))
   (by
    rw[show f.roots52^29=f.roots52^5*f.roots52^24 by ring]
    exact mul_dvd_mul (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide:(5:ℕ)≤6)).trans root.triple52) _) (dvd_add (esc i j) (esc j i))))
 have nz:f.roots52^29≠0:=by
  have r:f.roots52≠0:=by
   intro h
   have:=root.triple52
   rw[h,zero_pow (by decide:6≠0),zero_dvd_iff] at this
   exact s.dn this
  exact pow_ne_zero 29 r
 have hd:=natDegree_mul s.dn nz
 rw[natDegree_pow] at hd
 have less (x y:Fin 2):
   (s.W x*(s.T y)^2).natDegree< (s.D*f.roots52^29).natDegree∨s.W x*(s.T y)^2=0:=by
  by_cases h:s.T y=0
  ·right;simp[h]
  left
  have d:=natDegree_mul_le (p:=s.W x) (q:=(s.T y)^2)
  rw[natDegree_pow] at d
  have:=s.W_narrow52 root x
  have:=s.T_exact64 root y h
  have:=root.local52
  have:=s.W_local54 root x
  have:=f.hu
  omega
 by_cases h:s.T i=0∧s.T j=0
 ·simp[h]
 have pos:0< s.D.natDegree:=by
  by_cases n:s.T i=0
  ·have:=s.T_deg j (fun e=> h ⟨n,e⟩)
   omega
  have:=s.T_deg i n
  omega
 have e:s.W i*(s.T j)^2+s.W j*(s.T i)^2=0:=by
  by_contra n
  have u (x y:Fin 2):(s.W x*(s.T y)^2).natDegree< (s.D*f.roots52^29).natDegree:=by
   rcases less x y with h|h
   ·exact h
   ·rw[h,natDegree_zero];omega
  exact (not_lt.mpr (natDegree_le_of_dvd dvd n))
   (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (u i j) (u j i)))
 linear_combination e-s.W j*(s.T i)^2*CharTwo.two_eq_zero (R:=K[X])
end
end Span47
end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitGroupOfFourthMatrixJets47

section UnitPackOfFourthVAB47
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
section
private theorem mix_dvd {D L A B:K[X]} (a:D∣A*L) (b:D∣B*L):
  D∣EuclideanDomain.gcd A B*L:=by
 rw[EuclideanDomain.gcd_eq_gcd_ab,add_mul,mul_right_comm A,mul_right_comm B]
 exact dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left b _)
private theorem cancel54 {D M:K[X]} (h:D∣M^2*D.derivative):D∣M*D.derivative:=by
 obtain ⟨a,e⟩:=h
 have h:=congrArg derivative e
 rw[derivative_mul,derivative_square,derivative_twice_zero,zero_mul,mul_zero,zero_add,derivative_mul] at h
 have d:D∣D.derivative*a:=by
  exact ⟨-a.derivative,by rw[mul_neg];exact eq_neg_of_add_eq_zero_left h.symm⟩
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[mul_pow,sq D,sq D.derivative,←mul_assoc,e,mul_assoc,mul_comm a]
 exact mul_dvd_mul_left _ d
private theorem lift64 {D G L x A B:K[X]} (h:D∣G*L) (xg:x∣G)
  (e:L=x^9*(D.derivative*A+D*B)):D*x^9∣G*L:=by
 obtain ⟨u,rfl⟩:=xg
 rw[e,mul_add,mul_add] at h ⊢
 have d:D∣x*u*(x^9*(D.derivative*A)):=by
  exact (dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right D B) _) _)).mp h
 have t:D∣x*u*A*D.derivative:=by
  apply cancel54
  apply cancel54
  apply cancel54
  apply cancel54
  exact d.trans ⟨x^6*u^15*A^15,by ring⟩
 apply dvd_add
 ·convert mul_dvd_mul t (dvd_refl (x^9)) using 1
  ring
 exact ⟨x*u*B,by ring⟩
theorem charge (root:s.Initial52) (xh:f.roots52∣f.H) (i:Fin 2) (n:s.T i≠0) (L:K[X]) (h:s.D∣f.H*L)
  (d:s.D∣s.D.derivative^2*L)
  (eL:∃ A B:K[X],L=f.roots52^9*(s.D.derivative*A+s.D*B)) (bound:L.natDegree+2097157≤s.D.natDegree+6*f.roots52.natDegree+6*(min 322279 (314511+21*f.roots52.natDegree/100))):L=0:=by
 let G:=EuclideanDomain.gcd f.H (EuclideanDomain.gcd s.D (s.D.derivative^2))
 have g:s.D∣G*L:=mix_dvd h (mix_dvd (dvd_mul_right _ _) d)
 have xg:f.roots52∣G:=by
  have xd:f.roots52∣s.D:=(dvd_pow_self _ (by decide:(6:ℕ)≠0)).trans root.triple52
  have xd':f.roots52∣s.D.derivative:=by
   obtain ⟨u,hu⟩:=root.triple52
   have sq:(f.roots52^6).derivative=0:=by
    rw[show (6:ℕ)=3*2 from rfl,pow_mul,derivative_square]
   rw[hu,derivative_mul,sq,zero_mul,zero_add]
   exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  exact EuclideanDomain.dvd_gcd xh (EuclideanDomain.dvd_gcd xd (dvd_pow xd' (by decide)))
 have gs:Squarefree G:=f.hs.squarefree_of_dvd (EuclideanDomain.gcd_dvd_left _ _)
 have ge:G∣EuclideanDomain.gcd s.D (s.D.derivative^2):=EuclideanDomain.gcd_dvd_right _ _
 have gD:G∣s.D:=ge.trans (EuclideanDomain.gcd_dvd_left _ _)
 have gd:G∣s.D.derivative:=(gs.dvd_pow_iff_dvd (by decide:2≠0)).mp
   (ge.trans (EuclideanDomain.gcd_dvd_right _ _))
 have gt:G∣s.T i:=by
  rw[T,derivative_mul]
  exact dvd_add (dvd_mul_of_dvd_left gd _) (dvd_mul_of_dvd_left gD _)
 obtain ⟨r,e⟩:=(derivative_eq_zero_iff_sq _).mp (s.T_flat i)
 have gr:G∣r:=(gs.dvd_pow_iff_dvd (by decide:2≠0)).mp (e ▸ gt)
 have rn:r≠0:=by intro b;rw[e,b,zero_pow (by decide:2≠0)] at n;exact n rfl
 by_contra ln
 have rt:=s.T_sieve53 root i
 have rr:f.roots52^6∣r:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[←pow_mul,←e]
  exact rt
 obtain ⟨w,rwq⟩:=rr
 have nw:f.roots52^6*w≠0:=rwq ▸ rn
 have wn:=right_ne_zero_of_mul nw
 have fn:f.roots52≠0:=by
  intro z
  apply nw
  rw[z,zero_pow (by decide:(6:ℕ)≠0),zero_mul]
 have gv:G∣f.roots52*w:=by
  apply (gs.dvd_pow_iff_dvd (by decide:6≠0)).mp
  rw[mul_pow]
  exact gr.trans (by rw[rwq];exact mul_dvd_mul_left _ (dvd_pow_self _ (by decide)))
 obtain ⟨A,B,ab⟩:=eL
 have b:=natDegree_le_of_dvd ((lift64 g xg ab).trans (mul_dvd_mul_right gv L)) (mul_ne_zero (mul_ne_zero fn wn) ln)
 rw[natDegree_mul (mul_ne_zero fn wn) ln,natDegree_mul fn wn,natDegree_mul s.dn (pow_ne_zero _ fn),natDegree_pow] at b
 have rd:=congrArg natDegree rwq
 rw[natDegree_mul (pow_ne_zero _ fn) wn,natDegree_pow] at rd
 have t:=s.T_exact64 root i n
 rw[e,natDegree_pow] at t
 have:=root.local52
 have:=f.hu
 omega
end
section
private theorem raw_single {a b D u v X₃:K[X]}
  (e:X₃=(D*u).derivative) (d:D∣a*v+b*u):
  D∣b*X₃+a*D.derivative*v:=by
 obtain ⟨r,h⟩:=d
 refine ⟨b*u.derivative+D.derivative*r,?_⟩
 rw[e,derivative_mul]
 linear_combination D.derivative*h
private theorem raw_move {D L r R a A H u v:K[X]} (k:K[X])
  (cop:IsCoprime D (r*R))
  (h:H*u^2+D*v=0)
  (d:D∣L*(r*R)+a*A*D.derivative*v)
  (m:D∣k*u^2):
  D∣k*L:=by
 have E:=congrArg derivative h
 rw[derivative_add,derivative_mul,derivative_square,mul_zero,add_zero,derivative_mul,
    derivative_zero] at E
 obtain ⟨x,xe⟩:=d
 obtain ⟨y,ye⟩:=m
 apply cop.dvd_of_dvd_mul_right
 refine ⟨k*x+k*a*A*v.derivative+a*A*H.derivative*y,?_⟩
 linear_combination k*xe-k*a*A*E+a*A*H.derivative*ye
theorem raw_pair {a b A B D H u v U V X₁ X₂ r R:K[X]}
  (eu:X₁=(D*u).derivative) (eU:X₂=(D*U).derivative)
  (du:D∣a*v+b*u) (dU:D∣A*V+B*U)
  (t:X₁*R=X₂*r)
  (w:(H*u^2+D*v)*R^2=(H*U^2+D*V)*r^2)
  (cr:IsCoprime D r) (cR:IsCoprime D R):
  D∣H*(b*A*X₂+B*a*X₁)∧D∣D.derivative^2*(b*A*X₂+B*a*X₁):=by
 let L:=b*A*X₂+B*a*X₁
 let x:=u*R+U*r
 let y:=v*R^2+V*r^2
 have h:H*x^2+D*y=0:=by
  unfold x y
  rw[add_pow_char _ _ 2]
  linear_combination w+(H*U^2+D*V)*r^2*CharTwo.two_eq_zero (R:=K[X])
 have d:D∣L*(r*R)+a*A*D.derivative*y:=by
  obtain ⟨l,e⟩:=raw_single eu du
  obtain ⟨m,e'⟩:=raw_single eU dU
  refine ⟨A*R^2*l+a*r^2*m,?_⟩
  unfold L y
  linear_combination A*R^2*e+a*r^2*e'+(B*a*r-b*A*R)*t
 have hx:D∣H*x^2:=⟨-y,by linear_combination h⟩
 have tx:D∣D.derivative*x:=by
  refine ⟨-(u.derivative*R+U.derivative*r),?_⟩
  rw[eu,eU,derivative_mul,derivative_mul] at t
  unfold x
  linear_combination t+(D.derivative*U+D*U.derivative)*r*CharTwo.two_eq_zero (R:=K[X])
 have dx:D∣D.derivative^2*x^2:=by
  rw[←mul_pow]
  exact dvd_pow tx (by decide)
 exact ⟨raw_move H (cr.mul_right cR) h d hx,raw_move _ (cr.mul_right cR) h d dx⟩
end
section
theorem split_pair {A B:K[X]} (n:A≠0∨B≠0):
  ∃ g r t:K[X],g≠0∧IsCoprime r t∧A=g*r∧B=g*t:=by
 let g:=EuclideanDomain.gcd A B
 have ga:g∣A:=EuclideanDomain.gcd_dvd_left _ _
 have gb:g∣B:=EuclideanDomain.gcd_dvd_right _ _
 have gn:g≠0:=by
  intro e
  rw[e,zero_dvd_iff] at ga gb
  exact n.elim (fun h=> h ga) (fun h=> h gb)
 obtain ⟨r,re⟩:=ga
 obtain ⟨t,te⟩:=gb
 refine ⟨g,r,t,gn,?_,re,te⟩
 refine ⟨EuclideanDomain.gcdA A B,EuclideanDomain.gcdB A B,?_⟩
 apply mul_left_cancel₀ gn
 have h:g=A*EuclideanDomain.gcdA A B+B*EuclideanDomain.gcdB A B:=
  EuclideanDomain.gcd_eq_gcd_ab _ _
 calc
  _=g*r*EuclideanDomain.gcdA A B+g*t*EuclideanDomain.gcdB A B:=by ring
  _=_:=by rw[←re,←te,←h,mul_one]
theorem coprime_labels {r t:K[X]} (cop:IsCoprime r t)
  {x y:K[X]} (h:IsUnit (x-y)):IsCoprime (r+x*t) (r+y*t):=by
 let g:=EuclideanDomain.gcd (r+x*t) (r+y*t)
 have ga:g∣r+x*t:=EuclideanDomain.gcd_dvd_left _ _
 have gb:g∣r+y*t:=EuclideanDomain.gcd_dvd_right _ _
 have gt:g∣t:=by
  have d:g∣(x-y)*t:=by
   rw[show (x-y)*t=(r+x*t)-(r+y*t) by ring]
   exact dvd_sub ga gb
  exact d.trans (by
   obtain ⟨a,e⟩:=h.exists_right_inv
   exact ⟨a,by rw[mul_right_comm,e,one_mul]⟩)
 have gr:g∣r:=by
  simpa only [add_sub_cancel_right] using dvd_sub ga (dvd_mul_of_dvd_right gt x)
 exact EuclideanDomain.gcd_isUnit_iff.mp (cop.isUnit_of_dvd' gr gt)
theorem good_labels {D r t:K[X]} (dn:D≠0) (cop:IsCoprime r t)
  (hq:q=1∨q=2) (S:Finset K):
  ∃ U⊆S,S.card≤ U.card+D.natDegree∧∀ z∈U,IsCoprime D (r+zc47 q z*t):=by
 classical
 let F:K→ K[X]:=fun z=> r+zc47 q z*t
 let G:K→ K[X]:=fun z=> EuclideanDomain.gcd D (F z)
 let E:=S.filter fun z=> ¬IsCoprime D (F z)
 have gD (z:K):G z∣D:=EuclideanDomain.gcd_dvd_left _ _
 have gF (z:K):G z∣F z:=EuclideanDomain.gcd_dvd_right _ _
 have nz (z:K):G z≠0:=by
  intro e
  have:=gD z
  rw[e] at this
  exact dn (zero_dvd_iff.mp this)
 have pos (z:K) (hz:z∈E):1≤(G z).natDegree:=by
  by_contra! h
  apply (Finset.mem_filter.mp hz).2
  apply EuclideanDomain.gcd_isUnit_iff.mp
  change IsUnit (G z)
  apply isUnit_iff_degree_eq_zero.mpr
  rw[degree_eq_natDegree (nz z),show (G z).natDegree=0 by omega]
  rfl
 have dvd:(∏ z∈E,G z)∣D:=by
  apply Finset.prod_dvd_of_coprime _ (fun z _=> gD z)
  intro z _ y _ h
  exact IsCoprime.mono (gF z) (gF y) (coprime_labels cop (zc47_unit hq h))
 have cap:=natDegree_le_of_dvd dvd dn
 rw[natDegree_prod _ _ (fun z _=> nz z)] at cap
 have size:=(Finset.sum_le_sum pos).trans cap
 simp only[Finset.sum_const,nsmul_eq_mul,mul_one] at size
 refine ⟨S\E,Finset.sdiff_subset,?_,?_⟩
 ·exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add (le_refl _) size)
 intro z hz
 obtain ⟨a,b⟩:=Finset.mem_sdiff.mp hz
 exact by_contra fun h=> b (Finset.mem_filter.mpr ⟨a,h⟩)
theorem good_square_labels71 {D r t:K[X]} (dn:D≠0) (cop:IsCoprime r t)
  (hq:q=1∨q=2) (S:Finset K):
  ∃ U⊆S,S.card≤ U.card+D.natDegree∧∀ z∈U,IsCoprime D (r+(zc47 q z)^2*t):=by
 classical
 let F:K→ K[X]:=fun z=> r+(zc47 q z)^2*t
 let G:K→ K[X]:=fun z=> EuclideanDomain.gcd D (F z)
 let E:=S.filter fun z=> ¬IsCoprime D (F z)
 have gD (z:K):G z∣D:=EuclideanDomain.gcd_dvd_left _ _
 have gF (z:K):G z∣F z:=EuclideanDomain.gcd_dvd_right _ _
 have nz (z:K):G z≠0:=by
  intro e
  have:=gD z
  rw[e] at this
  exact dn (zero_dvd_iff.mp this)
 have pos (z:K) (hz:z∈E):1≤(G z).natDegree:=by
  by_contra! h
  apply (Finset.mem_filter.mp hz).2
  apply EuclideanDomain.gcd_isUnit_iff.mp
  change IsUnit (G z)
  apply isUnit_iff_degree_eq_zero.mpr
  rw[degree_eq_natDegree (nz z),show (G z).natDegree=0 by omega]
  rfl
 have dvd:(∏ z∈E,G z)∣D:=by
  apply Finset.prod_dvd_of_coprime _ (fun z _=> gD z)
  intro z _ y _ h
  have unit:IsUnit ((zc47 q z)^2-(zc47 q y)^2):=by
   have eq:(zc47 q z-zc47 q y)^2=(zc47 q z)^2-(zc47 q y)^2:=by
    simpa using (sub_pow_char_pow (zc47 q z) (zc47 q y) 1 : _^(2^1:ℕ)=_)
   rw[←eq]
   exact (zc47_unit hq h).pow 2
  exact IsCoprime.mono (gF z) (gF y) (coprime_labels cop unit)
 have cap:=natDegree_le_of_dvd dvd dn
 rw[natDegree_prod _ _ (fun z _=> nz z)] at cap
 have size:=(Finset.sum_le_sum pos).trans cap
 simp only[Finset.sum_const,nsmul_eq_mul,mul_one] at size
 refine ⟨S\E,Finset.sdiff_subset,?_,?_⟩
 ·exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add (le_refl _) size)
 intro z hz
 obtain ⟨a,b⟩:=Finset.mem_sdiff.mp hz
 exact by_contra fun h=> b (Finset.mem_filter.mpr ⟨a,h⟩)
end
section
def tz (z:K):=part s.T (zc47 q z)
def wz (z:K):=part s.W (zc47 q z ^2)
def uz (z:K):=part s.u (zc47 q z)
def vz (z:K):=part s.v (zc47 q z ^2)
theorem tz_eq (z:K):s.tz z=(s.D*s.uz z).derivative:=by
 rw[tz,uz,part,part,T,T,mul_add,mul_left_comm s.D (zc47 q z),
  derivative_add,derivative_mul (f:=zc47 q z),zc47,derivative_square,zero_mul,zero_add]
theorem wz_eq (z:K):s.wz z=f.H*(s.uz z)^2+s.D*s.vz z:=by
 rw[wz,uz,vz,part,part,part,W,W,add_pow_char _ _ 2]
 ring
theorem vz_dvd (z:K) (hz:z∈S):
  s.D∣f.a z*s.vz z+f.b z*s.uz z:=by
 rw[vz,uz,zc47,←pow_mul]
 exact (s.eq_row z hz).2
theorem wz_pair (root:s.Initial52) (z y:K):s.wz z*(s.tz y)^2=s.wz y*(s.tz z)^2:=by
 unfold wz tz part
 rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
 linear_combination ((zc47 q y)^2-(zc47 q z)^2)*s.W_pair root 0 1
theorem tz_degree (root:s.Initial52) (i:Fin 2) (n:s.T i≠0) (z:K):
  (s.tz z).natDegree+2097157≤ s.D.natDegree+4*(min 322279 (314511+21*f.roots52.natDegree/100))+4*f.roots52.natDegree:=by
 have t:=s.T_exact64 root i n
 have d (k:Fin 2):(s.T k).natDegree≤ s.D.natDegree+4*(min 322279 (314511+21*f.roots52.natDegree/100))+4*f.roots52.natDegree-2097157:=by
  by_cases h:s.T k=0
  ·simp[h]
  have:=s.T_exact64 root k h
  omega
 have h:(s.tz z).natDegree≤ s.D.natDegree+4*(min 322279 (314511+21*f.roots52.natDegree/100))+4*f.roots52.natDegree-2097157:=part_deg d (z^q) 2
 omega
theorem pair_linear (root:s.Initial52) (i:Fin 2) (n:s.T i≠0)
  (z y:K) (hz:z∈S) (hy:y∈S) {g r R:K[X]}
  (gn:g≠0) (tr:s.tz z=g*r) (tR:s.tz y=g*R)
  (cr:IsCoprime s.D r) (cR:IsCoprime s.D R):
  f.b z*f.a y*s.tz y=f.b y*f.a z*s.tz z:=by
 have wt:(f.H*(s.uz z)^2+s.D*s.vz z)*R^2=(f.H*(s.uz y)^2+s.D*s.vz y)*r^2:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 gn)
  rw[←s.wz_eq,←s.wz_eq,mul_assoc,mul_assoc,mul_comm (R^2),mul_comm (r^2),
    ←mul_pow,←mul_pow,←tr,←tR]
  exact s.wz_pair root z y
 have p:=raw_pair (s.tz_eq z) (s.tz_eq y) (s.vz_dvd z hz) (s.vz_dvd y hy)
  (show s.tz z*R=s.tz y*r by rw[tr,tR];ring) wt cr cR
 have cap:(f.b z*f.a y*s.tz y+f.b y*f.a z*s.tz z).natDegree+2097157≤s.D.natDegree+6*f.roots52.natDegree+6*(min 322279 (314511+21*f.roots52.natDegree/100)):=by
  have d (a b:K) (ha:a∈S) (hb:b∈S):
    (f.b a*f.a b*s.tz b).natDegree+2097157≤s.D.natDegree+6*f.roots52.natDegree+6*(min 322279 (314511+21*f.roots52.natDegree/100)):=by
   have m:=natDegree_mul_le.trans (Nat.add_le_add
     (natDegree_mul_le.trans (Nat.add_le_add (f.rootRows52 _ ha).2.2.2 (f.rootRows52 _ hb).2.2.1))
     (le_refl (s.tz b).natDegree))
   have:=s.tz_degree root i n b
   omega
  have u:=d z y hz hy
  have v:=d y z hy hz
  have b:=natDegree_add_le (f.b z*f.a y*s.tz y) (f.b y*f.a z*s.tz z)
  omega
 obtain ⟨a,ea⟩:f.roots52^3∣f.b z*f.a y:=by
  rw[pow_succ]
  exact mul_dvd_mul (f.rootRows52 z hz).2.1 (f.rootRows52 y hy).1
 obtain ⟨b,eb⟩:f.roots52^3∣f.b y*f.a z:=by
  rw[pow_succ]
  exact mul_dvd_mul (f.rootRows52 y hy).2.1 (f.rootRows52 z hz).1
 refine (eq_neg_of_add_eq_zero_left (s.charge root (f.rootsHigh64 z hz) i n _ p.1 p.2 ?_ cap)).trans (CharTwo.neg_eq _)
 have uz (k:K):f.roots52^6∣s.uz k:=by
  exact dvd_add (root.uroot53 0) (dvd_mul_of_dvd_right (root.uroot53 1) _)
 obtain ⟨c,ec⟩:=uz y
 obtain ⟨d,ed⟩:=uz z
 refine ⟨a*c+b*d,a*c.derivative+b*d.derivative,?_⟩
 rw[ea,eb,s.tz_eq,s.tz_eq,ec,ed]
 have dx:(f.roots52^6).derivative=0:=by rw[show (6:ℕ)=3*2 from rfl,pow_mul,derivative_square]
 simp only[derivative_mul,dx,zero_mul,zero_add]
 ring
end
end Span47
end
section
def restrict {U:Finset K} (sub:U⊆S):Family47 U q:=
 ⟨f.a,f.b,f.c,f.H,f.Y0,f.Y1,f.hn,f.hd,f.hu,f.hs,
  fun z hz=> f.an z (sub hz),fun z hz=> f.ad z (sub hz),
  fun z hz=> f.bd z (sub hz),fun z hz=> f.cd z (sub hz),
  fun z hz=> f.cf z (sub hz),fun z hz=> f.fit z (sub hz),fun z hz=> f.support z (sub hz),fun z hz=> f.noRoot z (sub hz),
  f.roots52,fun z hz=> f.rootRows52 z (sub hz),fun z hz=> f.support53 z (sub hz),fun z hz=> f.cf60 z (sub hz),fun z hz=>f.rootsHigh64 z (sub hz),fun z hz=>f.fit67 z (sub hz),fun z hz=>f.tight70 z (sub hz)⟩
namespace Span47
variable {f} (s:f.Span47)
theorem linear_restrict (root:s.Initial52) (hq:q=1∨q=2) (hs:1447901≤ S.card)
  (i:Fin 2) (n:s.T i≠0):
  ∃ U:Finset K,∃ sub:U⊆S,S.card≤ U.card+1447900∧(f.restrict sub).Linear:=by
 have someT:s.T 0≠0∨s.T 1≠0:=by
  fin_cases i
  ·exact Or.inl n
  ·exact Or.inr n
 obtain ⟨g,r,t,gn,cop,e,e'⟩:=split_pair someT
 have tr (z:K):s.tz z=g*(r+zc47 q z*t):=by
  rw[tz,part,e,e'];ring
 obtain ⟨U,sub,large,cr⟩:=good_labels s.dn cop hq S
 have hd:=s.dd
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< U.card)
 have yn:s.tz y≠0:=by
  rw[tr]
  apply mul_ne_zero gn
  intro h
  have d:=cr y hy
  rw[h] at d
  have a:=d.isUnit_of_dvd (dvd_zero _)
  have b:=natDegree_le_of_dvd (a.dvd:s.D∣(1:K[X])) one_ne_zero
  rw[natDegree_one] at b
  have:=s.T_deg i n
  omega
 refine ⟨U,sub,by omega,f.b y*s.T 0,f.b y*s.T 1,f.a y*s.tz y,
  mul_ne_zero (f.an _ (sub hy)) yn,?_⟩
 intro z hz
 change f.a z*(f.b y*s.T 0+zc47 q z*(f.b y*s.T 1))=f.b z*(f.a y*s.tz y)
 have w:=s.pair_linear root i n z y (sub hz) (sub hy) gn (tr z) (tr y) (cr z hz) (cr y hy)
 unfold tz part at w
 rw[tz,part]
 linear_combination -w
end Span47
end
section
noncomputable def msg (z:K):=f.Y0+C (z^q)*f.Y1
structure Rich where
 l:K[X]
 hl:f.H*l=Ndom
 ld:l.natDegree≤92088
 P:K→K[X]
 J:K→K[X]
 pd: ∀ z∈S,(P z).natDegree≤1048575
 jd: ∀ z∈S,f.H.natDegree≤(J z).natDegree+620012
 jh: ∀ z∈S,J z∣f.H
 jy: ∀ z∈S,J z∣P z+f.msg z
 fp: ∀ z∈S,J z^3∣f.a z*(P z)^4+f.H*f.b z*(P z)^2+f.c z
 fn: ∀ z∈S,f.a z*(P z)^4+f.H*f.b z*(P z)^2+f.c z≠0
 M0:K→K[X]
 M1:K→K[X]
 M2:K→K[X]
 md0: ∀ z∈S,(M0 z).natDegree≤5604849
 md1: ∀ z∈S,(M1 z).natDegree≤3507699
 md2: ∀ z∈S,(M2 z).natDegree≤1410549
 flat0: ∀ z∈S,(M0 z).derivative=0
 flat1: ∀ z∈S,(M1 z).derivative=0
 flat2: ∀ z∈S,(M2 z).derivative=0
 m1: ∀ z∈S,f.H^2∣M1 z+(f.H*f.b z*f.msg z).derivative
 m0: ∀ z∈S,f.H^4∣M0 z+M1 z*(f.msg z)^2+M2 z*(f.msg z)^4+
   ((f.a z*(f.msg z)^4+f.H*f.b z*(f.msg z)^2+f.c z)*f.msg z).derivative
 tight54: ∀ z∈S,(M0 z).natDegree+(2097152-f.H.natDegree)≤5604849 ∧
  (M1 z).natDegree+(2097152-f.H.natDegree)≤3507699 ∧
  (M2 z).natDegree+(2097152-f.H.natDegree)≤1410549
def Rich.restrict {f:Family47 S q} (r:f.Rich) {U:Finset K} (sub:U⊆S):
  (f.restrict sub).Rich:=
 ⟨r.l,r.hl,r.ld,r.P,r.J,fun z hz=> r.pd z (sub hz),fun z hz=> r.jd z (sub hz),
  fun z hz=> r.jh z (sub hz),fun z hz=> r.jy z (sub hz),fun z hz=> r.fp z (sub hz),
  fun z hz=> r.fn z (sub hz),r.M0,r.M1,r.M2,fun z hz=> r.md0 z (sub hz),
  fun z hz=> r.md1 z (sub hz),fun z hz=> r.md2 z (sub hz),
  fun z hz=> r.flat0 z (sub hz),fun z hz=> r.flat1 z (sub hz),
  fun z hz=> r.flat2 z (sub hz),fun z hz=> r.m1 z (sub hz),fun z hz=> r.m0 z (sub hz),fun z hz=>r.tight54 z (sub hz)⟩
end
section
private theorem deriv_dvd47 {x p:K[X]} (f:x.derivative=0) (h:x∣p):x∣p.derivative:=by
 obtain ⟨r,e⟩:=h
 rw[e,derivative_mul,f,zero_mul,zero_add]
 exact dvd_mul_right _ _
theorem lift47 {x y Yp a b c p0 p1 p2:K[X]} (dy:x∣Yp-y)
  (base:x^3∣a*y^4+b*y^2+c) (mid:x∣b)
  (small:x^2∣p1+(b*y).derivative)
  (big:x^4∣p0+p1*y^2+p2*y^4+((a*y^4+b*y^2+c)*y).derivative):
  x^3∣c+a*Yp^4+b*Yp^2∧x^2∣p1+(b*Yp).derivative ∧
  x^4∣p0+p1*Yp^2+p2*Yp^4+((a*Yp^4+b*Yp^2+c)*Yp).derivative:=by
 let w:=Yp-y
 have ep:Yp=y+w:=by unfold w;ring
 have x2:x^2∣w^2:=pow_dvd_pow_of_dvd dy _
 have x4:x^4∣w^4:=pow_dvd_pow_of_dvd dy _
 have b2:x^2∣(b*w).derivative:=
  deriv_dvd47 (derivative_square _) (by rw[sq];exact mul_dvd_mul mid dy)
 have ex:a*Yp^4+b*Yp^2+c=a*y^4+b*y^2+c+a*w^4+b*w^2:=by
  rw[ep,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  ring
 refine ⟨?_,?_,?_⟩
 ·rw[show c+a*Yp^4+b*Yp^2=a*Yp^4+b*Yp^2+c by ring,ex]
  exact dvd_add (dvd_add base (dvd_mul_of_dvd_right
    ((pow_dvd_pow x (by decide:3≤4)).trans x4) _)) (by rw[pow_succ' x 2];exact mul_dvd_mul mid x2)
 ·rw[ep,mul_add,derivative_add,←add_assoc]
  exact dvd_add small b2
 have xw:x^4∣((a*y^4+b*y^2+c)*w).derivative:=
  deriv_dvd47 (derivative_fourth _) (by rw[pow_succ x 3];exact mul_dvd_mul base dy)
 have xP:x^4∣(p2+(a*Yp).derivative)*w^4:=dvd_mul_of_dvd_right x4 _
 have xs:x^4∣(p1+(b*y).derivative+(b*w).derivative)*w^2:=by
  rw[show (4:ℕ)=2+2 from rfl,pow_add]
  exact mul_dvd_mul (dvd_add small b2) x2
 have h:=dvd_add (dvd_add (dvd_add big xw) xP) xs
 convert h using 1
 rw[ex,ep,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
 rw[show (2:ℕ)^2=4 from rfl]
 simp only[derivative_add,derivative_mul,derivative_square,derivative_fourth,
  zero_mul,mul_zero,zero_add,add_zero]
 ring
end
section
noncomputable def Mi (D:KerD45Data) (i:Fin 3):=(D.Pj i).comp (X^2)
theorem jet_at47 (D:KerD45Data) (i:I) (hi:2≤ D.k i) (Yp:K[X])
  (ey:Yp.eval (BinaryIRSProfile.domain i)=D.y i):
  (X-C (BinaryIRSProfile.domain i))^3∣D.gj 0+D.gj 2*Yp^4+D.gj 1*Yp^2 ∧
  (X-C (BinaryIRSProfile.domain i))^2∣Mi D 1+(D.gj 1*Yp).derivative ∧
  (X-C (BinaryIRSProfile.domain i))^4∣Mi D 0+Mi D 1*Yp^2+Mi D 2*Yp^4+
    ((D.gj 2*Yp^4+D.gj 1*Yp^2+D.gj 0)*Yp).derivative:=by
 let x:=BinaryIRSProfile.domain i
 let π:=X-C x
 let y:=D.y i
 have ep:π∣Yp-C y:=dvd_iff_isRoot.mpr (by rw[IsRoot,eval_sub,eval_C,ey,sub_self])
 have b:π∣D.gj 1:=dvd_iff_isRoot.mpr (native_middle_root_of_high_site i hi)
 have c:π^3∣D.gj 2*C y^4+D.gj 1*C y^2+D.gj 0:=
  (pow_dvd_pow _ (by omega:3≤2*D.k i-1)).trans (recv47 D i)
 apply lift47 ep c b
 ·have u:π^2∣(D.A0sh y 1).comp (X^2):=(pow_dvd_comp_X_sq_iff _ x 1).mpr
   ((pow_dvd_pow _ (show 1≤ D.k i-(1:Fin 3).val by norm_num;omega)).trans (D.local_shifted_ords i 1).1)
  convert u using 1
  rw[derivative_mul,derivative_C,mul_zero,add_zero,gj_derivative]
  simp[A0sh,Bsh,Mi,y]
  ring
 ·have u:π^4∣(D.A0sh y 0).comp (X^2):=(pow_dvd_comp_X_sq_iff _ x 2).mpr
   ((pow_dvd_pow _ (show 2≤ D.k i-(0:Fin 3).val by norm_num;omega)).trans (D.local_shifted_ords i 0).1)
  convert u using 1
  simp only[derivative_mul,derivative_add,derivative_fourth,derivative_square,
   derivative_C,mul_zero,add_zero,gj_derivative]
  simp[A0sh,Bsh,Mi,y]
  ring
theorem loc_squarefree47 (A:Finset I):Squarefree (loc A):=by
 intro x div
 obtain ⟨r,h⟩:=div
 have xh:loc A∣(x*r)^2:=⟨r,by rw[h];ring⟩
 obtain ⟨p,hp⟩:=loc_sq _ _ xh
 have n:x*r≠0:=by
  intro e
  apply loc_nonzero A
  rw[h,mul_assoc,e,mul_zero]
 have e:x*p=1:=by
  apply mul_left_cancel₀ n
  rw[mul_one,show x*r*(x*p)=loc A*p by rw[h];ring]
  exact hp.symm
 exact ⟨⟨x,p,e,by rw[mul_comm,e]⟩,rfl⟩
end
section
def Wide:Prop:= ∀z∈S,194352≤(denominator (f.a z)).natDegree
theorem Wide.restrict {f:Family47 S q} (w:f.Wide) {U:Finset K} (sub:U⊆S):
  (f.restrict sub).Wide:=fun z hz=> w z (sub hz)
end
section
def Wider:Prop:= ∀z∈S,194352≤(denominator (f.a z)).natDegree
theorem Wider.restrict {f:Family47 S q} (w:f.Wider) {U:Finset K} (sub:U⊆S):
  (f.restrict sub).Wider:=fun z hz=> w z (sub hz)
def Seed47:Prop:=
 ∀ (T:Finset K),T⊆S→85≤ T.card → ∀ A:K[X],
  (∀z∈T,A∣f.a z) → ∀z∈S,A∣f.a z
def Hard:Prop:=f.Wide∧f.Seed47∧∃ r:f.Rich,∀z∈S,f.b z≠0 ∧
 ∃ D:KerD45Data,∃ _s:KerD45Syzygy D,
  f.a z=D.gj 2∧f.H*f.b z=D.gj 1∧f.c z=D.gj 0∧f.H=loc (nativeHighSites D) ∧
  (cost D+(D.n0+D.n1)≤361975∧100*cost D+200*(D.n0+D.n1)≤37871100 ∧
   (4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤1087094+(denominator (D.gj 2)).natDegree ∧
     (4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤1048577+(denominator (D.gj 2)).natDegree ∨
       16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤3336815+7*(denominator (D.gj 2)).natDegree))∧
   1000*cost D+1280*(2*D.n0+D.n1)≤314511000+1210*D.n3∧
   cost D+(D.n0+D.n1)≤104100+(denominator (D.gj 2)).natDegree)∧D.n0+D.n1≤92088 ∧
  r.M0 z=Mi D 0∧r.M1 z=Mi D 1∧r.M2 z=Mi D 2∧D.a3=D.n3∧
  ∀y∈S,(f.c y).natDegree≤cost D+4194300
theorem Hard.restrict {f:Family47 S q} (h:f.Hard) {U:Finset K} (sub:U⊆S):
  (f.restrict sub).Hard:=by
 obtain ⟨wide,seed,r,hard⟩:=h
 refine ⟨wide.restrict sub,?_,r.restrict sub,?_⟩
 ·intro T t n A all z hz
  exact seed T (Finset.Subset.trans t sub) n A all z (sub hz)
 intro z hz
 obtain ⟨a,D,s,b,c,d,e,k,l,m,n,o,f3,ac⟩:=hard z (sub hz)
 exact ⟨a,D,s,b,c,d,e,k,l,m,n,o,f3,fun y hy=>ac y (sub hy)⟩
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 850000
namespace Family47
namespace V47
abbrev Vec:=Bool→K[X]
abbrev Mat:=Bool→Bool→K[X]
def ht (p:Vec):ℕ:=max (p false).natDegree (p true).natDegree
def prim (p:Vec):Prop:=IsCoprime (p false) (p true)
noncomputable def det (p d:Vec):=p true*d false+p false*d true
noncomputable def sq (p:Vec):Vec:=fun i=> p i^2
noncomputable def col (M:Mat) (j:Bool):Vec:=fun i=> M i j
noncomputable def atx (p:Vec) (x:K[X]):K[X]:=p false+x*p true
theorem at_le (p:Vec) (i:Bool):(p i).natDegree≤ ht p:=by
 cases i
 ·exact le_max_left ..
 ·exact le_max_right ..
theorem le_ht {p:Vec} {n:ℕ} (h: ∀ i,(p i).natDegree≤ n):ht p≤ n:=
 max_le (h false) (h true)
theorem ach (p:Vec): ∃ i,(p i).natDegree=ht p:=by
 unfold ht
 rcases le_total (p false).natDegree (p true).natDegree with h|h
 ·exact ⟨true,(max_eq_right h).symm⟩
 ·exact ⟨false,(max_eq_left h).symm⟩
theorem prim.live {p:Vec} (a:prim p): ∃ i,p i≠0∧(p i).natDegree=ht p:=by
 obtain ⟨i,h⟩:=ach p
 by_cases n:p i≠0
 ·exact ⟨i,n,h⟩
 have ez:ht p=0:=by rw[←h,not_ne_iff.mp n,natDegree_zero]
 have yes: ∃ k,p k≠0:=by
  by_contra! no
  obtain ⟨s,t,e⟩:=a
  simp[no] at e
 obtain ⟨k,y⟩:=yes
 exact ⟨k,y,le_antisymm (at_le _ _) (by rw[ez];omega)⟩
theorem ht_sq (p:Vec):ht (sq p)=2*ht p:=by
 unfold ht sq
 simp only[natDegree_pow]
 omega
theorem prim.squared {p:Vec} (a:prim p):prim (sq p):=by
 exact IsCoprime.pow a
theorem prim.remove {p:Vec} (cp:prim p) {z u:K[X]}
  (h: ∀ i,z∣p i*u):z∣u:=by
 obtain ⟨s,t,e⟩:=cp
 have f:=dvd_add (dvd_mul_of_dvd_right (h false) s) (dvd_mul_of_dvd_right (h true) t)
 rw[←mul_assoc,←mul_assoc,←add_mul,e,one_mul] at f
 exact f
theorem prim.factor {p d:Vec} (cp:prim p) (e:det p d=0):
  ∃ r:K[X],∀ i,d i=p i*r:=by
 obtain ⟨s,t,one⟩:=cp
 have cr:p true*d false=p false*d true:=by
  unfold det at e
  simpa [CharTwo.sub_eq_add] using sub_eq_zero.mp (show p true*d false-p false*d true=0 by rw[CharTwo.sub_eq_add];exact e)
 refine ⟨s*d false+t*d true,?_⟩
 rintro (_|_)
 ·linear_combination -(d false)*one+t*cr
 ·linear_combination -(d true)*one-s*cr
theorem prim.reduced (p:Vec) (nz:p false≠0∨p true≠0):
  ∃ e:K[X],∃ r:Vec,e≠0∧(∀i,p i=e*r i)∧prim r∧e.natDegree+ht r=ht p:=by
 obtain ⟨e,a,b,en,af,at',cop⟩:=reduce47 _ _ nz
 let r:Vec:=fun i=> if i then b else a
 have rr (i:Bool):p i=e*r i:=by cases i;exact af;exact at'
 have cp:prim r:=cop
 obtain ⟨i,ni,hi⟩:=cp.live
 refine ⟨e,r,en,rr,cp,le_antisymm ?_ (le_ht ?_)⟩
 ·rw[←hi,←natDegree_mul en ni,←rr]
  exact at_le _ _
 ·intro j
  rw[rr]
  exact natDegree_mul_le.trans (Nat.add_le_add_left (at_le _ _) _)
theorem det_deg (p d:Vec):(det p d).natDegree≤ ht p+ht d:=by
 unfold det
 apply (natDegree_add_le _ _).trans
 exact max_le (natDegree_mul_le.trans (Nat.add_le_add (at_le _ _) (at_le _ _)))
  (natDegree_mul_le.trans (Nat.add_le_add (at_le _ _) (at_le _ _)))
end V47
section
open V47
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
section
noncomputable def msg47 (f:Family47 S q):Vec:=fun i=> if i then f.Y1 else f.Y0
noncomputable def CM47 (t:Pack47 f False):Mat:=
 fun i j=> if i then (if j then t.c₃ else t.c₂) else (if j then t.c₁ else t.c₀)
structure Duo47 (f:Family47 S q) where
 t:Pack47 f False
 e:K[X]
 g:K[X]
 p:Vec
 d:Vec
 en:e≠0
 gn:g≠0
 pp:prim p
 dd:prim d
 tf:t.R=e*p false
 tt:t.T=e*p true
 gf:t.U=g*d false
 gt:t.W=g*d true
 vt:t.V=0
 pe:e.natDegree+ht p≤361975
 dg:g.natDegree+ht d≤361975
 nz:det (V47.sq p) d≠0
 jet: ∀i j,f.H^3∣CM47 t i j+e*p j*(msg47 f i)^4+f.H*(g*d i)*(msg47 f j)^2
theorem Pack47.jet47 (t:Pack47 f False) (hq:q=1∨q=2) (hs:4≤ S.card):
  ∀ i j,f.H^3∣CM47 t i j+(if j then t.T else t.R)*(msg47 f i)^4+
   f.H*(if i then t.W else t.U)*(msg47 f j)^2:=by
 have v:=(t.high id).1
 have all (z:K) (_:z∈S):
   f.H^3∣cubic47 (zc47 q z)
    (t.c₀+t.R*f.Y0^4+f.H*t.U*f.Y0^2) (t.c₁+t.T*f.Y0^4+f.H*t.U*f.Y1^2)
    (t.c₂+t.R*f.Y1^4+f.H*t.W*f.Y0^2) (t.c₃+t.T*f.Y1^4+f.H*t.W*f.Y1^2):=by
  have e:=t.contact z
  rw[add_assoc,zc47,formCubic47,v] at e
  convert e using 1
  unfold cubic47 zc47
  ring
 obtain ⟨a,b,c,d⟩:=cubic47_dvd hq hs all
 rintro (_|_) (_|_)
 ·exact a
 ·exact b
 ·exact c
 ·exact d
theorem Pack47.duo (t:Pack47 f False) (hq:q=1∨q=2) (hs:4≤ S.card):
  Nonempty (Duo47 f):=by
 let r:Vec:=fun i=> if i then t.T else t.R
 let u:Vec:=fun i=> if i then t.W else t.U
 obtain ⟨vt,live⟩:=t.high id
 unfold rs47 at live
 rw[vt,mul_zero,sub_zero] at live
 have rn:r false≠0∨r true≠0:=by
  change t.R≠0∨t.T≠0
  by_contra! h
  simp[h.1,h.2] at live
 have un:u false≠0∨u true≠0:=by
  change t.U≠0∨t.W≠0
  by_contra! h
  simp[h.1,h.2] at live
 obtain ⟨e,p,en,ep,cp,pe⟩:=prim.reduced r rn
 obtain ⟨g,d,gn,gd,cd,dg⟩:=prim.reduced u un
 have ef:t.R=e*p false:=ep false
 have et:t.T=e*p true:=ep true
 have gf:t.U=g*d false:=gd false
 have gt:t.W=g*d true:=gd true
 refine ⟨t,e,g,p,d,en,gn,cp,cd,ef,et,gf,gt,vt,?_,?_,?_,?_⟩
 ·rw[pe]
  exact max_le t.rd t.td
 ·rw[dg]
  exact max_le t.ud t.wd
 ·intro no
  apply live
  rw[ef,et,gf,gt]
  unfold det V47.sq at no
  linear_combination e^2*g*no
 ·intro i j
  rw[←ep,←gd]
  exact t.jet47 hq hs i j
namespace Duo47
variable (a:Duo47 f)
noncomputable def M:Mat:=CM47 a.t
theorem cd (i j:Bool):(a.M i j).natDegree≤4556275:=by
 cases i<;>cases j
 ·exact a.t.c0d
 ·exact a.t.c1d
 ·exact a.t.c2d
 ·exact a.t.c3d
theorem cf (i j:Bool):(a.M i j).natDegree≤2459123+f.H.natDegree:=by
 cases i<;>cases j
 ·exact a.t.c0f
 ·exact a.t.c1f
 ·exact a.t.c2f
 ·exact a.t.c3f
theorem root_out (hs:100000000≤ S.card)
  (N:Vec) (T:K[X]) (tn:T≠0)
  (eq: ∀i j,T^4*a.M i j+a.e*a.p j*(N i)^4+f.H*(a.g*a.d i)*T^2*(N j)^2=0):
  False:=by
 have:=a.t.card
 obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega:0< a.t.I₀.card)
 obtain ⟨g,ha,hb,hc⟩:=a.t.factor z hz
 have a0:=eq false false
 have b0:=eq false true
 have a1:=eq true false
 have b1:=eq true true
 change T^4*a.t.c₀+_+_=0 at a0
 change T^4*a.t.c₁+_+_=0 at b0
 change T^4*a.t.c₂+_+_=0 at a1
 change T^4*a.t.c₃+_+_=0 at b1
 let x:=C (z^q)
 apply f.noRoot z (a.t.sub hz) (N false+x*N true) T tn
 rw[ha,hb,hc,a.tf,a.tt,a.gf,a.gt,a.vt,
  show (N false+x*N true)^4=((N false+x*N true)^2)^2 by ring,
  add_pow_char _ _ 2,add_pow_char _ _ 2]
 change g*ax47 (x^2) _ _*_+f.H*(g*bx47 (x^2) _ _ _)*_*_+g*cubic47 (x^2) _ _ _ _*_=0
 unfold ax47 bx47 cubic47
 linear_combination g*a0+g*x^2*b0+g*x^4*a1+g*x^6*b1
end Duo47
end
namespace Duo47
variable (a:Duo47 f)
section
noncomputable def O:Vec:=fun i=> det a.p (a.M i)
noncomputable def B:K[X]:=det a.p (V47.sq (msg47 f))
theorem oh (i:Bool):f.H^3∣a.O i+f.H*a.g*a.d i*a.B:=by
 obtain ⟨l,h⟩:=a.jet i false
 obtain ⟨r,k⟩:=a.jet i true
 refine ⟨a.p true*l+a.p false*r,?_⟩
 unfold O B det V47.sq M
 linear_combination a.p true*h+a.p false*k -
  a.e*a.p false*a.p true*(msg47 f i)^4*CharTwo.two_eq_zero (R:=K[X])
theorem od:ht a.O≤ ht a.p+2459123+f.H.natDegree:=by
 apply le_ht
 intro i
 have h:=(det_deg a.p (a.M i)).trans (Nat.add_le_add_left (le_ht (a.cf i)) _)
 unfold O
 omega
theorem dz:det a.d a.O=0:=by
 have div:f.H^3∣det a.d a.O:=by
  obtain ⟨l,h⟩:=a.oh false
  obtain ⟨r,k⟩:=a.oh true
  refine ⟨a.d true*l+a.d false*r,?_⟩
  unfold det
  linear_combination a.d true*h+a.d false*k-
   a.d true*a.d false*f.H*a.g*a.B*CharTwo.two_eq_zero (R:=K[X])
 by_contra n
 have he:=natDegree_le_of_dvd div n
 rw[natDegree_pow] at he
 have:=det_deg a.d a.O
 have:=f.hd
 have:=a.pe
 have:=a.dg
 have:=a.od
 omega
structure Link where
 L:K[X]
 err:K[X]
 rel: ∀ i,a.O i=f.H*a.d i*L
 low:L=a.g*a.B+f.H^2*err
 ld:L.natDegree+ht a.d≤2459123+ht a.p
theorem link:Nonempty a.Link:=by
 obtain ⟨r,rr⟩:=a.dd.factor a.dz
 have d:f.H^3∣r+f.H*a.g*a.B:=by
  apply a.dd.remove
  intro i
  convert a.oh i using 1
  rw[rr];ring
 obtain ⟨s,hs⟩:=d
 let L:=a.g*a.B+f.H^2*s
 have rl:r=f.H*L:=by
  unfold L
  linear_combination hs-f.H*a.g*a.B*CharTwo.two_eq_zero (R:=K[X])
 have rel (i:Bool):a.O i=f.H*a.d i*L:=by rw[rr,rl];ring
 refine ⟨L,s,rel,rfl,?_⟩
 by_cases zero:L=0
 ·rw[zero,natDegree_zero]
  have:=a.dg
  omega
 obtain ⟨i,ni,n⟩:=a.dd.live
 have u:=(at_le a.O i).trans a.od
 rw[rel,natDegree_mul (mul_ne_zero f.hn ni) zero,natDegree_mul f.hn ni,n] at u
 omega
end
section
theorem flat_of (h:(a.p false*a.p true).derivative=0):
  ∀i,(a.p i).derivative=0:=by
 have d:det a.p (fun i=> (a.p i).derivative)=0:=by
  unfold det
  rw[derivative_mul,mul_comm (a.p false).derivative] at h
  exact h
 obtain ⟨r,rr⟩:=a.pp.factor d
 intro i
 have v:a.p i∣(a.p i).derivative:=⟨r,rr i⟩
 by_cases z:(a.p i).natDegree=0
 ·exact derivative_of_natDegree_zero z
 exact by_contra (fun ne=> (natDegree_derivative_lt z).not_ge (natDegree_le_of_dvd v ne))
theorem denom_add {F:Type*} [Field F] [CharP F 2] {h p e:F[X]} (en:e≠0) (hn:h≠0) (pn:p≠0)
  (dp:p.derivative=0):
  (denominator (h*e*p)).natDegree+p.natDegree≤(h*e*p).natDegree ∧
  (denominator (h*e*p)).natDegree≤ h.natDegree+(denominator e).natDegree:=by
 let G (x:F[X]):=EuclideanDomain.gcd x x.derivative
 have ng {x:F[X]} (n:x≠0):G x≠0:=by
  intro z
  have d:G x∣x:=EuclideanDomain.gcd_dvd_left ..
  exact n (by simpa [z] using d)
 have f {x:F[X]} (n:x≠0):
   (G x).natDegree+(denominator x).natDegree=x.natDegree:=by
  let g:=EuclideanDomain.gcd x x.derivative
  have ga:g∣x:=EuclideanDomain.gcd_dvd_left _ _
  have gn:g≠0:=fun z=> n (by simpa [z] using ga)
  have fact:g*denominator x=x:=EuclideanDomain.mul_div_cancel' gn ga
  change g.natDegree+_=_
  rw[←natDegree_mul gn (denominator_nonzero_and_relation x n).1,fact]
 have dvd:G e*p∣G (h*e*p):=by
  apply EuclideanDomain.dvd_gcd
  ·exact mul_dvd_mul (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left e e.derivative) h) (dvd_refl _)
  rw[derivative_mul,dp,mul_zero,add_zero,derivative_mul]
  exact mul_dvd_mul (dvd_add
   (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left e e.derivative) h.derivative)
   (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right e e.derivative) h)) (dvd_refl _)
 have ne:=mul_ne_zero (mul_ne_zero hn en) pn
 have g:=natDegree_le_of_dvd dvd (ng ne)
 rw[natDegree_mul (ng en) pn] at g
 have h1:=f ne
 have h2:=f en
 rw[natDegree_mul (mul_ne_zero hn en) pn,natDegree_mul hn en] at h1 ⊢
 omega
theorem factored (z:K) (hz:z∈a.t.I₀):
  ∃ h:K[X],f.a z=h*a.e*atx a.p (zc47 q z) ∧
  f.b z=h*a.g*atx a.d ((zc47 q z)^2) ∧
  f.c z=h*cubic47 (zc47 q z) a.t.c₀ a.t.c₁ a.t.c₂ a.t.c₃:=by
 obtain ⟨h,ha,hb,hc⟩:=a.t.factor z hz
 refine ⟨h,?_,?_,hc⟩
 ·rw[ha,a.tf,a.tt];unfold ax47 atx;ring
 ·rw[hb,a.gf,a.gt,a.vt];unfold bx47 atx;ring
theorem linearDeg (p:Vec) {n:ℕ} (hq:q=1∨q=2) {J:Finset K}
  (hs:4≤ J.card) (h: ∀z∈J,(atx p (zc47 q z)).natDegree≤ n):
  ht p≤ n:=by
 have c (z:K) (hz:z∈J):
   (cubic47 (zc47 q z) (p false) (p true) 0 0).natDegree≤ n:=by
  simpa [cubic47,atx] using h z hz
 obtain ⟨d,e,_⟩:=cubic47_deg hq hs c
 exact max_le d e
theorem psmall (flat: ∀i,(a.p i).derivative=0) (wide:f.Wider)
  (hq:q=1∨q=2) (hs:100000000≤ S.card)
  {k den ℓ:ℕ} (ad0:∀ z∈S,(f.a z).natDegree+ℓ≤k)
  (wd0:∀ z∈S,den≤(denominator (f.a z)).natDegree) (pick:4*k+ℓ≤1087094+den):
  ht a.p≤126510:=by
 have:=a.t.card
 apply linearDeg _ hq (by omega:4≤ a.t.I₀.card)
 intro z hz
 obtain ⟨h,ha,_⟩:=a.factored z hz
 have an:=f.an z (a.t.sub hz)
 have ad:=ad0 z (a.t.sub hz)
 have wd:=wd0 z (a.t.sub hz)
 have lb:=wide z (a.t.sub hz)
 rw[ha] at an ad lb wd
 have dp:(atx a.p (zc47 q z)).derivative=0:=by
  rw[atx,derivative_add,derivative_mul,derivative_of_natDegree_zero (zc47_deg q z),flat,flat]
  ring
 have:=(denom_add a.en (left_ne_zero_of_mul (left_ne_zero_of_mul an))
   (right_ne_zero_of_mul an) dp).1
 omega
end
end Duo47
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
namespace Twin
variable {S:KerD45Syzygy D} (f:Twin S)
noncomputable def core47 {F:Type*} [Field F] (a:F[X]):=EuclideanDomain.gcd a a.derivative
theorem deggcd47 {F:Type*} [Field F] [CharP F 2] (a:F[X]) (an:a≠0) :
  (denominator a).natDegree+(core47 a).natDegree=a.natDegree:=by
 have gd:core47 a∣a:=EuclideanDomain.gcd_dvd_left a a.derivative
 have g:core47 a≠0:=by intro h; rw[h] at gd;exact an (zero_dvd_iff.mp gd)
 have dn:=(denominator_nonzero_and_relation _ an).1
 have eq:core47 a*denominator a=a:=EuclideanDomain.mul_div_cancel' g gd
 rw[←natDegree_mul dn g,mul_comm,eq]
def FourthRows72 (D:KerD45Data):Prop:=
  290550848011≤1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-
     1098466*(D.n3:ℤ)-78933*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
  294233993343≤1000000*((D.W_F:ℤ)-5242874)+2476003*(D.n0:ℤ)+1237926*(D.n1:ℤ)-
     1146104*(D.n3:ℤ)-72630*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)
include f in
theorem guard47 (unpaid:¬ FourthRows72 D) :
  183026≤(denominator (D.gj 2)).natDegree ∧
  (core47 (D.gj 2)).natDegree≤71286∧f.E.natDegree≤119088 ∧
  (loc (low D)).natDegree≤101998∧D.n3≤39696∧cost D≤361975∧183026≤ cost D ∧
  (core47 (D.gj 2)).natDegree+2*f.E.natDegree≤245372 ∧
  2*(core47 (D.gj 2)).natDegree+f.E.natDegree+4*(loc (low D)).natDegree≤407992:=by
 have g:=deggcd47 _ D.g2_ne_zero
 have a:=(degABC D).1
 have sh:=f.cap.short
 have sh63:=f.width63
 have ec:=f.cap.high
 have sx:=f.cap.syz
 have sl:=f.slack
 have ev63:=f.even67
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 have c:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by
  have low:=D.hWF_lo
  change 5242875≤ D.W_F+1 at low
  change ((D.W_F+1-5242875:ℕ):ℤ)=(D.W_F:ℤ)-5242874
  omega
 unfold FourthRows72 at unpaid
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>omega
include f in
theorem guard50 (unpaid:¬ FourthRows72 D) (u:ℕ)
  (u3:3*u≤(core47 (D.gj 2)).natDegree+f.E.natDegree)
  (u4:4*u≤(core47 (D.gj 2)).natDegree+2*f.E.natDegree) :
  u≤47524∧28*u+2*f.E.natDegree ≤1473226:=by
 have g:=deggcd47 _ D.g2_ne_zero
 have a:=(degABC D).1
 have sh:=f.cap.short
 have sh63:=f.width63
 have ec:=f.cap.high
 have sx:=f.cap.syz
 have sl:=f.slack
 have ev63:=f.even67
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 have c:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by
  have low:=D.hWF_lo
  change 5242875≤ D.W_F+1 at low
  change ((D.W_F+1-5242875:ℕ):ℤ)=(D.W_F:ℤ)-5242874
  omega
 unfold FourthRows72 at unpaid
 constructor<;>lia
include f in
theorem weight50 :
  cost D+2*(loc (low D)).natDegree+f.E.natDegree≤481062 ∧
  2*cost D+3*(loc (low D)).natDegree≤723950 ∧
  cost D+(loc (low D)).natDegree≤361975:=by
 have sh:=f.cap.short
 have sh63:=f.width63
 have ec:=f.cap.high
 have sx:=f.cap.syz
 have h:=f.cap.raw
 constructor
 ·omega
 constructor<;>omega
end Twin
section
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace Family47
variable {S:Finset K} {q:ℕ}
structure Bands (f:Family47 S q) (cap den mid:ℕ) where
 r:f.Rich
 ad:∀z∈S,(f.a z).natDegree+r.l.natDegree≤ cap
 bd:∀z∈S,(f.b z).natDegree≤ cap
 cd:∀z∈S,(f.c z).natDegree+r.l.natDegree≤4194300+cap
 wd:∀z∈S,den≤(denominator (f.a z)).natDegree
 md:∀z∈S,mid≤(f.b z).natDegree
 ld:cap=361975 → r.l.natDegree≤92088
end Family47
end
section
set_option maxHeartbeats 850000
namespace Family47
open V47
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
namespace Duo47
variable (a:Duo47 f)
section
theorem ht_point (p:Vec) {J:Finset K} (hq:q=1∨q=2) (hs:4≤ J.card)
  (b:Bool):∃z∈J,ht p≤(atx p (if b then (zc47 q z)^2 else zc47 q z)).natDegree:=by
 by_contra! e
 obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega:0< J.card)
 have:=e z hz
 have maxd:ht p≤ht p-1:=by
  cases b
  ·exact linearDeg p hq hs fun z hz => by have y:=e z hz;simp at y;omega
  have d (z:K) (hz:z∈J) :
   (cubic47 (zc47 q z) (p false) 0 (p true) 0).natDegree≤ht p-1:=by
   have l:(atx p (zc47 q z ^ 2)).natDegree<ht p:=e z hz
   simpa [cubic47,atx] using (show (atx p (zc47 q z ^ 2)).natDegree≤ht p-1 by omega)
  obtain ⟨u,_,v,_⟩:=cubic47_deg hq hs d
  exact max_le u v
 omega
variable {k den mid:ℕ} (p:f.Bands k den mid)
theorem c_price (hq:q=1∨q=2) (hs:100000000≤ S.card) :
  ∀ i j,(a.M i j).natDegree≤4194300+k-p.r.l.natDegree:=by
 have:=a.t.card
 have c (z:K) (hz:z∈a.t.I₀) :
   (cubic47 (zc47 q z) a.t.c₀ a.t.c₁ a.t.c₂ a.t.c₃).natDegree≤4194300+k-p.r.l.natDegree:=by
  obtain ⟨u,ha,_,hc⟩:=a.factored z hz
  have cd:=p.cd z (a.t.sub hz)
  have an:=f.an z (a.t.sub hz)
  rw[ha] at an
  rw[hc] at cd
  by_cases zero:cubic47 (zc47 q z) a.t.c₀ a.t.c₁ a.t.c₂ a.t.c₃=0
  ·rw[zero,natDegree_zero];omega
  rw[natDegree_mul (left_ne_zero_of_mul (left_ne_zero_of_mul an)) zero] at cd
  omega
 obtain ⟨d,v,y,z⟩:=cubic47_deg hq (by omega:4≤ a.t.I₀.card) c
 rintro (_|_) (_|_)
 ·exact d
 ·exact v
 ·exact y
 ·exact z
end
section
variable {k den mid:ℕ} (p:f.Bands k den mid)
theorem den_le:(denominator a.e).natDegree≤a.e.natDegree:=by
 simpa using (denom_add a.en (one_ne_zero:(1:K[X])≠0)
  (one_ne_zero:(1:K[X])≠0) derivative_one).1
theorem atx_deg (r:Vec) {x:K[X]} (deg:x.natDegree=0) :
  (atx r x).natDegree≤ ht r:=by
 apply (natDegree_add_le _ _).trans
 apply max_le (at_le _ _)
 apply natDegree_mul_le.trans
 rw[deg,zero_add];exact at_le _ _
theorem pp_cost (flat:∀i,(a.p i).derivative=0)
  (hq:q=1∨q=2) (hs:100000000≤ S.card) :
  a.e.natDegree+ht a.p+p.r.l.natDegree≤ k∧den+ht a.p+p.r.l.natDegree≤ k ∧
  den+a.e.natDegree+ht a.p+p.r.l.natDegree≤ k+(denominator a.e).natDegree ∧
  mid+a.e.natDegree+ht a.p+p.r.l.natDegree≤ k+a.g.natDegree+ht a.d:=by
 have:=a.t.card
 obtain ⟨z,hz,hp⟩:=ht_point a.p hq (by omega:4≤ a.t.I₀.card) false
 change ht a.p≤(atx a.p (zc47 q z)).natDegree at hp
 obtain ⟨h,ha,hb,_⟩:=a.factored z hz
 have an:=f.an z (a.t.sub hz)
 have ad:=p.ad z (a.t.sub hz)
 have wd:=p.wd z (a.t.sub hz)
 have md:=p.md z (a.t.sub hz)
 rw[ha] at an ad wd
 have dp:(atx a.p (zc47 q z)).derivative=0:=by
  rw[atx,derivative_add,derivative_mul,derivative_of_natDegree_zero (zc47_deg q z),flat,flat]
  ring
 have hn:=left_ne_zero_of_mul (left_ne_zero_of_mul an)
 have pn:=right_ne_zero_of_mul an
 obtain ⟨m,r⟩:=denom_add a.en hn pn dp
 rw[natDegree_mul (mul_ne_zero hn a.en) pn,natDegree_mul hn a.en] at ad m
 rw[hb] at md
 have dd:=atx_deg a.d (show ((zc47 q z)^2).natDegree=0 by rw[natDegree_pow,zc47_deg])
 have ub:=md.trans natDegree_mul_le
 rw[natDegree_mul hn a.gn] at ub
 omega
include p in
theorem dd_cost (flat:∀i,(a.p i).derivative=0)
  (hq:q=1∨q=2) (hs:100000000≤ S.card) (nz:∀z∈S,f.b z≠0) :
  a.g.natDegree+ht a.d≤ k∧den+a.g.natDegree+ht a.d≤ k+(denominator a.e).natDegree:=by
 have:=a.t.card
 obtain ⟨z,hz,hp⟩:=ht_point a.d hq (by omega:4≤ a.t.I₀.card) true
 change ht a.d≤(atx a.d ((zc47 q z)^2)).natDegree at hp
 obtain ⟨h,ha,hb,_⟩:=a.factored z hz
 have an:=f.an z (a.t.sub hz)
 have bd:=p.bd z (a.t.sub hz)
 have wd:=p.wd z (a.t.sub hz)
 have md:=p.md z (a.t.sub hz)
 have bn:f.b z≠0:=nz z (a.t.sub hz)
 rw[ha] at an wd
 rw[hb] at bn bd
 have dp:(atx a.p (zc47 q z)).derivative=0:=by
  rw[atx,derivative_add,derivative_mul,derivative_of_natDegree_zero (zc47_deg q z),flat,flat]
  ring
 have hn:=left_ne_zero_of_mul (left_ne_zero_of_mul an)
 have pn:=right_ne_zero_of_mul an
 have:=(denom_add a.en hn pn dp).2
 rw[natDegree_mul (mul_ne_zero hn a.gn) (right_ne_zero_of_mul bn),natDegree_mul hn a.gn] at bd
 omega
end
end Duo47
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitPackOfFourthVAB47
