import ProximityPrize.SubmissionLower.ShiftCurve20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 200000
section
namespace geZ
section
lemma t9G(N a b H c x y e U B S lam t:ℚ)
  (hN:0≤N)(hH:0≤H)(hc:0≤c)
  (hmiss:2*c+H≤2*b)
  (hy:0<y)(hxy:x≤2*y)
  (he:0<e)(he':e≤1)(hU:0<U)
  (hB:0≤B)(hlam:lam≤(1-e)*y)(hS:S≤N*lam+B)
  (hR:(U-N*x)^2≤2*H*x*U)
  (hM:(N*y-S)^2≤(2*a*y-B)*U)
  (ht:0<t)(ht':e≤2*t):
  N+c≤(2*(2*t+e)*a+2*e*t^2*b)/(t*e^2):=by
 have h1:e*(2*t+e)*U≤2*x*(t+e)*(H*(t+e)+e*N):=by
  apply le_of_mul_le_mul_right _ hU
  linarith only[sq_nonneg ((t+e)*(U-N*x)-e*U),
   mul_le_mul_of_nonneg_left hR (sq_nonneg (t+e))]
 have h2:e*(2*t+e)*U≤4*y*(t+e)*(H*(t+e)+e*N):=by
  linarith only[h1,mul_le_mul_of_nonneg_right hxy
   (by positivity:0≤(t+e)*(H*(t+e)+e*N))]
 have hD:N*e*y-B≤N*y-S:=by
  linarith only[hS,mul_le_mul_of_nonneg_left hlam hN]
 have htB:0≤t+e-e*t:=by
  linarith only[he,mul_le_mul_of_nonneg_right he' ht.le]
 have h3:4*e^2*t*(t+e)*N*y≤8*(t+e)^2*a*y+e^2*t^2*U:=by
  apply le_of_mul_le_mul_right _ hU
  linarith only[sq_nonneg (2*(t+e)*(N*y-S)-e*t*U),
   mul_le_mul_of_nonneg_left hM (sq_nonneg (t+e)),
   mul_le_mul_of_nonneg_left hD (by positivity:0≤e*t*(t+e)*U),
   mul_nonneg htB (by positivity:0≤(t+e)*B*U)]
 have h4:t*e^2*N≤2*(2*t+e)*a+e*t^2*H:=by
  apply le_of_mul_le_mul_right _ (by positivity:0<(t+e)^2*y)
  linarith only[mul_le_mul_of_nonneg_left h3 (by positivity:0≤2*t+e),
   mul_le_mul_of_nonneg_left h2 (by positivity:0≤e*t^2)]
 rw[le_div_iff₀ (by positivity:0<t*e^2)]
 linarith only[h4,mul_le_mul_of_nonneg_left hmiss (by positivity:0≤e*t^2),
  mul_le_mul_of_nonneg_left ht' (by positivity:0≤t*e*c)]
lemma t9F(a b c e t:ℚ)(ha:0≤a)(hc:0≤c)
  (hcb:c≤b)(he:0<e)(ht:0<t)(ht':e≤2*t):
  c≤(2*(2*t+e)*a+2*e*t^2*b)/(t*e^2):=by
 rw[le_div_iff₀ (by positivity:0<t*e^2)]
 linarith only[mul_le_mul_of_nonneg_left ht' (by positivity:0≤t*e*c),
  mul_le_mul_of_nonneg_left hcb (by positivity:0≤e*t^2),
  (by positivity:0≤(2*t+e)*a)]
end
section
open gfm gfn k8T gfq gfo
open ge0 gfs lqG
open geV lvB lwC gfa
open geY k4t IsLocalRing
open scoped BigOperators Classical Polynomial
noncomputable section
variable{C K:Type*} [Field C][IsAlgClosed C][Field K][Algebra C K]
 [Algebra (k74 C) K][IsScalarTower C (k74 C) K]
 [FiniteDimensional (k74 C) K][Algebra.IsSeparable (k74 C) K]
theorem t9E{S:k6J C K}
  (hnoX:lgd S (Xk C K))(hnoZ:lgd S (zk C K))
  (hnef:∀W:S.toProjModel.gfg,0≤ inter S (gfB S) (Finsupp.single W 1))
  (hAA:inter S (gf0 S) (gf0 S)=0)
  (hBB:inter S (gf1 S) (gf1 S)=0)
  (hAB:0< inter S (gf0 S) (gf1 S))
  (hG_pos:0< inter S (gfB S) (gf1 S))
  (abw:0<ringChar C ∧
   129*(ringChar C:ℤ)*inter S (gf0 S) (gf1 S) <
    500*inter S (gfB S) (gf1 S))
  (S_fin:Finset K)(hne:S_fin.Nonempty)(h0:∀m∈S_fin,m≠0)
  (a b_0:ℕ)
  (hDA:inter S (gfP S S_fin hne) (gf0 S)≤(a:ℤ))
  (hDB:inter S (gfP S S_fin hne) (gf1 S)=(b_0:ℤ))
  (hG_le:inter S (gfB S) (gf1 S)≤2*(b_0:ℤ))
  (lam:ℕ)(heps_pos:1000*lam<129*ringChar C)
  {ι:Type*}(I:Finset ι)(z:ι→ C)(C_i:ι→ S.toProjModel.gfg)
  (hz_inj:Set.InjOn z I)
  (hG:∀i∈I,ge7 S (z i) (C_i i))
  (hpoly:∀i∈I, ∃g:C[X],
   (∃m₀∈S_fin, ∃hm₀:m₀∈(C_i i).1,IsLocalRing.residue (C_i i).1 ⟨m₀,hm₀⟩≠0) ∧
   (∀m∈S_fin, ∃(q:C[X])(hmC:m∈(C_i i).1)(hXC:Xk C K∈(C_i i).1),
    q.natDegree≤lam ∧
    IsLocalRing.residue (C_i i).1 ⟨m,hmC⟩ =
     Polynomial.aeval (IsLocalRing.residue (C_i i).1 ⟨Xk C K,hXC⟩) (g*q)))
  (b c_missing:ℕ)(t:ℚ)(ht:1≤t)
  (hmiss:2*(c_missing:ℤ)+inter S (gfB S) (gf0 S)≤2*(b:ℤ)):
  let ε:ℚ:=1-(1000*(lam:ℚ))/(129*(ringChar C:ℚ))
  ((I.card+c_missing:ℕ):ℚ)≤(2*(2*t+ε)*(a:ℚ)+2*ε*t^2*(b:ℚ))/(t*ε^2):=by
 dsimp only
 let p_q:ℚ:=(ringChar C:ℚ)
 have hp_pos:(0:ℚ)<p_q:=Nat.cast_pos.mpr abw.1
 let ε:ℚ:=1-(1000*(lam:ℚ))/(129*p_q)
 have hε_pos:(0:ℚ)<ε:=by
  dsimp only[ε]
  rw[sub_pos,div_lt_one (by positivity:(0:ℚ)<129*p_q)]
  have hlt:((1000*lam:ℕ):ℚ)<((129*ringChar C:ℕ):ℚ):=Nat.cast_lt.mpr heps_pos
  push_cast at hlt;exact hlt
 have hε_le_one:ε≤1:=by
  dsimp only[ε]
  have hnn:(0:ℚ)≤(1000*(lam:ℚ))/(129*p_q):=by positivity
  linarith
 have ha_nn:(0:ℚ)≤(a:ℚ):=Nat.cast_nonneg a
 have hcm_nn:(0:ℚ)≤(c_missing:ℚ):=Nat.cast_nonneg c_missing
 have hRA_nn:0≤ inter S (gfB S) (gf0 S):=by
  rw[inter_comm]
  conv_rhs=>rw[←Finsupp.sum_single (gfB S)]
  rw[Finsupp.sum,map_sum]
  refine Finset.sum_nonneg fun W _=> ?_
  rw[show Finsupp.single W (gfB S W)=(gfB S W)•Finsupp.single W 1 by
     rw[Finsupp.smul_single,smul_eq_mul,mul_one],
   map_zsmul,smul_eq_mul]
  refine mul_nonneg (lu8 (liP S) W) ?_
  rw[←lgY S];exact lgP S geV.liu W
 have hRA_nn_q:(0:ℚ)≤(inter S (gfB S) (gf0 S):ℚ):=by exact_mod_cast hRA_nn
 have hmiss_q:2*(c_missing:ℚ)+(inter S (gfB S) (gf0 S):ℚ)≤2*(b:ℚ):=by
  exact_mod_cast hmiss
 by_cases hI0:I.card=0
 · push_cast;rw[hI0,Nat.cast_zero,zero_add]
   exact t9F _ _ _ _ _ ha_nn hcm_nn (by linarith) hε_pos
    (by linarith:0<t) (by linarith)
 have hN_pos:(0:ℚ)<(I.card:ℚ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI0)
 let A:=gf0 S
 let B:=gf1 S
 let R:=gfB S
 let D_S:=gfP S S_fin hne
 let d:ℚ:=(inter S A B:ℚ)
 have hd_pos:(0:ℚ)<d:=Int.cast_pos.mpr hAB
 let N:ℚ:=(I.card:ℚ)
 let x:ℚ:=(inter S R B:ℚ)/d
 let y:ℚ:=(b_0:ℚ)/d
 have hx_gt:129*p_q/500<x:=by
  dsimp only[x]
  rw[div_lt_div_iff₀ (by norm_num) hd_pos]
  have hlt:129*p_q*d<500*(inter S R B:ℚ):=by
   dsimp only[p_q,d,A,B,R]
   have hcast:((129*(ringChar C:ℤ)*inter S (gf0 S) (gf1 S):ℤ):ℚ) <
     ((500*inter S (gfB S) (gf1 S):ℤ):ℚ):=Int.cast_lt.mpr abw.2
   push_cast at hcast;exact hcast
  linarith
 have hx_pos:(0:ℚ)<x:=lt_trans (by positivity) hx_gt
 have h2y_ge_x:x≤2*y:=by
  dsimp only[x,y]
  rw[show 2*((b_0:ℚ)/d)=(2*(b_0:ℚ))/d by ring]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hG_le) (le_of_lt hd_pos)
 have hy_gt:129*p_q/1000<y:=by linarith
 have hy_pos:(0:ℚ)<y:=lt_trans (by positivity) hy_gt
 have hlam_lt:(lam:ℚ)≤(1-ε)*y:=by
  have hlam_eq:(lam:ℚ)=(1-ε)*(129*p_q/1000):=by
   dsimp only[ε];field_simp [ne_of_gt hp_pos];ring
  rw[hlam_eq]
  have h1m_nn:0≤1-ε:=by linarith
  nlinarith
 have hℓ_pos:∀i∈I,(1:ℚ)≤(inter S R (Finsupp.single (C_i i) 1):ℚ):=fun i hi=>by
  have hpos:(1:ℤ)≤ inter S R (Finsupp.single (C_i i) 1):=
   lvj hnoX hnoZ hAA hBB (gfs.lja S hnoX)
    hnef hG_pos (hG i hi)
  exact_mod_cast hpos
 let U:ℚ:= ∑i∈I,(inter S R (Finsupp.single (C_i i) 1):ℚ)
 have hU_ge_N:N≤U:=by
  calc N= ∑_∈I,(1:ℚ):=by simp[N]
   _≤U:=Finset.sum_le_sum hℓ_pos
 have hU_pos:(0:ℚ)<U:=lt_of_lt_of_le hN_pos hU_ge_N
 have hU_ne0:U≠0:=ne_of_gt hU_pos
 obtain⟨B_0_nat,hB0_le_DS2,hsum_DS_le⟩:=
  lxn hnoX hnoZ S_fin hne h0 I z C_i hz_inj hG lam hpoly
 let B0:ℚ:=(B_0_nat:ℚ)
 have hB0_nn:(0:ℚ)≤B0:=Nat.cast_nonneg B_0_nat
 have hB0_le_DS2_q:B0≤(inter S D_S D_S:ℚ):=by
  dsimp only[B0,D_S];exact_mod_cast hB0_le_DS2
 have hDA_q:(inter S D_S A:ℚ)≤(a:ℚ):=by exact_mod_cast hDA
 have hDS2_le_2ay:(inter S D_S D_S:ℚ)≤2*(a:ℚ)*y:=by
  have h:=lqG.lqN S A B D_S hAA hBB hAB
  rw[hDB] at h
  dsimp only[y,d]
  have h2:2*(inter S D_S A:ℚ)*((b_0:ℚ)/(inter S A B:ℚ)) ≤
    2*(a:ℚ)*((b_0:ℚ)/(inter S A B:ℚ)):=
   mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (Nat.cast_nonneg b_0) (le_of_lt hd_pos))
  have hcast:(inter S D_S D_S:ℚ)≤2*(inter S D_S A:ℚ)*((b_0:ℚ)/(inter S A B:ℚ)):=by
   push_cast at h ⊢;rw[←mul_div_assoc];exact h
  exact le_trans hcast h2
 have hB0_le_2ay:B0≤2*(a:ℚ)*y:=le_trans hB0_le_DS2_q hDS2_le_2ay
 have hRR_nn:(0:ℚ)≤(inter S R R:ℚ):=by
  have h:=(lxa hnef).1
  exact_mod_cast h
 have hHodge1:(U-N*x)^2≤2*(inter S R A:ℚ)*x*U:=by
  let w1:ℚ:=(U-N*x)/U
  have hH:=lw9 hnoX hnoZ hAA hBB hAB R I z C_i hz_inj hG (fun _=>w1)
  have hsum1: ∑i∈I,w1*((inter S R (Finsupp.single (C_i i) 1):ℚ)-x)=w1*(U-N*x):=by
   rw[←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  have hsum2: ∑i∈I,w1^2*(inter S R (Finsupp.single (C_i i) 1):ℚ)=w1^2*U:=by
   rw[←Finset.mul_sum]
  change (inter S R R:ℚ)-2*(inter S R A:ℚ)*x +
    2 * ∑i∈I,w1*((inter S R (Finsupp.single (C_i i) 1):ℚ)-x) -
    ∑i∈I,w1^2*(inter S R (Finsupp.single (C_i i) 1):ℚ)≤0 at hH
  rw[hsum1,hsum2] at hH
  have hcomb:2*(w1*(U-N*x))-w1^2*U=(U-N*x)^2/U:=by
   dsimp only[w1];field_simp [hU_ne0];ring
  have hdiv_le:(U-N*x)^2/U≤2*(inter S R A:ℚ)*x:=by linarith
  rwa[div_le_iff₀ hU_pos] at hdiv_le
 let S_DC:ℚ:= ∑i∈I,(inter S D_S (Finsupp.single (C_i i) 1):ℚ)
 have hHodge2:(N*y-S_DC)^2≤(2*(a:ℚ)*y-B0)*U:=by
  let w2:ℚ:=(S_DC-N*y)/U
  have hH:=lw9 hnoX hnoZ hAA hBB hAB D_S I z C_i hz_inj hG (fun _=>w2)
  have hDB_q:(inter S D_S B:ℚ)/d=y:=by rw[hDB];rfl
  have hsum1: ∑i∈I,w2*((inter S D_S (Finsupp.single (C_i i) 1):ℚ)-y)=w2*(S_DC-N*y):=by
   rw[←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  have hsum2: ∑i∈I,w2^2*(inter S R (Finsupp.single (C_i i) 1):ℚ)=w2^2*U:=by
   rw[←Finset.mul_sum]
  change (inter S D_S D_S:ℚ)-2*(inter S D_S A:ℚ)*((inter S D_S B:ℚ)/d) +
    2 * ∑i∈I,w2*((inter S D_S (Finsupp.single (C_i i) 1):ℚ)-(inter S D_S B:ℚ)/d) -
    ∑i∈I,w2^2*(inter S R (Finsupp.single (C_i i) 1):ℚ)≤0 at hH
  rw[hDB_q,hsum1,hsum2] at hH
  have hcomb:2*(w2*(S_DC-N*y))-w2^2*U=(N*y-S_DC)^2/U:=by
   dsimp only[w2];field_simp [hU_ne0];ring
  have h2DA_le:2*(inter S D_S A:ℚ)*y≤2*(a:ℚ)*y:=
   mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hy_pos)
  have hdiv_le:(N*y-S_DC)^2/U≤2*(a:ℚ)*y-B0:=by linarith
  rwa[div_le_iff₀ hU_pos] at hdiv_le
 have hS_DC_le:S_DC≤N*(lam:ℚ)+B0:=by
  dsimp only[S_DC,N,B0,D_S]
  have hcast:((∑i∈I,inter S (gfP S S_fin hne) (Finsupp.single (C_i i) 1):ℤ):ℚ) ≤
    (((I.card:ℤ)*(lam:ℤ)+(B_0_nat:ℤ):ℤ):ℚ):=Int.cast_le.mpr hsum_DS_le
  push_cast at hcast;exact hcast
 push_cast
 exact t9G N (a:ℚ) (b:ℚ) (inter S R A:ℚ)
  (c_missing:ℚ) x y ε U B0 S_DC (lam:ℚ) t hN_pos.le hRA_nn_q hcm_nn hmiss_q
  hy_pos h2y_ge_x hε_pos hε_le_one hU_pos hB0_nn hlam_lt hS_DC_le
  hHodge1 hHodge2 (by linarith) (by linarith)
section UnifiedCoreMode1
theorem gfv{S:k6J C K}
  (hnoX:lgd S (Xk C K))(hnoZ:lgd S (zk C K))
  (htame:ringChar C=0∨Module.finrank (k74 C) K<ringChar C)
  (hnef:∀W:S.toProjModel.gfg,0≤ inter S (gfB S) (Finsupp.single W 1))
  (hAA:inter S (gf0 S) (gf0 S)=0)
  (hBB:inter S (gf1 S) (gf1 S)=0)
  (hAB:0< inter S (gf0 S) (gf1 S))
  (hG_pos:0< inter S (gfB S) (gf1 S))
  (hp_pos:0<ringChar C)
  (S_fin:Finset K)(hne:S_fin.Nonempty)(h0:∀m∈S_fin,m≠0)
  (a b_0:ℕ)
  (hDA:inter S (gfP S S_fin hne) (gf0 S)≤(a:ℤ))
  (hDB:inter S (gfP S S_fin hne) (gf1 S)=(b_0:ℤ))
  (hG_le:inter S (gfB S) (gf1 S)≤2*(b_0:ℤ))
  (lam:ℕ)(heps_pos:1000*lam<129*ringChar C)
  {ι:Type*}(I:Finset ι)(z:ι→ C)(C_i:ι→ S.toProjModel.gfg)
  (hz_inj:Set.InjOn z I)
  (hG:∀i∈I,ge7 S (z i) (C_i i))
  (hpoly:∀i∈I, ∃g:C[X],
   (∃m₀∈S_fin, ∃hm₀:m₀∈(C_i i).1,IsLocalRing.residue (C_i i).1 ⟨m₀,hm₀⟩≠0) ∧
   (∀m∈S_fin, ∃(q:C[X])(hmC:m∈(C_i i).1)(hXC:Xk C K∈(C_i i).1),
    q.natDegree≤lam ∧
    IsLocalRing.residue (C_i i).1 ⟨m,hmC⟩ =
     Polynomial.aeval (IsLocalRing.residue (C_i i).1 ⟨Xk C K,hXC⟩) (g*q)))
  (b c_missing:ℕ)(t:ℚ)(ht:1≤t)
  (hmiss:2*(c_missing:ℤ)+inter S (gfB S) (gf0 S)≤2*(b:ℤ)):
  let ε:ℚ:=1-(1000*(lam:ℚ))/(129*(ringChar C:ℚ))
  ((I.card+c_missing:ℕ):ℚ)≤ max ((89/10:ℚ)*(b:ℚ)) ((2*(2*t+ε)*(a:ℚ)+2*ε*t^2*(b:ℚ))/(t*ε^2)):=by
 dsimp only
 have ha_nn:(0:ℚ)≤(a:ℚ):=Nat.cast_nonneg a
 by_cases hsmall:500*inter S (gfB S) (gf1 S) ≤
   129*(ringChar C:ℤ)*inter S (gf0 S) (gf1 S)
 · have h1:=lxd hnoX hnoZ htame hnef hAA hBB hAB hG_pos
    (Or.inr (by linarith only[hsmall,hG_pos])) I z C_i hz_inj hG b c_missing hmiss
   exact le_trans h1 (le_max_left _ _)
 · push Not at hsmall
   have h2:=t9E hnoX hnoZ hnef hAA hBB hAB hG_pos
    ⟨hp_pos,hsmall⟩ S_fin hne h0 a b_0 hDA hDB hG_le lam heps_pos I z C_i hz_inj hG
    hpoly b c_missing t ht hmiss
   exact le_trans h2 (le_max_right _ _)
end UnifiedCoreMode1
end
end
end geZ
end
section
/-! Compare the one-dimensional mixed degree with the rank loss parameter.
No identification of mixed degrees with pole divisors is required. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Submodule MvPolynomial Geo Geo.Flow
open baw baw.baA abk.Geometry
open scoped Classical Pointwise
variable{J:Ideal R}{G:R}{E:Type} [Field E][Algebra Ω E]{f:R →ₐ[Ω] E}
local notation "u" => (MvPolynomial.X 0 : R)
local notation "v" => (MvPolynomial.X 1 : R)
local notation "s₀" => (MvPolynomial.X 3 : R)
theorem uav(f:R →ₐ[Ω] E):
  (frame 1 1).map f.toLinearMap≤a6V Ω (f u) (f v) 1 1:=by
 rw[frame,ba8,restrictSupport_eq_span,Submodule.map_span]
 apply span_le.mpr
 rintro _ ⟨_,⟨m,hm,rfl⟩,rfl⟩
 have h₀:m 0+m 1+m 2≤1:=hm.1
 have h₁:m 1+2*m 2≤1:=hm.2.1
 change f (monomial m 1)∈a6V Ω (f u) (f v) 1 1
 rw[t9k m hm,show m 2=0 by omega,
  pow_zero,mul_one,map_mul,map_pow,map_pow]
 exact t7g (by omega) (by omega)
theorem uat(f:R →ₐ[Ω] E):
  gdh.map f.toLinearMap≤a6V Ω (f u) (f v) 1 0:=by
 rw[gdh,j4Q,Submodule.map_span]
 apply span_le.mpr
 rintro _ ⟨p,hp,rfl⟩
 rw[AlgHom.toLinearMap_apply]
 rcases hp with rfl|hp
 · rw[map_one]
   exact t7i
 rw[Set.mem_singleton_iff] at hp
 rw[hp]
 simpa using t7g (k:=Ω) (x:=f u) (y:=f v) (l:=1) (w:=0)
  (i:=1) (j:=0) le_rfl le_rfl
theorem uax(f:R →ₐ[Ω] E):
  (frame 1 1*gdh^2).map f.toLinearMap≤a6V Ω (f u) (f v) 3 1:=by
 rw[Submodule.map_mul,sq,Submodule.map_mul]
 have hh:gdh.map f.toLinearMap*gdh.map f.toLinearMap≤a6V Ω (f u) (f v) 2 0:=
  (mul_le.mpr fun _ h _ h'=>mul_mem_mul (uat f h) (uat f h')).trans
   (t7h (k:=Ω) (x:=f u) (y:=f v) (l:=1) (w:=0) (p:=1) (q:=0))
 exact(mul_le.mpr fun _ h _ h'=>mul_mem_mul (uav f h) (hh h')).trans
  (t7h (k:=Ω) (x:=f u) (y:=f v) (l:=1) (w:=1) (p:=2) (q:=0))
theorem uaw(h₂:f (MvPolynomial.X 2)=0)(h₄:f geN=0)(p:R):
  f p∈Algebra.adjoin (IntermediateField.adjoin Ω ({f u,f v}:Set E)) ({f s₀}:Set E):=by
 let M:=IntermediateField.adjoin Ω ({f u,f v}:Set E)
 let A:=Algebra.adjoin M ({f s₀}:Set E)
 have h₀:f u∈M:=IntermediateField.subset_adjoin Ω _ (by simp)
 have h₁:f v∈M:=IntermediateField.subset_adjoin Ω _ (by simp)
 have h₃:f s₀∈A:=Algebra.subset_adjoin (Set.mem_singleton _)
 have hi (i:Fin 5):fCz f i∈A.restrictScalars Ω:=by
  unfold fCz
  fin_cases i
  · exact A.algebraMap_mem ⟨_,h₀⟩
  · exact A.algebraMap_mem ⟨_,h₁⟩
  · simp[h₂]
  · exact h₃
  rw[geN,map_sub,map_pow,sub_eq_zero] at h₄
  exact h₄ ▸ A.pow_mem h₃ _
 change f p∈A.restrictScalars Ω
 induction p using MvPolynomial.induction_on with
 | C c=>
  rw[show MvPolynomial.C c=algebraMap Ω R c from rfl,f.commutes]
  exact(A.restrictScalars Ω).algebraMap_mem _
 | add r t hr ht=>rw[map_add];exact(A.restrictScalars Ω).add_mem hr ht
 | mul_X r i hr=>rw[map_mul];exact(A.restrictScalars Ω).mul_mem hr (hi i)
theorem dNU(hp:J.IsPrime)(hd:dim J≤1)
  (hf:∀p,p∈J↔f p=0)(hx:gdy J 0)
  (h₂:MvPolynomial.X 2∈J)(h₄:geN∈J)
  (hg:G≠0)(hg₂:degreeOf 2 G=0)(hg₃:degreeOf 3 G=0)
  (hg₄:degreeOf 4 G=0)(he:f G=0):
  mixed J [frame 1 1]+2*mixed J [gdh] ≤
   ((dQP G*extent Ω (fCz f):ℕ):ℚ):=by
 let W:=frame 1 1*gdh^2
 have hw:amg W:=(gdo ..).mul (gdi.pow _)
 let D:=standard (Fin 5) Ω
 obtain⟨j,hj⟩:=Height.uau hw hd
 have ha:amg (D^j):=(ptD ..).pow _
 have h₀:aeval (fCz f) G=0:=by rw[t7q,he]
 obtain⟨c,hc⟩:=t9K hg hg₂ hg₃ hg₄ h₀ (t7t hp hd hf hx)
  ((Module.Finite.iff_fg.mp ha.2).map f.toLinearMap)
  (by rintro _ ⟨p,_,rfl⟩;exact uaw ((hf _).mp h₂) ((hf _).mp h₄) p)
  (uax f)
 let a:=dQP G*extent Ω (fCz f)
 have hm (m:ℕ):baA.col J (D^j*W^m)≤(a:ℤ)*m+c:=by
  have:=(ha.mul (hw.pow m)).2
  rw[Height.col_map hf,Submodule.map_mul,Submodule.map_pow W]
  exact_mod_cast hc m
 have hs (m:ℕ) (_:0≤m):
   (a:ℤ)*↑(m+1:ℕ)+c-((a:ℤ)*m+c)=a:=by push_cast;ring
 have h:=Height.slope_mono (hj j le_rfl)
  (G:=fun m:ℕ=>(a:ℤ)*m+c) hs hm
 have ho:mixed J [W]≤(a:ℚ):=by
  unfold mixed
  exact_mod_cast h
 rw[show W=frame 1 1*gdh^2 from rfl,
  ptm (l:=[]) (by simp[hEW]) hd (gdo ..) (gdi.pow 2),
  hJv (l:=[]) (by simp[hEW]) hd gdi] at ho
 simpa only[Nat.cast_ofNat] using ho
end ahk.Shift
end
end
section
/-! Rank bound in the geometric and physical interfaces of the 71.20 proof. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Submodule MvPolynomial Geo Geo.Flow
open baw baw.baA abk.Geometry
open dRo.dTh (bdH gdz)
open a6I.aae
open a6C (L)
open scoped Classical Pointwise
variable{C J:Ideal R}{H:R}{E:Type} [Field E][Algebra Ω E]
  {f:R →ₐ[Ω] E}{l w d n:ℕ}
theorem t9o(b:Branch C H):width H=bbh H:=by
 unfold width bbh wt
 apply Finset.sup_congr rfl
 intro m hm
 have h₂:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp b.free.le m hm)
 change m 0+m 1=m 0+m 1+m 2
 rw[h₂,add_zero]
theorem gdB(b:Branch C H)(h:gc9 C):0<bbf H:=by
 by_contra! ha
 have h₃:degreeOf 3 H=0:=Nat.eq_zero_of_le_zero ha
 have hπ:Function.Injective svR:=by intro i j;fin_cases i<;>fin_cases j<;>decide
 have hs: ↑H.vars⊆Set.range svR:=by
  intro i hi
  have hh:=mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i
  · exact⟨0,rfl⟩
  · exact⟨1,rfl⟩
  · exact(hh b.free).elim
  · exact(hh h₃).elim
  exact(hh b.omitted).elim
 obtain⟨p,hp⟩:=exists_rename_eq_of_vars_subset_range _ _ hπ hs
 have hu:p∈C.comap (rename svR:MvPolynomial (Fin 2) Ω →ₐ[Ω] R):=by
  rw[Ideal.mem_comap,hp]
  exact b.mem
 rw[show C.comap (rename svR:MvPolynomial (Fin 2) Ω →ₐ[Ω] R)=⊥ from h,
  Ideal.mem_bot] at hu
 apply b.prime.ne_zero
 rw[←hp,hu,map_zero]
theorem t9n[C.IsPrime](b:Branch C H):
  aeval (fCz (bb3 C)) H=0∧law H (fCz (bb3 C)):=by
 constructor
 · rw[t7q,←RingHom.mem_ker,bb6]
   exact b.mem
 intro Q h₂ h₄ he
 rw[t7q,←RingHom.mem_ker,bb6] at he
 exact(b.test _ h₂ h₄).mp he
def t8U(l w x y t d:ℕ):ℕ:=
 ∑i∈Finset.range (w+1),ajE l w (x+2*y) t d i
theorem t9p{x y t d':ℕ}(hd:d≤d'):
  t8U l w x y t d'≤t8U l w x y t d:=by
 exact Finset.sum_le_sum fun _ _=>Nat.sub_le_sub_left (Nat.add_le_add_right hd _) _
theorem t9r(b:Branch C H)(hC:C.IsPrime)
  (hc:gc9 C)(hy:0<bbi H)
  (hp:J.IsPrime)(hd:dim J≤1)(hh:H∈J)
  (h₂:MvPolynomial.X 2∈J)(h₄:geN∈J)
  (hf:∀p,p∈J↔f p=0)(hx:gdy J 0)(hs:gdy J 3)
  (hD:(d:ℚ)≤mixed J [frame 1 1]+2*mixed J [gdh])(hw:w≤l):
  (w+1)*(2*l+2-w)*bbf H≤2*(
   finrank Ω (ag9 Ω (fCz f 0) (fCz f 1) (fCz f 3) l w 0 (bbf H)) +
   t8U l w (bbh H) (bbi H) (bbf H) d):=by
 obtain⟨G,hg,hg₂,hg₃,hg₄,he,hp',hb⟩:=t7s hp hd hf hx
 have hle:=hD.trans (dNU hp hd hf hx h₂ h₄ hg hg₂ hg₃ hg₄ he)
 have hle':d≤dQP G*extent Ω (fCz f):=by exact_mod_cast hle
 letI:C.IsPrime:=hC
 obtain⟨hA,hB⟩:=t9n b
 have h₀:0<dQP H:=by unfold dQP;unfold bbi at hy;omega
 have h₁:aeval (fCz f) H=0:=by rw[t7q];exact(hf _).mp hh
 have h:=aJ8 b.free b.omitted hg₂ hg₄ h₀ hb (gdB b hc)
  (gdC hf hs) hA h₁ hB hp' hw
 rw[←t9o b]
 exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (t9p hle') _))
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E]
  [Algebra dVZ E][IsScalarTower dVZ Ω E][Algebra gdz E]
  [IsScalarTower dVZ gdz E]{c:Ω}{Q:Finset bdH}
theorem t8W(b:Branch C H)(hC:C.IsPrime)(hc:gc9 C)
  (hy:0<bbi H)(hle:C≤J)
  (hp:J.IsPrime)(hd:dim J=1)(h₄:geN∈J)
  (hf:Fibre (apx true J) f)(hx:gdy J 0)(hs:gdy J 3)
  (hD:(d:ℚ)≤mixed (apx true J) [frame 1 1]+2*mixed (apx true J) [gdh])
  (hw:w≤l)(hw':1≤w)(hseed:avW.seed E=Parameter.src E c)
  (hZ:Witness (avW.curve (jet f (pick (gdD true l w)))) n)
  (hQ:(aj0.jet (gdD true l w) (show 1≤l from hw'.trans hw)).gdG Q):
  (w+1)*(2*l+2-w)*bbf H≤2*(
   finrank (RatFunc L) (span (RatFunc L) (raw (RatFunc L) (sections hZ Q) (bbf H-1))) +
   t8U l w (bbh H) (bbi H) (bbf H) d):=by
 have h':H∈apx true J:=by
  rw[apx,Ideal.mem_comap,t9q b.free]
  exact hle b.mem
 have h₂:MvPolynomial.X 2∈apx true J:=by
  rw[apx,Ideal.mem_comap,mask,aeval_X]
  exact J.zero_mem
 have hx':gdy (apx true J) 0:=by
  intro a ha
  rw[apx,Ideal.mem_comap,mask,map_sub,aeval_X,aeval_C] at ha
  exact hx a ha
 have h₀:=t9r b hC hc hy (hp.comap (mask true))
  (gdT hp hd hs true).le h' h₂ (rQw h₄ true) hf.acv hx'
  (gdV hs true) hD hw
 have hseed':avW.seed E=fCz f 3+algebraMap Ω E c:=by
  rw[hseed,Parameter.src_eq,fCz,hf.seed]
 have h₂':=t8J hZ _ hQ
  (t8G (l:=l) (w:=w) _ le_rfl le_rfl le_rfl) hseed' (bbf H)
 have e₀:jet f (pick (gdD true l w)) 0=fCz f 0:=rfl
 have e₁:jet f (pick (gdD true l w)) 1=fCz f 1:=by
  simp[jet,pick,gdD,hw',fCz]
 rw[e₀,e₁] at h₂'
 exact h₀.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right h₂' _))
end ahk.Shift
end
end
section
/-! A bound on the actual generic degree over RatZ from Ready.direct.
The curve is already projected before its window is recorded. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Submodule MvPolynomial baw.baA abk.Geometry
open ahk.Geo ahk.Descent ahk.avW
open dRo.dTh (bdH Poly3Z gdz toPoly3Z)
open bd8.dTf (dTg ghQ ghX)
open a6I.aae
open a6C (L)
open ge0 gfh
open scoped Classical Pointwise
variable{E:Type} [Field E][Algebra Ω E][Algebra dVZ E][IsScalarTower dVZ Ω E]
  [Algebra gdz E][IsScalarTower dVZ gdz E]
  {y:Fin 3→E}{n:ℕ}{F:Set (Fin 3 →₀ ℕ)}
theorem t7F(h:dcu Ω y F){V:Submodule dVZ bdH}(hv:V.FG)
  (q:ℕ):gjw Ω (t7w y V*Descent.seg dVZ (avW.seed E) q):=by
 let U:=span dVZ (Set.range fun i:Fin q=>(MvPolynomial.X 3:bdH)^i.val)
 have h₀:=h.direct (V*U) (hv.mul (fg_span (Set.finite_range _)))
 rw[Submodule.map_mul] at h₀
 have he:U.map (aeval (coords y)).toLinearMap =
   Descent.seg dVZ (avW.seed E) q:=by
  unfold U
  rw[Submodule.map_span,←Set.range_comp,Descent.seg]
  simp only[Function.comp_def,AlgHom.toLinearMap_apply,map_pow,aeval_X];rfl
 rw[he] at h₀
 exact h₀
theorem t7E(h:dcu Ω y F):
  ∃b:Fin (finrank gdz (t7v y))→E,
   LinearIndependent gdz b∧ ∀i,b i∈t7w y (aEe F):=by
 let A:=(curve y).map toPoly3Z
 let v:(Fin 3 →₀ ℕ)→t7v y:=fun m=>Ideal.Quotient.mk A (monomial m (1:gdz))
 have hs:span gdz (v '' F)= ⊤ := h.gd1
 letI:Module.Finite gdz (t7v y):=h.core.myK
 have ht:=exists_fun_fin_finrank_span_eq gdz (v '' F)
 rw[hs,finrank_top] at ht
 obtain⟨b,hb,_,hi⟩:=ht
 refine⟨avW.inclusion y ∘ b,hi.map' (avW.inclusion y).toLinearMap
  (LinearMap.ker_eq_bot.mpr (inclusion_injective y)),?_⟩
 intro i
 obtain⟨m,hm,he⟩:=hb i
 rw[Function.comp_apply,←he,t7D]
 change aeval y (monomial m (1:gdz))∈_
 rw[t7x]
 exact subset_span ⟨m,hm,rfl⟩
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
  {J:Ideal R}{f:R →ₐ[Ω] E}{c:Ω}
theorem t7C(h:dcu Ω y F)(hz:0∈F)(hF:F.Finite)
  (hs:avW.seed E=Parameter.src E c):
  finrank gdz (t7v y)≤finrank (Generic 1) E:=by
 have hv:=Module.Finite.iff_fg.mp (t7G hz hF).2
 have hrec:(t7w y (aEe F)).FG:=hv.map _
 have hf:Fractions Ω (Generic 1) (avW.seed E):=hs.symm ▸ Parameter.kuE c
 let e:=Module.finBasis (Generic 1) E
 have hs':∀x∈t7w y (aEe F),x∈span (Generic 1) (Set.range e):=by
  rw[e.span_eq]
  exact fun _ _=>mem_top
 obtain⟨q,hq,W,hW,hr,hsub⟩:=anE hrec hf hs'
 obtain⟨b,hb,hm⟩:=t7E h
 have hfree:Free dVZ (avW.seed E) (t7w y (aEe F)) (finrank gdz (t7v y)):=
  t7A (t7B (k:=dVZ) (D:=gdz)) hb hm
 obtain⟨v,hi,hv'⟩:=hfree q
 have hi':=(t7F h hv q).linear hi hv'
 have hle:span Ω (Set.range v)≤W:=
  span_le.mpr fun _ ⟨i,hi⟩=>hi ▸ hsub _ (hv' i)
 letI:=Module.Finite.iff_fg.mpr hW
 have hh:=(finrank_mono hle).trans_lt hr
 rw[finrank_span_eq_card hi',Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
 exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_right hh (Nat.zero_le q))
theorem t7y(h:dcu Ω y F)(hz:0∈F)(hF:F.Finite)
  (hs:avW.seed E=Parameter.src E c)(hf:Fibre J f)(hC:Witness (curve y) n):
  (finrank (RatFunc (RatFunc L)) (m6a hC):ℚ)≤gdJ J:=by
 change (finrank (RatFunc (RatFunc L)) (ge4 L (ge1 (curve y) hC)):ℚ)≤gdJ J
 rw[ge4.finrank_eq,ge1.gfH,hf.degree]
 exact Nat.cast_le.mpr (t7C h hz hF hs)
theorem t7z{s:dTg}(h:dcu Ω y (Slice s))
  (hs:avW.seed E=Parameter.src E c)(hf:Fibre J f)(hC:Witness (curve y) n):
  (finrank (RatFunc (RatFunc L)) (m6a hC):ℚ)≤gdJ J:=
 t7y h (ghX ..) (ghQ ..) hs hf hC
end ahk.Shift
end
end
section
/-! Nonnegative gain on the actual moving sections. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Submodule Descent avW
open dRo.dTh (bdH gdz)
open a6I.aae
open a6C (L)
open ge0 gfh
open scoped Classical Pointwise
theorem t7V{F K:Type*} [Field F][Field K][Algebra F K]
  [Algebra (RatFunc F) K][IsScalarTower F (RatFunc F) K]
  [Algebra (Polynomial F) K][IsScalarTower (Polynomial F) (RatFunc F) K]
  [Module.Finite (RatFunc F) K]{ι:Type*} [Finite ι](s:ι→K)
  (h:span (RatFunc F) (Set.range s)= ⊤)(n:ℕ):
  finrank (RatFunc F) K*(n+1)≤finrank F (span F (raw F s n)):=by
 have hv:=exists_fun_fin_finrank_span_eq (RatFunc F) (Set.range s)
 rw[h,finrank_top] at hv
 obtain⟨b,hb,_,hi⟩:=hv
 have hm (i):b i∈span F (Set.range s):=subset_span (hb i)
 have hfree:=t7A (t7B (k:=F) (D:=RatFunc F)) hi hm
 obtain⟨v,hv,hw⟩:=hfree (n+1)
 letI:=t7U (D:=F) s n
 have h₀:span F (Set.range v)≤ span F (raw F s n):=by
  suffices hb:span F (Set.range s)*Descent.seg F
     (algebraMap (RatFunc F) K (algebraMap (Polynomial F) (RatFunc F) Polynomial.X)) (n+1)
     ≤ span F (raw F s n) from
   span_le.mpr fun _ ⟨i,h⟩=>h ▸ hb (hw i)
  rw[Descent.seg,span_mul_span]
  apply span_mono
  rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  refine⟨(i,j),?_⟩
  simp only[map_pow,←IsScalarTower.algebraMap_apply (Polynomial F) (RatFunc F) K,mul_comm]
 have he:=finrank_mono h₀
 rw[finrank_span_eq_card hv,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at he
 exact he
variable{E:Type} [Field E][Algebra gdz E]{y:Fin 3→E}
  {n:ℕ}{Q:Finset bdH}{W:aj0}
def aaK(hc:Witness (curve y) n)(Q:Finset bdH)(t:ℕ):ℚ:=
 (finrank (RatFunc L) (span (RatFunc L) (raw (RatFunc L) (sections hc Q) (t-1))):ℚ)
  - finrank (RatFunc (RatFunc L)) (m6a hc)*(t:ℚ)
theorem t7W(hc:Witness (curve y) n)(hs:gdA (curve y) W.front)
  (hg:W.gdG Q):
  span (RatFunc (RatFunc L)) (Set.range (sections hc Q))= ⊤ := by
 rw[eq_top_iff,←r6c W hs hc hg]
 apply span_mono
 intro x hx
 obtain⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
 exact⟨⟨a,ha⟩,rfl⟩
theorem aN1(hc:Witness (curve y) n)(hs:gdA (curve y) W.front)
  (hg:W.gdG Q)(t:ℕ):0≤aaK hc Q t:=by
 have h:=(Nat.mul_le_mul_left _ (show t≤t-1+1 by omega)).trans
  (t7V (sections hc Q) (t7W hc hs hg) (t-1))
 unfold aaK
 exact sub_nonneg.mpr (by exact_mod_cast h)
end ahk.Shift
end
end
section
/-! Uniform rational rates for all stated 1097..5588 windows.
The two tests are respectively at full gain and zero gain. -/
noncomputable section
namespace ahk.Shift
open Geo (gdD)
open dRo.dTh (bb9)
open bd8.bd9 (gf4 gg5 gg3)
theorem t8x(a b e:ℚ)(hb:0≤b)(hd:b≤a)(he:971/1000≤e):
  max (89/10*b) ((2*(2*(107/100)+e)*a+2*e*(107/100)^2*b)/((107/100)*e^2)) ≤
   89/10*max b (941/1000*a-248/1000*(a-b)):=by
 have he':0<e:=by linarith
 have h₁:2*(2*(107/100)+e)≤(89/10)*(693/1000)*(107/100)*e^2:=by
  linarith only[he,sq_nonneg (e-971/1000)]
 have h₂:2*(2*(107/100)+e)+2*e*(107/100)^2≤(89/10)*(941/1000)*(107/100)*e^2:=by
  linarith only[he,sq_nonneg (e-971/1000)]
 refine max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) ?_
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
 rw[div_le_iff₀ (by positivity:0<(107/100:ℚ)*e^2)]
 linarith only[mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hd),
  mul_le_mul_of_nonneg_right h₂ hb]
def t5J(h l w:ℕ):Prop:=
 1000000*((9832+h)*l+57037*w+768727)≤29*129*bb9
theorem gg4{l w h:ℕ}(hw:w≤l)(hh:h≤5588):
  gf4 178276 (131071+h) (gdD true l w)≤(9832+h)*l+57037*w+768727:=by
 apply gg5.trans
 simp only[gdD,ite_true,tsub_zero,Nat.min_zero,mul_zero,add_zero]
 rw[show 131071+h-121239=9832+h by omega,
   show 131071+h+178276-2*121239=66869+h by omega]
 have h':(9832+h)*(l-w)+(66869+h)*w=(9832+h)*l+57037*w:=by
  rw[Nat.mul_sub_left_distrib]
  have hh':=Nat.mul_le_mul_left (9832+h) hw
  have he:(66869+h)*w=(9832+h)*w+57037*w:=by ring
  omega
 have hs:=gg3 (l-w)
 omega
theorem t5J.raw{h l w:ℕ}(p:t5J h l w)(hw:w≤l)(hh:h≤5588):
  1000000*gf4 178276 (131071+h) (gdD true l w)≤29*129*bb9:=
 (Nat.mul_le_mul_left _ (gg4 hw hh)).trans p
theorem t8y{l:ℕ}(h:1000000*l≤29*129*bb9):
  971/1000≤1-(1000*(l:ℚ))/(129*(bb9:ℚ)):=by
 have h₀:(1000000:ℚ)*l≤29*129*bb9:=by exact_mod_cast h
 norm_num[bb9] at h₀ ⊢
 linarith only[h₀]
end ahk.Shift
end
end
section
/-! The rank excess above d(n+1) of a spanning family and its first n shifts
never decreases. This version uses only linear algebra over the constant field. -/
namespace ge3.lx4
open scoped BigOperators Classical Polynomial
open ge2
noncomputable section
lemma t91(h:ℕ→ℕ)(d:ℕ)
  (hconc:∀n:ℕ,h (n+2)+h n≤h (n+1)+h (n+1))
  (hlow:∀n:ℕ,d*(n+1)≤h n):
  ∀k n:ℕ,k≤n→h k+d*(n+1)≤h n+d*(k+1):=by
 have hstep:∀k:ℕ,h k+d≤h (k+1):=by
  intro k
  by_contra! hbad
  have hlate:∀j:ℕ,h (k+j+1)+1≤h (k+j)+d:=by
   intro j
   induction j with
   | zero=>simp only[Nat.add_zero];omega
   | succ j ih=>
    have h':=hconc (k+j)
    rw[←Nat.add_assoc k j 1]
    change h (k+j+2)+1≤h (k+j+1)+d
    omega
  have hh:∀j:ℕ,h (k+j)+j≤h k+d*j:=by
   intro j
   induction j with
   | zero=>simp
   | succ j ih=>
    rw[Nat.mul_succ, ←Nat.add_assoc k j 1]
    have h':=hlate j
    omega
  specialize hh (h k+1)
  have h':=hlow (k+(h k+1))
  rw[Nat.mul_add,Nat.mul_add d k] at h'
  omega
 intro k n hkn
 induction n,hkn using Nat.le_induction with
 | base=>exact le_rfl
 | succ n _ ih=>
  have h':=hstep n
  rw[Nat.mul_succ d (n+1)]
  omega
variable(F K:Type*)[Field F][Field K][Algebra F K]
 [Algebra (RatFunc F) K][IsScalarTower F (RatFunc F) K]
 [Algebra F[X] K][IsScalarTower F[X] (RatFunc F) K]
 [IsScalarTower F F[X] K]
variable{ι:Type*}
def uaf(s:ι→K)(n:ℕ):ι×Fin (n+1)→K:=
 fun p=>algebraMap F[X] K (Polynomial.X^(p.2:ℕ))*s p.1
def t8v(s:ι→K)(n:ℕ):Submodule F K:=
 Submodule.span F (Set.range (uaf F K s n))
instance finite_shiftSpace [Finite ι] (s:ι→K) (n:ℕ):
  FiniteDimensional F (t8v F K s n):=
 Module.Finite.span_of_finite F (Set.finite_range _)
def uad:K →ₗ[F] K:=
 Algebra.lmul F K (algebraMap F[X] K Polynomial.X)
lemma uae:Function.Injective (uad F K):=by
 have hx:algebraMap F[X] K Polynomial.X≠0:=by
  rw[IsScalarTower.algebraMap_apply F[X] (RatFunc F) K]
  exact(map_ne_zero_iff _ (algebraMap (RatFunc F) K).injective).mpr RatFunc.X_ne_zero
 exact fun _ _ h=>mul_left_cancel₀ hx h
lemma uaj(s:ι→K)(n:ℕ):
  t8v F K s (n+1)=t8v F K s n⊔(t8v F K s n).map (uad F K):=by
 unfold t8v
 rw[Submodule.map_span, ←Submodule.span_union]
 congr 1
 ext v
 constructor
 · rintro ⟨⟨i,⟨j,hj⟩⟩,rfl⟩
   cases j with
   | zero=>exact Or.inl ⟨(i,⟨0,by omega⟩),rfl⟩
   | succ j=>
    refine Or.inr ⟨_,⟨(i,⟨j,by omega⟩),rfl⟩,?_⟩
    change algebraMap F[X] K Polynomial.X*(algebraMap F[X] K (Polynomial.X^j)*s i) =
     algebraMap F[X] K (Polynomial.X^(j+1))*s i
    rw[pow_succ',map_mul,mul_assoc]
 · rintro (⟨⟨i,j⟩,rfl⟩|⟨_,⟨⟨i,j⟩,rfl⟩,rfl⟩)
   · exact⟨(i,⟨j,by omega⟩),rfl⟩
   · refine⟨(i,⟨j+1,by omega⟩),?_⟩
     change algebraMap F[X] K (Polynomial.X^(j.val+1))*s i =
      algebraMap F[X] K Polynomial.X*(algebraMap F[X] K (Polynomial.X^j.val)*s i)
     rw[pow_succ',map_mul,mul_assoc]
lemma uah[Finite ι](s:ι→K)(n:ℕ):
  Module.finrank F (t8v F K s (n+2))+Module.finrank F (t8v F K s n) ≤
   Module.finrank F (t8v F K s (n+1))+Module.finrank F (t8v F K s (n+1)):=by
 let U:=t8v F K s n
 let V:=t8v F K s (n+1)
 let moveX20:=uad F K
 have hV:V=U⊔U.map moveX20:=uaj F K s n
 have hUV:U≤V:=by rw[hV];exact le_sup_left
 have hinf:U.map moveX20≤V⊓V.map moveX20:=by
  exact le_inf (by rw[hV];exact le_sup_right) (Submodule.map_mono hUV)
 have hm:=Submodule.finrank_mono hinf
 have he:=Submodule.finrank_sup_add_finrank_inf_eq V (V.map moveX20)
 have hi:Function.Injective moveX20:=uae F K
 rw[←(Submodule.equivMapOfInjective moveX20 hi U).finrank_eq] at hm
 rw[←(Submodule.equivMapOfInjective moveX20 hi V).finrank_eq] at he
 rw[uaj F K s (n+1)]
 change Module.finrank F (V⊔V.map moveX20:Submodule F K)+Module.finrank F U ≤
   Module.finrank F V+Module.finrank F V
 omega
lemma uag{d:ℕ}(s:Fin d→K)
  (h:LinearIndependent (RatFunc F) s)(n:ℕ):
  LinearIndependent F (uaf F K s n):=by
 rw[Fintype.linearIndependent_iff]
 intro a hval
 let poly:Fin d→F[X]:=fun i=> ∑k:Fin (n+1),Polynomial.C (a (i,k))*Polynomial.X^(k:ℕ)
 have hsum: ∑p,a p•uaf F K s n p= ∑i,(poly i)•s i:=by
  rw[Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _=> ?_
  dsimp only[poly,uaf]
  rw[Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _=> ?_
  rw[Algebra.smul_def,Algebra.smul_def,map_mul,mul_assoc]
  congr 1
  change algebraMap F K (a (i,k))=algebraMap F[X] K (algebraMap F F[X] (a (i,k)))
  exact IsScalarTower.algebraMap_apply F F[X] K _
 rw[hsum] at hval
 have hrat: ∑i:Fin d,(algebraMap F[X] (RatFunc F) (poly i))•s i=0:=by
  simpa only[Algebra.smul_def, ←IsScalarTower.algebraMap_apply F[X] (RatFunc F) K] using hval
 have hpoly:∀i:Fin d,poly i=0:=fun i=>
  (map_eq_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mp
   (Fintype.linearIndependent_iff.mp h _ hrat i)
 rintro ⟨i,k⟩
 have hc:=congr_arg (fun p:F[X]=>p.coeff (k:ℕ)) (hpoly i)
 dsimp only[poly] at hc
 rw[←Polynomial.lcoeff_apply,map_sum,Polynomial.coeff_zero] at hc
 rw[Finset.sum_eq_single k] at hc
 · simpa[Polynomial.lcoeff_apply,Polynomial.coeff_C_mul_X_pow] using hc
 · intro k' _ hne
   have hne':(k:ℕ)≠(k':ℕ):=fun h=>hne (Fin.ext h.symm)
   simp[Polynomial.lcoeff_apply,hne']
 · intro hk;exact absurd (Finset.mem_univ k) hk
theorem uai[Finite ι](s:ι→K){d:ℕ}
  (base:Fin d→ι)(hb:LinearIndependent (RatFunc F) (s ∘ base))
  (k n:ℕ)(hkn:k≤n):
  Module.finrank F (t8v F K s k)+d*(n+1) ≤
   Module.finrank F (t8v F K s n)+d*(k+1):=by
 refine t91 (fun j=>Module.finrank F (t8v F K s j)) d
  (uah F K s) ?_ k n hkn
 intro j
 have hsub:t8v F K (s ∘ base) j≤t8v F K s j:=by
  refine Submodule.span_mono ?_
  rintro _ ⟨⟨i,q⟩,rfl⟩
  exact⟨(base i,q),rfl⟩
 have hle:=Submodule.finrank_mono hsub
 unfold t8v at hle
 rw[finrank_span_eq_card (uag F K _ hb j),
  Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hle
 exact hle
end
end ge3.lx4
namespace ge3
noncomputable section
open scoped BigOperators Classical Polynomial
open ge2 IsDedekindDomain
section ConstantFieldReduction
variable(F K:Type*)[Field F][Field K][Algebra F K]
variable[Algebra (RatFunc F) K][IsScalarTower F (RatFunc F) K]
variable[Algebra F[X] K][IsScalarTower F[X] (RatFunc F) K][IsScalarTower F F[X] K]
variable[Algebra (k1y F) K][IsScalarTower (k1y F) (RatFunc F) K]
variable[IsScalarTower F (k1y F) K]
variable[FiniteDimensional (RatFunc F) K][Algebra.IsSeparable (RatFunc F) K]
namespace lx4
/-- The RR estimate on sufficiently large pole shifts. -/
def t92(Δ:Divisor F K):Prop:=
 ∀M:ℕ, ∃n:ℕ,M≤n ∧
  2*(Module.finrank F (k3Y F K (Δ+(n:ℤ)•gf0 F K)):ℤ) +
    Divisor.deg F K (gfz F K) ≤
   2*Divisor.deg F K Δ+2*(Module.finrank (RatFunc F) K:ℤ)*((n:ℤ)+1)
lemma ual
  {Δ:Divisor F K}(hRR:t92 F K Δ)
  {ι:Type*} [Finite ι]{s:ι→K}
  (base:Fin (Module.finrank (RatFunc F) K)→ι)
  (hs_indep:LinearIndependent (RatFunc F) (s ∘ base))
  (hs_mem:∀i,s i∈k3Y F K Δ)
  (k:ℕ)
  {r:ℕ}(q:Fin r→k3F F K Δ s)
  (hq:letI:=k3m F K;LinearIndependent F q):
  2*(r:ℤ)+Divisor.deg F K (gfz F K) +
    2*(Module.finrank F (t8v F K s k):ℤ) ≤
   2*Divisor.deg F K Δ+2*(Module.finrank (RatFunc F) K:ℤ)*((k:ℤ)+1):=by
 let:IsScalarTower F F[X] K:=k3m F K
 have hlift:∀j:Fin r, ∃y:k2p F K Δ,Submodule.Quotient.mk y=q j:=
  fun j=>Submodule.Quotient.mk_surjective _ (q j)
 choose y hy using hlift
 have hinf_fin:Finite (HeightOneSpectrum (k1A F K)):=k2q F K
 let:Fintype (HeightOneSpectrum (k1A F K)):=Fintype.ofFinite _
 let m_inf:ℕ:=
  (Finset.univ.sup fun j:Fin r=>Finset.univ.sup fun w:HeightOneSpectrum (k1A F K)=>
   (WithZero.log (w.valuation K (y j).1)-Δ (Sum.inr w)).toNat)
 obtain⟨n,hn,hRRn⟩:=hRR (max k m_inf)
 have hkn:k≤n:=(le_max_left _ _).trans hn
 have hmn:m_inf≤n:=(le_max_right _ _).trans hn
 let D_n:Divisor F K:=Δ+(n:ℤ)•gf0 F K
 have hmem_sX:∀(i:ι) (k:Fin (n+1)),
   algebraMap F[X] K (Polynomial.X^(k:ℕ))*s i∈k3Y F K D_n:=by
  intro i k P
  cases P with
  | inl v=>
   change v.valuation K (algebraMap F[X] K (Polynomial.X^(k:ℕ))*s i) ≤
    WithZero.exp (D_n (Sum.inl v))
   rw[map_mul,IsScalarTower.algebraMap_apply F[X] (gfb F K) K]
   have hD:D_n (Sum.inl v)=Δ (Sum.inl v):=by simp[D_n,k3B]
   rw[hD]
   exact(mul_le_mul' (v.valuation_le_one _) (hs_mem i (Sum.inl v))).trans (by rw[one_mul])
  | inr w=>
   change w.valuation K (algebraMap F[X] K (Polynomial.X^(k:ℕ))*s i) ≤
    WithZero.exp (D_n (Sum.inr w))
   rw[map_mul]
   have hX_val:w.valuation K (algebraMap F[X] K (Polynomial.X^(k:ℕ))) =
     WithZero.exp ((k:ℤ)*(w.asIdeal.ramificationIdx (k1y F):ℤ)):=by
    have:=k2M F K w
    rw[IsScalarTower.algebraMap_apply F[X] (RatFunc F) K,map_pow,RatFunc.algebraMap_X,
     ←HeightOneSpectrum.valuation_liesOver (A:=k1y F) (K:=RatFunc F) (L:=K)
      (k2K F) w,k2L,map_pow,k2V,
     ←WithZero.exp_nsmul, ←WithZero.exp_nsmul]
    simp[mul_comm]
   rw[hX_val]
   have h2:=hs_mem i (Sum.inr w)
   calc WithZero.exp ((k:ℤ)*(w.asIdeal.ramificationIdx (k1y F):ℤ))*w.valuation K (s i)
     ≤ WithZero.exp ((k:ℤ)*(w.asIdeal.ramificationIdx (k1y F):ℤ)) *
       WithZero.exp (Δ (Sum.inr w)):=mul_le_mul' le_rfl h2
    _=WithZero.exp (Δ (Sum.inr w)+(k:ℤ)*(w.asIdeal.ramificationIdx (k1y F):ℤ)):=by
      rw[←WithZero.exp_add];congr 1;ring
    _≤WithZero.exp (D_n (Sum.inr w)):=by
      rw[WithZero.exp_le_exp]
      simp only[D_n,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,k3C]
      have hk_le:(k:ℤ)≤(n:ℤ):=by exact_mod_cast Nat.le_of_lt_succ k.2
      have he_nn:(0:ℤ)≤(w.asIdeal.ramificationIdx (k1y F):ℤ):=Nat.cast_nonneg _
      nlinarith
 have hmem_y:∀j:Fin r,(y j).1∈k3Y F K D_n:=by
  intro j P
  cases P with
  | inl v=>
   have hD:D_n (Sum.inl v)=Δ (Sum.inl v):=by simp[D_n,k3B]
   rw[hD];exact(y j).2 v
  | inr w=>
   by_cases hy0:(y j).1=0
   · rw[hy0];simp
   · have hle_m:((WithZero.log (w.valuation K (y j).1)-Δ (Sum.inr w)).toNat:ℤ)≤(n:ℤ):=by
      have h1:(WithZero.log (w.valuation K (y j).1)-Δ (Sum.inr w)).toNat≤ m_inf:=by
       refine le_trans ?_ (Finset.le_sup (f:=fun j':Fin r=>
        Finset.univ.sup fun w':HeightOneSpectrum (k1A F K)=>
         (WithZero.log (w'.valuation K (y j').1)-Δ (Sum.inr w')).toNat) (Finset.mem_univ j))
       exact Finset.le_sup (f:=fun w':HeightOneSpectrum (k1A F K)=>
        (WithZero.log (w'.valuation K (y j).1)-Δ (Sum.inr w')).toNat) (Finset.mem_univ w)
      exact_mod_cast h1.trans hmn
     have hne:w.valuation K (y j).1≠0:=(Valuation.ne_zero_iff _).mpr hy0
     change w.valuation K (y j).1≤WithZero.exp (D_n (Sum.inr w))
     rw[←WithZero.exp_log hne,WithZero.exp_le_exp]
     simp only[D_n,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,k3C]
     have he_pos:(1:ℤ)≤(w.asIdeal.ramificationIdx (k1y F):ℤ):=by
      exact_mod_cast Place.ramificationIdx_pos F K (Sum.inr w)
     have htoNat:=Int.self_le_toNat (WithZero.log (w.valuation K (y j).1)-Δ (Sum.inr w))
     nlinarith
 have hshift:t8v F K s n≤k3Y F K D_n:=by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact hmem_sX i j
 have hpush:t8v F K s n≤(k3G F K s).restrictScalars F:=by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨i,j⟩,rfl⟩
  change algebraMap F[X] K (Polynomial.X^(j:ℕ))*s i∈k3G F K s
  rw[←Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
 let Φ:t8v F K s n×(Fin r→F) →ₗ[F] k3Y F K D_n:=
  { toFun:=fun ⟨a,b⟩=>
     ⟨a.1+(∑j:Fin r,b j•(y j).1),
      add_mem (hshift a.2) (Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ (hmem_y j))⟩
    map_add':=fun ⟨a₁,b₁⟩ ⟨a₂,b₂⟩=>Subtype.ext (by
     change (a₁.1+a₂.1)+(∑j,(b₁ j+b₂ j)•_) =
      (a₁.1+(∑j,b₁ j•_))+(a₂.1+(∑j,b₂ j•_))
     simp only[add_smul,Finset.sum_add_distrib]
     abel)
    map_smul':=fun c ⟨a,b⟩=>Subtype.ext (by
     change (c•a.1)+(∑j,(c*b j)•_)=c•(a.1+(∑j,b j•_))
     simp only[mul_smul, ←Finset.smul_sum,smul_add]) }
 have hΦ_inj:Function.Injective Φ:=by
  rw[injective_iff_map_eq_zero]
  rintro ⟨a,b⟩ hab
  have hval:a.1+(∑j:Fin r,b j•(y j).1)=0:=congr_arg Subtype.val hab
  have hq_zero: ∑j:Fin r,b j•q j=0:=by
   have hmem_push: ∑j:Fin r,b j•(y j).1∈k3G F K s:=by
    rw[eq_neg_of_add_eq_zero_right hval]
    exact neg_mem (hpush a.2)
   let S_sub:=(k3G F K s).comap (k2p F K Δ).subtype
   have hsub_eq: ∑j:Fin r,b j•q j =
     S_sub.mkQ (∑j:Fin r,b j•y j):=by
    rw[map_sum]
    refine Finset.sum_congr rfl fun j _=> ?_
    rw[←hy j]
    change b j•S_sub.mkQ (y j)=S_sub.mkQ (b j•y j)
    exact(map_smul (S_sub.restrictScalars F).mkQ (b j) (y j)).symm
   rw[hsub_eq,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
   change (∑j:Fin r,b j•y j).1∈k3G F K s
   simpa only[Submodule.coe_sum,Submodule.coe_smul_of_tower] using hmem_push
  have hb0:b=0:=funext fun j=>Fintype.linearIndependent_iff.mp hq b hq_zero j
  rw[hb0] at hval
  simp only[Pi.zero_apply,zero_smul,Finset.sum_const_zero,add_zero] at hval
  exact Prod.ext (Subtype.ext hval) hb0
 have hfin_le:=LinearMap.finrank_le_finrank_of_injective hΦ_inj
 rw[Module.finrank_prod,Module.finrank_pi_fintype] at hfin_le
 simp only[Module.finrank_self,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
  smul_eq_mul,mul_one] at hfin_le
 have hg:=uai F K s base hs_indep k n hkn
 have hfin_z:=Nat.cast_le (α:=ℤ) |>.mpr hfin_le
 have hg_z:=Nat.cast_le (α:=ℤ) |>.mpr hg
 push_cast at hfin_z hg_z
 change 2*(Module.finrank F (k3Y F K D_n):ℤ)+_≤_ at hRRn
 linarith only[hfin_z,hg_z,hRRn]
theorem uam
  {Δ:Divisor F K}(hRR:t92 F K Δ)
  {ι:Type*} [Finite ι]{s:ι→K}
  (base:Fin (Module.finrank (RatFunc F) K)→ι)
  (hs_indep:LinearIndependent (RatFunc F) (s ∘ base))
  (hs_mem:∀i,s i∈k3Y F K Δ)
  (k:ℕ):
  letI:=k3m F K
  FiniteDimensional F (k3F F K Δ s) ∧
   2*(Module.finrank F (k3F F K Δ s):ℤ)+Divisor.deg F K (gfz F K) +
    2*(Module.finrank F (t8v F K s k):ℤ) ≤
   2*Divisor.deg F K Δ+2*(Module.finrank (RatFunc F) K:ℤ)*((k:ℤ)+1):=by
 let:IsScalarTower F F[X] K:=k3m F K
 let b:=Module.Basis.ofVectorSpace F (k3F F K Δ s)
 have hfin_idx:Finite (Module.Basis.ofVectorSpaceIndex F (k3F F K Δ s)):=by
  by_contra hinf
  rw[not_finite_iff_infinite] at hinf
  let B:ℕ:=(2 * |Divisor.deg F K Δ|).toNat+1+Module.finrank (RatFunc F) K*(k+1)
  let emb:Fin B→Module.Basis.ofVectorSpaceIndex F (k3F F K Δ s):=
   fun i=>Infinite.natEmbedding _ i.1
  have hemb_inj:Function.Injective emb:=fun i j hij=>
   Fin.ext ((Infinite.natEmbedding _).injective hij)
  have hli:LinearIndependent F (b ∘ emb):=b.linearIndependent.comp emb hemb_inj
  have hbound:=ual F K hRR base hs_indep hs_mem k (b ∘ emb) hli
  have hdiff_nn:0≤Divisor.deg F K (gfz F K):=by
   unfold Divisor.deg;rw[Finsupp.sum]
   exact Finset.sum_nonneg fun P _=>mul_nonneg (gfA F K P) (Nat.cast_nonneg _)
  have hle_abs:Divisor.deg F K Δ≤ |Divisor.deg F K Δ| := le_abs_self _
  have hB_cast:(B:ℤ)=2 * |Divisor.deg F K Δ| + 1+(Module.finrank (RatFunc F) K:ℤ)*((k:ℤ)+1):=by
   simp only[B,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
   rw[Int.toNat_of_nonneg (by positivity)]
  linarith [abs_nonneg (Divisor.deg F K Δ),Nat.cast_nonneg (α:=ℤ) (Module.finrank F (t8v F K s k))]
 let:Fintype (Module.Basis.ofVectorSpaceIndex F (k3F F K Δ s)):=Fintype.ofFinite _
 have hfd:FiniteDimensional F (k3F F K Δ s):=Module.Finite.of_basis b
 let e:=Fintype.equivFin (Module.Basis.ofVectorSpaceIndex F (k3F F K Δ s))
 let b':=b.reindex e
 have hcard:Fintype.card (Module.Basis.ofVectorSpaceIndex F (k3F F K Δ s)) =
   Module.finrank F (k3F F K Δ s):=(Module.finrank_eq_card_basis b).symm
 have hbound:=ual F K hRR base hs_indep hs_mem k b' b'.linearIndependent
 rw[hcard] at hbound
 exact⟨hfd,hbound⟩
end lx4
end ConstantFieldReduction
end
end ge3
namespace ge3
noncomputable section
open scoped BigOperators Classical Polynomial
open ge2 IsDedekindDomain
open scoped nonZeroDivisors WithZero Pointwise
open Polynomial Module
section ConstantFieldReduction
variable(F K:Type*)[Field F][Field K][Algebra F K]
variable[Algebra (RatFunc F) K][IsScalarTower F (RatFunc F) K]
variable[Algebra F[X] K][IsScalarTower F[X] (RatFunc F) K][IsScalarTower F F[X] K]
variable[Algebra (k1y F) K][IsScalarTower (k1y F) (RatFunc F) K]
variable[IsScalarTower F (k1y F) K]
variable[FiniteDimensional (RatFunc F) K][Algebra.IsSeparable (RatFunc F) K]
namespace lx4
theorem t99(D:Divisor F K):
  (k3V F K D:ℤ)-(k36 F K D:ℤ) =
   Divisor.deg F K D+(k3V F K 0:ℤ)-(k2z F K:ℤ):=by
 let D₁:Divisor F K:=D⊔0
 have h1:=k19 F K (le_sup_left:D≤D₁)
 have h2:=k19 F K (le_sup_right:(0:Divisor F K)≤D₁)
 rw[Divisor.deg_zero] at h2
 change ((k3V F K D₁:ℤ)-(k36 F K D₁:ℤ)) -
   ((k3V F K 0:ℤ)-(k2z F K:ℤ))=Divisor.deg F K D₁-0 at h2
 dsimp only[D₁] at h1 h2
 omega
lemma uac{D₁ D₂:Divisor F K}
  {ω₁ ω₂:k1x F K →ₗ[F] F}
  (hω₁:ω₁∈k1B F K D₁)(hω₁_ne:ω₁≠0)
  (hω₂:ω₂∈k1B F K D₂):
  ∃x:K,ω₂=k4n F K x ω₁:=by
 obtain⟨w₀⟩:=k2g F K
 let N:ℕ:=(3*k2z F K+(|Divisor.deg F K D₁| + |Divisor.deg F K D₂|).toNat+2)
 let D_A:Divisor F K:=Finsupp.single (Sum.inr w₀) (N:ℤ)
 have hdeg_DA:(N:ℤ)≤Divisor.deg F K D_A:=by
  rw[Divisor.k1Y]
  have hpos:(1:ℤ)≤(Place.deg F K (Sum.inr w₀):ℤ):=
   by exact_mod_cast Place.deg_pos F K (Sum.inr w₀)
  nlinarith
 have hneg_lt:Divisor.deg F K (-D_A)<0:=by
  rw[Divisor.deg_neg];omega
 have hrr_neg:k3V F K (-D_A)=0:=k3W F K hneg_lt
 have hspec_neg:(k36 F K (-D_A):ℤ)=Divisor.deg F K D_A+(k2z F K:ℤ)-(k3V F K 0:ℤ):=by
  have h:=t99 F K (-D_A)
  rw[hrr_neg,Divisor.deg_neg] at h
  omega
 have hrr1:Divisor.deg F K D_A+Divisor.deg F K D₁+(k3V F K 0:ℤ)-(k2z F K:ℤ) ≤
   (k3V F K (D₁-(-D_A)):ℤ):=by
  have h:=t99 F K (D₁-(-D_A))
  rw[sub_neg_eq_add,Divisor.deg_add] at h
  rw[sub_neg_eq_add]
  omega
 have hrr2:Divisor.deg F K D_A+Divisor.deg F K D₂+(k3V F K 0:ℤ)-(k2z F K:ℤ) ≤
   (k3V F K (D₂-(-D_A)):ℤ):=by
  have h:=t99 F K (D₂-(-D_A))
  rw[sub_neg_eq_add,Divisor.deg_add] at h
  rw[sub_neg_eq_add]
  omega
 let Ψ:(k3Y F K (D₁-(-D_A))×k3Y F K (D₂-(-D_A))) →ₗ[F]
   k1B F K (-D_A):=
  { toFun:=fun p=>⟨k4n F K p.1.1 ω₁-k4n F K p.2.1 ω₂,
     sub_mem (k4p F K hω₁ p.1.2) (k4p F K hω₂ p.2.2)⟩
    map_add':=fun p q=>Subtype.ext (LinearMap.ext fun α=>by
     change ω₁ (k1x.diag F K (p.1.1+q.1.1)*α)-ω₂ (k1x.diag F K (p.2.1+q.2.1)*α) =
      (ω₁ (k1x.diag F K p.1.1*α)-ω₂ (k1x.diag F K p.2.1*α)) +
      (ω₁ (k1x.diag F K q.1.1*α)-ω₂ (k1x.diag F K q.2.1*α))
     rw[map_add,map_add,add_mul,add_mul,map_add,map_add];ring)
    map_smul':=fun c p=>Subtype.ext (LinearMap.ext fun α=>by
     change ω₁ (k1x.diag F K (c•p.1.1)*α)-ω₂ (k1x.diag F K (c•p.2.1)*α) =
      c•(ω₁ (k1x.diag F K p.1.1*α)-ω₂ (k1x.diag F K p.2.1*α))
     rw[map_smul,map_smul,smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,smul_sub]) }
 have hfd_cod:=(k2y F K (-D_A)).1
 have hdim_cod:=(k2y F K (-D_A)).2
 have hlt_dim:Module.finrank F (k1B F K (-D_A)) <
   Module.finrank F (k3Y F K (D₁-(-D_A))×k3Y F K (D₂-(-D_A))):=by
  rw[hdim_cod,Module.finrank_prod]
  change k36 F K (-D_A)<k3V F K (D₁-(-D_A))+k3V F K (D₂-(-D_A))
  have habs1: -( |Divisor.deg F K D₁| )≤Divisor.deg F K D₁:=neg_abs_le _
  have habs2: -( |Divisor.deg F K D₂| )≤Divisor.deg F K D₂:=neg_abs_le _
  have habs_nonneg:0≤ |Divisor.deg F K D₁| + |Divisor.deg F K D₂| :=
   add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hN_cast:(N:ℤ)=3*(k2z F K:ℤ)+(|Divisor.deg F K D₁| + |Divisor.deg F K D₂|)+2:=by
   simp only[N,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.toNat_of_nonneg habs_nonneg]
  omega
 have hnot_inj:¬ Function.Injective Ψ:=fun hinj=>
  not_le_of_gt hlt_dim (LinearMap.finrank_le_finrank_of_injective hinj)
 rw[injective_iff_map_eq_zero] at hnot_inj
 push Not at hnot_inj
 obtain⟨⟨⟨f,_⟩,⟨g,_⟩⟩,hΨ0,hne0⟩:=hnot_inj
 have heq_mul:k4n F K f ω₁=k4n F K g ω₂:=
  sub_eq_zero.mp (congr_arg Subtype.val hΨ0)
 have hg0:g≠0:=by
  intro hg
  have hf0:f≠0:=by
   intro hf
   apply hne0
   ext<;>simp[hf,hg]
  have hzero:k4n F K f ω₁=0:=by
   rw[heq_mul,hg]
   ext α;change ω₂ (k1x.diag F K 0*α)=0;simp
  exact hω₁_ne ((k4o F K hf0).mp hzero)
 refine⟨f/g,LinearMap.ext fun α=> ?_⟩
 have h1:α=k1x.diag F K g*(k1x.diag F K g⁻¹*α):=by
  rw[←mul_assoc, ←map_mul,mul_inv_cancel₀ hg0,map_one,one_mul]
 calc ω₂ α
   = (k4n F K g ω₂) (k1x.diag F K g⁻¹*α):=congr_arg ω₂ h1
  _=(k4n F K f ω₁) (k1x.diag F K g⁻¹*α):=by rw[←heq_mul]
  _=ω₁ (k1x.diag F K (f/g)*α):=by
    change ω₁ (k1x.diag F K f*(k1x.diag F K g⁻¹*α))=_
    rw[←mul_assoc, ←map_mul,div_eq_mul_inv]
def uaa(D:Divisor F K):
  k3Y F K (k1G F K-D) ≃ₗ[F] k1B F K D:=by
 let hω₀:k1J F K∈k1B F K (k1G F K):=
  fun _ hα=>k1O F K hα
 let Φ:k3Y F K (k1G F K-D) →ₗ[F] k1B F K D:=
  { toFun:=fun f=>⟨k4n F K f.1 (k1J F K),
     k4p F K hω₀ f.2⟩
    map_add':=fun f g=>Subtype.ext (LinearMap.ext fun α=>by
     change k1J F K (k1x.diag F K (f.1+g.1)*α) =
      k1J F K (k1x.diag F K f.1*α) +
      k1J F K (k1x.diag F K g.1*α)
     rw[map_add,add_mul,map_add])
    map_smul':=fun c f=>Subtype.ext (LinearMap.ext fun α=>by
     change k1J F K (k1x.diag F K (c•f.1)*α) =
      c•k1J F K (k1x.diag F K f.1*α)
     rw[map_smul,smul_mul_assoc,map_smul]) }
 have hinj:Function.Injective Φ:=by
  rw[injective_iff_map_eq_zero]
  rintro ⟨f,hf⟩ h0
  apply Subtype.ext
  change f=0
  by_contra hf0
  have hmul0:k4n F K f (k1J F K)=0:=congr_arg Subtype.val h0
  exact k1M F K ((k4o F K hf0).mp hmul0)
 have hsurj:Function.Surjective Φ:=by
  rintro ⟨ω,hω⟩
  obtain⟨f,hf_eq⟩:=uac F K hω₀ (k1M F K) hω
  have hf_mem:f∈k3Y F K (k1G F K-D):=by
   rcases eq_or_ne f 0 with rfl | hf0
   · exact zero_mem _
   · have hvan:∀β∈k1x.ofDiv F K (D-k3D F K f),
       k1J F K β=0:=by
      intro β hβ
      have hmemD:k1x.diag F K f⁻¹*β∈k1x.ofDiv F K D:=fun P=>by
       rw[k1x.val_mul,k1x.k14,map_mul,map_inv₀,
        Place.ggk F K P hf0, ←WithZero.exp_neg,neg_neg]
       have hβP:=hβ P
       rw[Finsupp.sub_apply,k3E F K hf0] at hβP
       calc WithZero.exp (Place.ord F K P f)*Place.val F K P (β.val P)
         ≤ WithZero.exp (Place.ord F K P f)*WithZero.exp (D P-Place.ord F K P f):=
          mul_le_mul' le_rfl hβP
        _=WithZero.exp (D P):=by rw[←WithZero.exp_add];congr 1;ring
      have h1:β=k1x.diag F K f*(k1x.diag F K f⁻¹*β):=by
       rw[←mul_assoc, ←map_mul,mul_inv_cancel₀ hf0,map_one,one_mul]
      calc k1J F K β
        = (k4n F K f (k1J F K)) (k1x.diag F K f⁻¹*β):=
         congr_arg (k1J F K) h1
       _=ω (k1x.diag F K f⁻¹*β):=by rw[←hf_eq]
       _=0:=hω _ (Submodule.mem_sup_left hmemD)
     have hle:=(k1P F K (D-k3D F K f)).mp hvan
     intro P
     have hP:=hle P
     rw[Finsupp.sub_apply,k3E F K hf0] at hP
     rw[Place.ggk F K P hf0,Finsupp.sub_apply,WithZero.exp_le_exp]
     omega
  exact⟨⟨f,hf_mem⟩,Subtype.ext hf_eq.symm⟩
 exact LinearEquiv.ofBijective Φ ⟨hinj,hsurj⟩
theorem uab(D:Divisor F K):
  k36 F K D=k3V F K (k1G F K-D):=by
 rw[←(k2y F K D).2, ←(uaa F K D).finrank_eq]
 rfl
theorem t98(D:Divisor F K):
  (k3V F K D:ℤ)-(k3V F K (k1G F K-D):ℤ) =
   Divisor.deg F K D+(k3V F K 0:ℤ)-(k2z F K:ℤ):=by
 rw[←uab F K D]
 exact t99 F K D
theorem t96:
  Divisor.deg F K (k1G F K)=2*(k2z F K:ℤ)-2*(k3V F K 0:ℤ):=by
 have h1:=t98 F K (k1G F K)
 have h2:=uab F K 0
 rw[sub_zero] at h2
 rw[sub_self, ←h2] at h1
 change (k2z F K:ℤ)-(k3V F K 0:ℤ)=Divisor.deg F K (k1G F K)+(k3V F K 0:ℤ)-(k2z F K:ℤ) at h1
 omega
theorem t97:
  Divisor.deg F K (gfz F K) =
   2*(k2z F K:ℤ)-2*(k3V F K 0:ℤ)+2*(Module.finrank (RatFunc F) K:ℤ):=by
 have h:=t96 F K
 unfold k1G at h
 rw[Divisor.k1Z,Divisor.deg_smul,k1W F K] at h
 omega
/-- The Euler characteristic contribution in Riemann--Roch cancels against
the degree of the different, even in the presence of a constant extension. -/
theorem t93(Δ:Divisor F K):t92 F K Δ:=by
 intro M
 let d:=Module.finrank (RatFunc F) K
 let w:=Divisor.deg F K (k1G F K-Δ)
 let n:=max M (w.toNat+1)
 let D:=Δ+(n:ℤ)•gf0 F K
 have hw:w<(n:ℤ):=by
  have:=le_max_right M (w.toNat+1)
  unfold n
  omega
 have hd:(1:ℤ)≤(d:ℤ):=Nat.one_le_cast.mpr Module.finrank_pos
 have hneg:Divisor.deg F K (k1G F K-D)<0:=by
  dsimp only[D]
  rw[←sub_sub,Divisor.k1Z,Divisor.deg_smul,k1W]
  change w-(n:ℤ)*(d:ℤ)<0
  nlinarith
 have hspec:=k3W F K hneg
 have hrr:=t98 F K D
 rw[hspec,Nat.cast_zero,sub_zero] at hrr
 have hdeg:Divisor.deg F K D=Divisor.deg F K Δ+(n:ℤ)*(d:ℤ):=by
  rw[show D=Δ+(n:ℤ)•gf0 F K by rfl,Divisor.deg_add,Divisor.deg_smul,k1W]
 refine⟨n,le_max_left _ _,?_⟩
 change 2*(k3V F K D:ℤ)+Divisor.deg F K (gfz F K) ≤
  2*Divisor.deg F K Δ+2*(d:ℤ)*((n:ℤ)+1)
 rw[hrr,hdeg,t97]
 unfold d
 exact le_of_eq (by ring)
end lx4
end ConstantFieldReduction
end
end ge3
namespace ge3
noncomputable section
open scoped BigOperators Classical Polynomial
open ge2 IsDedekindDomain
section ConstantFieldReduction
variable(F K:Type*)[Field F][Field K][Algebra F K]
variable[Algebra (RatFunc F) K][IsScalarTower F (RatFunc F) K]
variable[Algebra F[X] K][IsScalarTower F[X] (RatFunc F) K][IsScalarTower F F[X] K]
variable[Algebra (k1y F) K][IsScalarTower (k1y F) (RatFunc F) K]
variable[IsScalarTower F (k1y F) K]
variable[FiniteDimensional (RatFunc F) K][Algebra.IsSeparable (RatFunc F) K]
namespace lx4
theorem uak
  {Δ:Divisor F K}(hRR:t92 F K Δ)
  {ι:Type*} [Finite ι]{s:ι→K}
  (base:Fin (Module.finrank (RatFunc F) K)→ι)
  (hs_indep:LinearIndependent (RatFunc F) (s ∘ base))
  (hs_mem:∀i,s i∈k3Y F K Δ)
  (k:ℕ)
  (T:Finset (HeightOneSpectrum F[X]))
  (hT:∀p∈T, ∃y∈k2p F K Δ,
   y∉k3G F K s⊔p.asIdeal•k2p F K Δ):
  2*(∑p∈T,Module.finrank F (F[X] ⧸ p.asIdeal):ℤ)+Divisor.deg F K (gfz F K) +
    2*(Module.finrank F (t8v F K s k):ℤ) ≤
   2*Divisor.deg F K Δ+2*(Module.finrank (RatFunc F) K:ℤ)*((k:ℤ)+1):=by
 classical
 let:IsScalarTower F F[X] K:=k3m F K
 obtain⟨hfdQ,hboundQ⟩:=uam F K hRR base hs_indep hs_mem k
 let S_sub:=(k3G F K s).comap (k2p F K Δ).subtype
 let pQ:HeightOneSpectrum F[X]→ Submodule F[X] (k3F F K Δ s):=
  fun p=>p.asIdeal•(⊤ : Submodule F[X] (k3F F K Δ s))
 have hQp_nontriv:∀p:T, ∃u:k3F F K Δ s ⧸ pQ p.1,u≠0:=by
  intro p
  obtain⟨y,hyN,hy_not⟩:=hT p.1 p.2
  let q:k3F F K Δ s:=Submodule.Quotient.mk ⟨y,hyN⟩
  refine⟨Submodule.Quotient.mk q, ?_⟩
  rw[ne_eq,Submodule.Quotient.mk_eq_zero]
  intro hmem
  apply hy_not
  have hsmul_le:∀z:k3F F K Δ s,z∈pQ p.1 →
    ∀w:k2p F K Δ,Submodule.Quotient.mk w=z →
     w.1∈k3G F K s⊔p.1.asIdeal•k2p F K Δ:=by
   intro z hz
   refine Submodule.smul_induction_on hz ?_ ?_
   · intro a ha z' _ w hw
     obtain⟨u,rfl⟩:=Submodule.Quotient.mk_surjective _ z'
     have hdiff:(w-a•u).1∈k3G F K s:=by
      have:Submodule.Quotient.mk (p:=S_sub) (w-a•u)=0:=by
       rw[Submodule.Quotient.mk_sub,hw,Submodule.Quotient.mk_smul,sub_self]
      exact(Submodule.Quotient.mk_eq_zero S_sub).mp this
     have hdecomp:w.1=(w-a•u).1+a•u.1:=by change w.1=(w.1-a•u.1)+a•u.1;abel
     rw[hdecomp]
     exact Submodule.add_mem_sup hdiff (Submodule.smul_mem_smul ha u.2)
   · intro z₁ z₂ ih₁ ih₂ w hw
     obtain⟨u₁,rfl⟩:=Submodule.Quotient.mk_surjective _ z₁
     obtain⟨u₂,rfl⟩:=Submodule.Quotient.mk_surjective _ z₂
     have hdiff:(w-(u₁+u₂)).1∈k3G F K s:=by
      have:Submodule.Quotient.mk (p:=S_sub) (w-(u₁+u₂))=0:=by
       rw[Submodule.Quotient.mk_sub,Submodule.Quotient.mk_add,hw,sub_self]
      exact(Submodule.Quotient.mk_eq_zero S_sub).mp this
     have hdecomp:w.1=(w-(u₁+u₂)).1+(u₁.1+u₂.1):=by
      change w.1=(w.1-(u₁.1+u₂.1))+(u₁.1+u₂.1);abel
     rw[hdecomp]
     exact add_mem (Submodule.mem_sup_left hdiff) (add_mem (ih₁ u₁ rfl) (ih₂ u₂ rfl))
  exact hsmul_le q hmem ⟨y,hyN⟩ rfl
 let:∀p:T,AddCommGroup (k3F F K Δ s ⧸ pQ p.1):=
  fun p=>Submodule.Quotient.addCommGroup (pQ p.1)
 let:AddCommGroup (∀p:T,k3F F K Δ s ⧸ pQ p.1):=Pi.addCommGroup
 let:∀p:T,Module F (k3F F K Δ s ⧸ pQ p.1):=
  fun p=>Submodule.Quotient.module' (pQ p.1)
 let:Module F (∀p:T,k3F F K Δ s ⧸ pQ p.1):=Pi.module _ _ _
 let Ψ:k3F F K Δ s →ₗ[F] (∀p:T,k3F F K Δ s ⧸ pQ p.1):=
  { toFun:=fun q p=>Submodule.Quotient.mk q
    map_add':=fun _ _=>by ext p;rfl
    map_smul':=fun _ _=>by ext p;rfl }
 have hΨ_surj:Function.Surjective Ψ:=by
  intro target
  choose x hx using fun p:T=>Submodule.Quotient.mk_surjective (pQ p.1) (target p)
  have hcrt:∀p:T, ∃e:F[X],
    (1-e∈p.1.asIdeal)∧(∀q:T,q≠p→e∈q.1.asIdeal):=by
   intro p
   let J:Ideal F[X]:= ∏q∈T.erase p.1,q.asIdeal
   have hcop:p.1.asIdeal⊔J= ⊤ :=
    Ideal.isCoprime_iff_sup_eq.mp (IsCoprime.prod_right fun q hq=>
     Ideal.isCoprime_iff_sup_eq.mpr (p.1.isMaximal.coprime_of_ne q.isMaximal
      (fun h=>(Finset.mem_erase.mp hq).1.symm (HeightOneSpectrum.ext h))))
   obtain⟨a,ha,e,he,hae⟩:=Submodule.mem_sup.mp (show(1:F[X])∈p.1.asIdeal⊔J by rw[hcop];trivial)
   refine⟨e, ?_,fun q hqp=> ?_⟩
   · have:1-e=a:=by linear_combination -hae
     rw[this];exact ha
   · have hq_mem:q.1∈T.erase p.1:=Finset.mem_erase.mpr ⟨fun h=>hqp (Subtype.ext h),q.2⟩
     have hJ_le:J≤q.1.asIdeal:=by
      change ∏r∈T.erase p.1,r.asIdeal≤q.1.asIdeal
      rw[←Finset.mul_prod_erase (T.erase p.1) (fun r=>r.asIdeal) hq_mem]
      exact Ideal.mul_le_left
     exact hJ_le he
  choose e he_self he_other using hcrt
  refine⟨∑p:T,(e p)•x p, ?_⟩
  ext q
  change (pQ q.1).mkQ (∑p:T,(e p)•x p)=target q
  rw[map_sum,Finset.sum_eq_single q]
  · rw[←hx q]
    change (pQ q.1).mkQ ((e q)•x q)=(pQ q.1).mkQ (x q)
    rw[←sub_eq_zero, ←map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    have hrew:(e q)•x q-x q= -((1-e q)•x q):=by rw[sub_smul,one_smul];abel
    rw[hrew]
    exact neg_mem (Submodule.smul_mem_smul (he_self q) Submodule.mem_top)
  · intro p _ hpq
    rw[Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul (he_other p q hpq.symm) Submodule.mem_top
  · intro hnot;exact absurd (Finset.mem_univ q) hnot
 have hfd_pi:FiniteDimensional F (∀p:T,k3F F K Δ s ⧸ pQ p.1):=
  Module.Finite.of_surjective Ψ hΨ_surj
 have hfd_Qp:∀p:T,FiniteDimensional F (k3F F K Δ s ⧸ pQ p.1):=fun p=>
  Module.Finite.of_surjective ((pQ p.1).restrictScalars F).mkQ (Submodule.Quotient.mk_surjective _)
 have hdim_Qp:∀p:T,Module.finrank F (F[X] ⧸ p.1.asIdeal) ≤
   Module.finrank F (k3F F K Δ s ⧸ pQ p.1):=by
  intro p
  obtain⟨u₀,hu₀⟩:=hQp_nontriv p
  let φ:(F[X] ⧸ p.1.asIdeal) →ₗ[F] (k3F F K Δ s ⧸ pQ p.1):=
   { toFun:=fun c=>Quotient.liftOn' c (fun f=>f•u₀) (fun f₁ f₂ h=>by
      have hsub:f₁-f₂∈p.1.asIdeal:=(Submodule.quotientRel_def p.1.asIdeal).mp h
      change f₁•u₀=f₂•u₀
      rw[←sub_eq_zero, ←sub_smul]
      obtain⟨q₀,rfl⟩:=Submodule.Quotient.mk_surjective _ u₀
      change Submodule.Quotient.mk (p:=pQ p.1) ((f₁-f₂)•q₀)=0
      rw[Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hsub Submodule.mem_top)
     map_add':=fun c₁ c₂=>Quotient.inductionOn' c₁ fun f₁=>Quotient.inductionOn' c₂ fun f₂=>
      add_smul f₁ f₂ u₀
     map_smul':=fun a c=>Quotient.inductionOn' c fun f=>by
      have hmk_f:(Quotient.mk'' f:F[X] ⧸ p.1.asIdeal)=Ideal.Quotient.mk p.1.asIdeal f:=rfl
      have hmk:a•Ideal.Quotient.mk p.1.asIdeal f =
        Ideal.Quotient.mk p.1.asIdeal (Polynomial.C a*f):=by
       change Ideal.Quotient.mk p.1.asIdeal (a•f)=_
       rw[Polynomial.smul_eq_C_mul]
      dsimp only[RingHom.id_apply]
      rw[hmk_f,hmk]
      change (Polynomial.C a*f)•u₀=a•(f•u₀)
      rw[mul_smul]
      have:(Polynomial.C a:F[X])=algebraMap F F[X] a:=rfl
      rw[this,algebraMap_smul] }
  have hφ_inj:Function.Injective φ:=by
   rw[injective_iff_map_eq_zero]
   intro c hc
   induction c using Quotient.inductionOn' with
   | h f=>
    change Ideal.Quotient.mk p.1.asIdeal f=0
    rw[Ideal.Quotient.eq_zero_iff_mem]
    by_contra hf_not
    have hsup:Ideal.span ({f}:Set F[X])⊔p.1.asIdeal= ⊤ := by
     rw[sup_comm]
     by_contra hne
     have heq:=p.1.isMaximal.eq_of_le hne le_sup_left
     exact hf_not (heq ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton f)))
    obtain⟨u,hu,g,hg,hug⟩:=Submodule.mem_sup.mp
     (show(1:F[X])∈Ideal.span ({f}:Set F[X])⊔p.1.asIdeal by rw[hsup];trivial)
    obtain⟨a,rfl⟩:=Ideal.mem_span_singleton.mp hu
    apply hu₀
    have hg0:g•u₀=0:=by
     obtain⟨q₀,rfl⟩:=Submodule.Quotient.mk_surjective _ u₀
     change Submodule.Quotient.mk (p:=pQ p.1) (g•q₀)=0
     rw[Submodule.Quotient.mk_eq_zero]
     exact Submodule.smul_mem_smul hg Submodule.mem_top
    have hfc:f•u₀=0:=hc
    calc u₀=(1:F[X])•u₀:=(one_smul _ _).symm
     _=(f*a+g)•u₀:=by rw[hug]
     _=a•(f•u₀)+g•u₀:=by rw[add_smul,mul_comm f a,mul_smul]
     _=0:=by rw[hfc,smul_zero,hg0,add_zero]
  exact LinearMap.finrank_le_finrank_of_injective hφ_inj
 have hpi_le_Q:Module.finrank F (∀p:T,k3F F K Δ s ⧸ pQ p.1) ≤
   Module.finrank F (k3F F K Δ s):=by
  have h:=LinearMap.finrank_range_add_finrank_ker Ψ
  rw[LinearMap.range_eq_top.mpr hΨ_surj,finrank_top] at h
  omega
 have hsum_le: ∑p∈T,Module.finrank F (F[X] ⧸ p.asIdeal) ≤
   Module.finrank F (k3F F K Δ s):=by
  have h1: ∑p∈T,Module.finrank F (F[X] ⧸ p.asIdeal) =
    ∑p:T,Module.finrank F (F[X] ⧸ p.1.asIdeal):=(Finset.sum_coe_sort T _).symm
  rw[h1]
  calc ∑p:T,Module.finrank F (F[X] ⧸ p.1.asIdeal)
    ≤ ∑p:T,Module.finrank F (k3F F K Δ s ⧸ pQ p.1):=
     Finset.sum_le_sum fun p _=>hdim_Qp p
   _=Module.finrank F (∀p:T,k3F F K Δ s ⧸ pQ p.1):=
     (Module.finrank_pi_fintype F).symm
   _≤Module.finrank F (k3F F K Δ s):=hpi_le_Q
 have hsum_z:(∑p∈T,Module.finrank F (F[X] ⧸ p.asIdeal):ℤ) ≤
   (Module.finrank F (k3F F K Δ s):ℤ):=by exact_mod_cast hsum_le
 linarith
end lx4
end ConstantFieldReduction
end
end ge3
namespace ge3
noncomputable section
open scoped BigOperators Classical Polynomial
open ge2 IsDedekindDomain
section ConstantFieldReduction
variable(F K:Type*)[Field F][Field K][Algebra F K]
variable[Algebra (RatFunc F) K][IsScalarTower F (RatFunc F) K]
variable[Algebra F[X] K][IsScalarTower F[X] (RatFunc F) K][IsScalarTower F F[X] K]
variable[Algebra (k1y F) K][IsScalarTower (k1y F) (RatFunc F) K]
variable[IsScalarTower F (k1y F) K]
variable[FiniteDimensional (RatFunc F) K][Algebra.IsSeparable (RatFunc F) K]
namespace lx4
theorem uan
    {Δ : Divisor F K} (hRR : t92 F K Δ)
    {ι : Type*} [Finite ι] {s : ι → K}
    (base : Fin (Module.finrank (RatFunc F) K) → ι)
    (hs_indep : LinearIndependent (RatFunc F) (s ∘ base))
    (hs_mem : ∀ i, s i ∈ k3Y F K Δ)
    (k : ℕ)
    (T : Finset F)
    (hT : ∀ t₀ ∈ T, ∃ v : HeightOneSpectrum (gfb F K),
      v.asIdeal.under F[X] = Ideal.span ({Polynomial.X - Polynomial.C t₀} : Set F[X]) ∧
      ((∀ i, v.valuation K (s i) < WithZero.exp (Δ (Sum.inl v))) ∨
       (Δ (Sum.inl v) = 0 ∧ 2 ≤ Place.deg F K (Sum.inl v) ∧
         ∀ i, ∃ c : F, v.valuation K (s i - algebraMap F K c) < 1))) :
    2 * (T.card : ℤ) + Divisor.deg F K (gfz F K) +
        2 * (Module.finrank F (t8v F K s k) : ℤ) ≤
      2 * Divisor.deg F K Δ + 2 * (Module.finrank (RatFunc F) K : ℤ) * ((k : ℤ) + 1) := by
  classical
  let mkP : F → HeightOneSpectrum F[X] := fun t₀ =>
    let hirr : Irreducible (Polynomial.X - Polynomial.C t₀) := Polynomial.irreducible_X_sub_C t₀
    ⟨Ideal.span ({Polynomial.X - Polynomial.C t₀} : Set F[X]),
      (PrincipalIdealRing.isMaximal_of_irreducible hirr).isPrime,
      by simp [Polynomial.X_sub_C_ne_zero]⟩
  have hmkP_inj : Function.Injective mkP := fun t₁ t₂ h => by
    have hspan : Ideal.span ({Polynomial.X - Polynomial.C t₁} : Set F[X]) =
        Ideal.span ({Polynomial.X - Polynomial.C t₂} : Set F[X]) := congr_arg HeightOneSpectrum.asIdeal h
    have hmem : Polynomial.X - Polynomial.C t₁ ∈ Ideal.span ({Polynomial.X - Polynomial.C t₂} : Set F[X]) := by
      rw [← hspan]; exact Ideal.subset_span (Set.mem_singleton _)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    have heval := congr_arg (Polynomial.eval t₂) hq
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul,
      sub_self, zero_mul] at heval
    exact (sub_eq_zero.mp heval).symm
  let TP : Finset (HeightOneSpectrum F[X]) := T.image mkP
  have hTP_bad : ∀ p ∈ TP, ∃ y ∈ k2p F K Δ,
      y ∉ k3G F K s ⊔ p.asIdeal • k2p F K Δ := by
    intro p hp
    obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v, hv_under, hcase⟩ := hT t₀ ht₀
    have hv_Xsub : v.valuation K (algebraMap F[X] K (Polynomial.X - Polynomial.C t₀)) < 1 := by
      rw [IsScalarTower.algebraMap_apply F[X] (gfb F K) K, HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_lt_one_iff_mem]
      have hmem : Polynomial.X - Polynomial.C t₀ ∈ v.asIdeal.under F[X] := by
        rw [hv_under]; exact Ideal.subset_span (Set.mem_singleton _)
      exact hmem
    have hv_p_lt : ∀ g ∈ (mkP t₀).asIdeal, v.valuation K (algebraMap F[X] K g) < 1 := by
      intro g hg
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
      rw [map_mul, map_mul]
      have hqv : v.valuation K (algebraMap F[X] K q) ≤ 1 := by
        rw [IsScalarTower.algebraMap_apply F[X] (gfb F K) K]; exact v.valuation_le_one _
      exact (mul_le_mul' le_rfl hqv).trans_lt (by rw [mul_one]; exact hv_Xsub)
    rcases hcase with hdrop | ⟨hΔ0, hdeg2, hresF⟩
    · obtain ⟨π_v, hπv0, hπv_val⟩ := Place.k2j F K (Sum.inl v)
      let y₀ : K := π_v ^ (-Δ (Sum.inl v))
      have hy₀_val : v.valuation K y₀ = WithZero.exp (Δ (Sum.inl v)) := by
        change Place.val F K (Sum.inl v) (π_v ^ (-Δ (Sum.inl v))) = _
        rw [map_zpow₀, hπv_val, ← WithZero.exp_zsmul]; simp
      have hbad_fin : { u : HeightOneSpectrum (gfb F K) |
          WithZero.exp (Δ (Sum.inl u)) < u.valuation K y₀ }.Finite := by
        have h1 : { u : HeightOneSpectrum (gfb F K) | 1 < u.valuation K y₀ }.Finite :=
          HeightOneSpectrum.Support.finite (gfb F K) y₀
        have h2 : { u : HeightOneSpectrum (gfb F K) | Δ (Sum.inl u) < 0 }.Finite :=
          Set.Finite.of_finite_image (f := Sum.inl)
            (Δ.support.finite_toSet.subset fun _ ⟨u, hu, heq⟩ =>
              heq ▸ Finsupp.mem_support_iff.mpr (ne_of_lt hu))
            (fun _ _ _ _ h => Sum.inl.inj h)
        refine (h1.union h2).subset fun u hu => ?_
        by_cases hΔ : Δ (Sum.inl u) < 0
        · exact Or.inr hΔ
        · left; push Not at hΔ
          exact lt_of_le_of_lt (show (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (Δ (Sum.inl u)) by
            rw [← WithZero.exp_zero, WithZero.exp_le_exp]; exact hΔ) hu
      let S : Finset (HeightOneSpectrum (gfb F K)) := insert v hbad_fin.toFinset
      let target : S → K := fun u => if u.1 = v then 1 else 0
      let prec : S → ℕ := fun u =>
        if u.1 = v then 1 else (WithZero.log (u.1.valuation K y₀) - Δ (Sum.inl u.1)).toNat
      obtain ⟨z, hz⟩ := k1R (K := K) (R := gfb F K) S target prec
        (fun u => by simp only [target]; split_ifs <;> simp)
      let y : K := algebraMap (gfb F K) K z * y₀
      have hzv : v.valuation K (algebraMap (gfb F K) K z) = 1 := by
        have hsub := hz ⟨v, Finset.mem_insert_self v _⟩
        simp only [target, prec, ↓reduceIte] at hsub
        have hlt1 : v.valuation K (algebraMap (gfb F K) K z - 1) < 1 :=
          hsub.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
        have hrew : algebraMap (gfb F K) K z = 1 + (algebraMap (gfb F K) K z - 1) := by ring
        rw [hrew, Valuation.map_add_of_distinct_val (v.valuation K) (by rw [map_one]; exact ne_of_gt hlt1),
          map_one, max_eq_left (le_of_lt hlt1)]
      have hy_val_v : v.valuation K y = WithZero.exp (Δ (Sum.inl v)) := by
        rw [map_mul, hzv, one_mul, hy₀_val]
      have hy_mem : y ∈ k2p F K Δ := by
        intro u
        by_cases huv : u = v
        · subst huv; exact le_of_eq hy_val_v
        · by_cases hu_bad : WithZero.exp (Δ (Sum.inl u)) < u.valuation K y₀
          · have hzu := hz ⟨u, Finset.mem_insert_of_mem (hbad_fin.mem_toFinset.mpr hu_bad)⟩
            simp only [target, prec, huv, ↓reduceIte, sub_zero] at hzu
            have hu_ne : u.valuation K y₀ ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hu_bad)
            rw [map_mul]
            calc u.valuation K (algebraMap (gfb F K) K z) * u.valuation K y₀
                ≤ WithZero.exp (-((WithZero.log (u.valuation K y₀) - Δ (Sum.inl u)).toNat : ℤ)) *
                    WithZero.exp (WithZero.log (u.valuation K y₀)) := by
                  rw [WithZero.exp_log hu_ne]; exact mul_le_mul' hzu le_rfl
              _ = WithZero.exp (WithZero.log (u.valuation K y₀) -
                    ((WithZero.log (u.valuation K y₀) - Δ (Sum.inl u)).toNat : ℤ)) := by
                  rw [← WithZero.exp_add]; congr 1; ring
              _ ≤ WithZero.exp (Δ (Sum.inl u)) := by
                  rw [WithZero.exp_le_exp]
                  linarith [Int.self_le_toNat (WithZero.log (u.valuation K y₀) - Δ (Sum.inl u))]
          · push Not at hu_bad
            rw [map_mul]; exact (mul_le_mul' (u.valuation_le_one z) hu_bad).trans (by rw [one_mul])
      refine ⟨y, hy_mem, fun hmem => ?_⟩
      have hlt_all : ∀ w ∈ k3G F K s ⊔ (mkP t₀).asIdeal • k2p F K Δ,
          v.valuation K w < WithZero.exp (Δ (Sum.inl v)) := by
        intro w hw
        obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hw
        refine (Valuation.map_add (v.valuation K) _ _).trans_lt (max_lt ?_ ?_)
        · refine Submodule.span_induction
            (p := fun x _ => v.valuation K x < WithZero.exp (Δ (Sum.inl v))) ?_ ?_ ?_ ?_ hw₁
          · rintro _ ⟨i, rfl⟩; exact hdrop i
          · simp
          · intro a b _ _ ha hb; exact (Valuation.map_add (v.valuation K) _ _).trans_lt (max_lt ha hb)
          · intro f a _ ha
            rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply F[X] (gfb F K) K]
            exact (mul_le_mul' (v.valuation_le_one _) le_rfl).trans_lt (by rw [one_mul]; exact ha)
        · refine Submodule.smul_induction_on hw₂ ?_ ?_
          · intro g hg u hu
            rw [Algebra.smul_def, map_mul]
            have h1 : v.valuation K (algebraMap F[X] K g) ≤ WithZero.exp (-1) :=
              (k4q _).mp (hv_p_lt g hg)
            calc v.valuation K (algebraMap F[X] K g) * v.valuation K u
                ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (Δ (Sum.inl v)) := mul_le_mul' h1 (hu v)
              _ = WithZero.exp (Δ (Sum.inl v) - 1) := by rw [← WithZero.exp_add]; congr 1; ring
              _ < WithZero.exp (Δ (Sum.inl v)) := WithZero.exp_lt_exp.mpr (by omega)
          · intro a b ha hb; exact (Valuation.map_add (v.valuation K) _ _).trans_lt (max_lt ha hb)
      exact (lt_irrefl _) (hy_val_v ▸ hlt_all y hmem)
    · have : v.asIdeal.IsMaximal := v.isMaximal
      let : Field (gfb F K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
      have hnot_surj : ¬ Function.Surjective (algebraMap F (gfb F K ⧸ v.asIdeal)) := fun hsurj => by
        have h := LinearMap.finrank_range_add_finrank_ker (Algebra.linearMap F (gfb F K ⧸ v.asIdeal))
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at h
        change 2 ≤ Module.finrank F (gfb F K ⧸ v.asIdeal) at hdeg2
        omega
      rw [Function.Surjective] at hnot_surj; push Not at hnot_surj
      obtain ⟨q₀, hq₀⟩ := hnot_surj
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q₀
      have hneg_fin : { u : HeightOneSpectrum (gfb F K) | Δ (Sum.inl u) < 0 }.Finite :=
        Set.Finite.of_finite_image (f := Sum.inl)
          (Δ.support.finite_toSet.subset fun _ ⟨u, hu, heq⟩ =>
            heq ▸ Finsupp.mem_support_iff.mpr (ne_of_lt hu))
          (fun _ _ _ _ h => Sum.inl.inj h)
      let S : Finset (HeightOneSpectrum (gfb F K)) := insert v hneg_fin.toFinset
      let target : S → K := fun u => if u.1 = v then 1 else 0
      let prec : S → ℕ := fun u => if u.1 = v then 1 else (-Δ (Sum.inl u.1)).toNat
      obtain ⟨z, hz⟩ := k1R (K := K) (R := gfb F K) S target prec
        (fun u => by simp only [target]; split_ifs <;> simp)
      have hz_sub : z - 1 ∈ v.asIdeal := by
        have h1 := hz ⟨v, Finset.mem_insert_self v _⟩
        simp only [target, prec, ↓reduceIte] at h1
        rw [← map_one (algebraMap (gfb F K) K), ← map_sub,
          HeightOneSpectrum.valuation_of_algebraMap] at h1
        exact (HeightOneSpectrum.intValuation_lt_one_iff_mem v _).mp
          (h1.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega))
      let y : K := algebraMap (gfb F K) K (z * b)
      have hy_mem : y ∈ k2p F K Δ := by
        intro u
        by_cases huv : u = v
        · rw [huv, hΔ0, WithZero.exp_zero]; exact v.valuation_le_one (z * b)
        · by_cases hΔ : Δ (Sum.inl u) < 0
          · have hzu := hz ⟨u, Finset.mem_insert_of_mem (hneg_fin.mem_toFinset.mpr hΔ)⟩
            simp only [target, prec, huv, ↓reduceIte, sub_zero] at hzu
            simp only [y, map_mul]
            calc u.valuation K (algebraMap (gfb F K) K z) * u.valuation K (algebraMap (gfb F K) K b)
                ≤ WithZero.exp (-((-Δ (Sum.inl u)).toNat : ℤ)) * 1 := mul_le_mul' hzu (u.valuation_le_one b)
              _ = WithZero.exp (-((-Δ (Sum.inl u)).toNat : ℤ)) := mul_one _
              _ ≤ WithZero.exp (Δ (Sum.inl u)) := by
                  rw [WithZero.exp_le_exp]; linarith [Int.self_le_toNat (-Δ (Sum.inl u))]
          · push Not at hΔ
            exact (u.valuation_le_one (z * b)).trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; exact hΔ)
      refine ⟨y, hy_mem, fun hmem => ?_⟩
      have hres_all : ∀ w ∈ k3G F K s ⊔ (mkP t₀).asIdeal • k2p F K Δ,
          ∃ c : F, v.valuation K (w - algebraMap F K c) < 1 := by
        intro w hw
        obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hw
        have hw₁_res : ∃ c : F, v.valuation K (w₁ - algebraMap F K c) < 1 := by
          refine Submodule.span_induction
            (p := fun x _ => ∃ c : F, v.valuation K (x - algebraMap F K c) < 1) ?_ ?_ ?_ ?_ hw₁
          · rintro _ ⟨i, rfl⟩; exact hresF i
          · exact ⟨0, by simp⟩
          · rintro a₁ a₂ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
            refine ⟨c₁ + c₂, ?_⟩
            have hrew : (a₁ + a₂) - algebraMap F K (c₁ + c₂) =
                (a₁ - algebraMap F K c₁) + (a₂ - algebraMap F K c₂) := by rw [map_add]; ring
            rw [hrew]; exact (Valuation.map_add (v.valuation K) _ _).trans_lt (max_lt hc₁ hc₂)
          · rintro f a ha_mem ⟨c, hc⟩
            refine ⟨f.eval t₀ * c, ?_⟩
            obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (show (f - Polynomial.C (f.eval t₀)).IsRoot t₀ by simp)
            have ha_le1 : v.valuation K a ≤ 1 := by
              have := k3H F K hs_mem ha_mem v
              simpa [hΔ0] using this
            have hrew : f • a - algebraMap F K (f.eval t₀ * c) =
                algebraMap F[X] K (f - Polynomial.C (f.eval t₀)) * a +
                algebraMap F K (f.eval t₀) * (a - algebraMap F K c) := by
              rw [Algebra.smul_def, map_sub, map_mul, IsScalarTower.algebraMap_apply F F[X] K]
              change algebraMap F[X] K f * a - algebraMap F[X] K (Polynomial.C (f.eval t₀)) * algebraMap F K c =
                (algebraMap F[X] K f - algebraMap F[X] K (Polynomial.C (f.eval t₀))) * a +
                algebraMap F[X] K (Polynomial.C (f.eval t₀)) * (a - algebraMap F K c)
              ring
            rw [hrew]
            refine (Valuation.map_add (v.valuation K) _ _).trans_lt (max_lt ?_ ?_)
            · rw [hq, map_mul, map_mul, map_mul]
              have hq_le : v.valuation K (algebraMap F[X] K q) ≤ 1 := by
                rw [IsScalarTower.algebraMap_apply F[X] (gfb F K) K]; exact v.valuation_le_one _
              exact (mul_le_mul' (mul_le_mul' le_rfl hq_le) ha_le1).trans_lt (by simpa using hv_Xsub)
            · rw [map_mul]
              have hc_le : v.valuation K (algebraMap F K (f.eval t₀)) ≤ 1 := by
                rw [IsScalarTower.algebraMap_apply F (gfb F K) K]; exact v.valuation_le_one _
              exact (mul_le_mul' hc_le le_rfl).trans_lt (by rw [one_mul]; exact hc)
        have hw₂_lt : v.valuation K w₂ < 1 := by
          refine Submodule.smul_induction_on hw₂ ?_ ?_
          · intro g hg u hu
            rw [Algebra.smul_def, map_mul]
            have hu1 : v.valuation K u ≤ 1 := by simpa [hΔ0] using hu v
            exact (mul_le_mul' le_rfl hu1).trans_lt (by rw [mul_one]; exact hv_p_lt g hg)
          · intro a b ha hb; exact (Valuation.map_add (v.valuation K) _ _).trans_lt (max_lt ha hb)
        obtain ⟨c, hc⟩ := hw₁_res
        refine ⟨c, ?_⟩
        have hrew : (w₁ + w₂) - algebraMap F K c = (w₁ - algebraMap F K c) + w₂ := by ring
        rw [hrew]; exact (Valuation.map_add (v.valuation K) _ _).trans_lt (max_lt hc hw₂_lt)
      obtain ⟨c, hc⟩ := hres_all y hmem
      have hmem_v : z * b - algebraMap F (gfb F K) c ∈ v.asIdeal := by
        rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem,
          ← HeightOneSpectrum.valuation_of_algebraMap (K := K)]
        change v.valuation K (algebraMap (gfb F K) K (z * b - algebraMap F (gfb F K) c)) < 1
        rw [map_sub, ← IsScalarTower.algebraMap_apply F (gfb F K) K]; exact hc
      apply hq₀ c
      have h1 : Ideal.Quotient.mk v.asIdeal (z * b) = algebraMap F (gfb F K ⧸ v.asIdeal) c := by
        rw [← sub_eq_zero]
        change Ideal.Quotient.mk v.asIdeal (z * b) - Ideal.Quotient.mk v.asIdeal (algebraMap F (gfb F K) c) = 0
        rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact hmem_v
      have h2 : Ideal.Quotient.mk v.asIdeal (z * b) = Ideal.Quotient.mk v.asIdeal b := by
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        have : z * b - b = (z - 1) * b := by ring
        rw [this]; exact Ideal.mul_mem_right b _ hz_sub
      exact h1.symm.trans h2
  have hbound := uak F K hRR base hs_indep hs_mem k TP hTP_bad
  have hsum_eq : (∑ p ∈ TP, Module.finrank F (F[X] ⧸ p.asIdeal) : ℤ) = (T.card : ℤ) := by
    rw [Finset.sum_image (fun a _ b _ h => hmkP_inj h)]
    have h1 : ∀ t₀ ∈ T, Module.finrank F (F[X] ⧸ (mkP t₀).asIdeal) = 1 := fun t₀ _ => by
      change Module.finrank F (F[X] ⧸ Ideal.span ({Polynomial.X - Polynomial.C t₀} : Set F[X])) = 1
      rw [k2w F (Polynomial.irreducible_X_sub_C t₀),
        Polynomial.natDegree_X_sub_C]
    rw [← Nat.cast_sum, Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum_eq] at hbound
  exact hbound
end lx4
end ConstantFieldReduction
end
end ge3
namespace ge3
noncomputable section
open scoped BigOperators Classical Polynomial
open ge2 IsDedekindDomain
section ConstantFieldReduction
variable(F K:Type*)[Field F][Field K][Algebra F K]
variable[Algebra (RatFunc F) K][IsScalarTower F (RatFunc F) K]
variable[Algebra F[X] K][IsScalarTower F[X] (RatFunc F) K][IsScalarTower F F[X] K]
variable[Algebra (k1y F) K][IsScalarTower (k1y F) (RatFunc F) K]
variable[IsScalarTower F (k1y F) K]
variable[FiniteDimensional (RatFunc F) K][Algebra.IsSeparable (RatFunc F) K]
namespace lx4
theorem t94
  {Δ:Divisor F K}
  {ι:Type*} [Finite ι]{s:ι→K}
  (base:Fin (Module.finrank (RatFunc F) K)→ι)
  (hs_indep:LinearIndependent (RatFunc F) (s ∘ base))
  (hs_mem:∀i,s i∈k3Y F K Δ)
  (k:ℕ)
  (T:Finset F)
  (hT:∀t₀∈T, ∃v:HeightOneSpectrum (gfb F K),
   v.asIdeal.under F[X]=Ideal.span ({Polynomial.X-Polynomial.C t₀}:Set F[X]) ∧
   ((∀i,v.valuation K (s i)<WithZero.exp (Δ (Sum.inl v))) ∨
    (Δ (Sum.inl v)=0∧2≤Place.deg F K (Sum.inl v) ∧
     ∀i, ∃c:F,v.valuation K (s i-algebraMap F K c)<1))):
  2*(T.card:ℤ)+Divisor.deg F K (gfz F K) +
    2*(Module.finrank F (t8v F K s k):ℤ) ≤
   2*Divisor.deg F K Δ+2*(Module.finrank (RatFunc F) K:ℤ)*((k:ℤ)+1):=by
 exact uan F K (t93 F K Δ) base hs_indep hs_mem k T hT
theorem t95
  (_htame:ringChar F=0∨Module.finrank (RatFunc F) K<ringChar F)
  {Δ:Divisor F K}
  {ι:Type*} [Finite ι]{s:ι→K}
  (base:Fin (Module.finrank (RatFunc F) K)→ι)
  (hs_indep:LinearIndependent (RatFunc F) (s ∘ base))
  (hs_mem:∀i,s i∈k3Y F K Δ)
  (k:ℕ)
  (T:Finset F)
  (hT:∀t₀∈T, ∃v:HeightOneSpectrum (gfb F K),
   v.asIdeal.under F[X]=Ideal.span ({Polynomial.X-Polynomial.C t₀}:Set F[X]) ∧
   ((∀i,v.valuation K (s i)<WithZero.exp (Δ (Sum.inl v))) ∨
    (Δ (Sum.inl v)=0∧2≤Place.deg F K (Sum.inl v) ∧
     ∀i, ∃c:F,v.valuation K (s i-algebraMap F K c)<1))):
  2*(T.card:ℤ)+Divisor.deg F K (gfz F K) +
    2*(Module.finrank F (t8v F K s k):ℤ) ≤
   2*Divisor.deg F K Δ+2*(Module.finrank (RatFunc F) K:ℤ)*((k:ℤ)+1):=by
 exact t94 F K base hs_indep hs_mem k T hT
theorem t8s
  {Δ:Divisor F K}
  {ι:Type*} [Finite ι]{s:ι→K}
  (hs_span:Submodule.span (RatFunc F) (Set.range s)= ⊤)
  (hs_mem:∀i,s i∈k3Y F K Δ)
  (k:ℕ)
  (T:Finset F)
  (hT:∀t₀∈T, ∃v:HeightOneSpectrum (gfb F K),
   v.asIdeal.under F[X]=Ideal.span ({Polynomial.X-Polynomial.C t₀}:Set F[X]) ∧
   ((∀i,v.valuation K (s i)<WithZero.exp (Δ (Sum.inl v))) ∨
    (Δ (Sum.inl v)=0∧2≤Place.deg F K (Sum.inl v) ∧
     ∀i, ∃c:F,v.valuation K (s i-algebraMap F K c)<1))):
  2*(T.card:ℤ)+Divisor.deg F K (gfz F K) +
    2*(Module.finrank F (t8v F K s k):ℤ) ≤
   2*Divisor.deg F K Δ+2*(Module.finrank (RatFunc F) K:ℤ)*((k:ℤ)+1):=by
 obtain⟨b,hb_sub,lar,hb_li⟩:=exists_linearIndependent (RatFunc F) (Set.range s)
 let b_basis:Module.Basis b (RatFunc F) K:=
  Module.Basis.mk hb_li (by rw[Subtype.range_coe_subtype,Set.ofPred_mem_eq,lar,hs_span])
 have:Finite b:=Module.Finite.finite_basis b_basis
 let:Fintype b:=Fintype.ofFinite b
 have hcard:Fintype.card b=Module.finrank (RatFunc F) K:=
  (Module.finrank_eq_card_basis b_basis).symm
 let e:Fin (Module.finrank (RatFunc F) K) ≃ b:=(Fintype.equivFinOfCardEq hcard).symm
 have hex:∀j:Fin (Module.finrank (RatFunc F) K), ∃i,s i=(e j:K):=
  fun j=>hb_sub (e j).2
 choose base hbase using hex
 have heq:s ∘ base=fun j=>(e j:K):=funext hbase
 apply t94 F K base _ hs_mem k T hT
 rw[heq]
 exact hb_li.comp e e.injective
end lx4
end ConstantFieldReduction
end
end ge3
end
section
/- Derived from the revised 71.20 window proof in RevisedSky012/013.
   All old declarations are retained. -/
namespace a6I.aae
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical Polynomial
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW gfh
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6J.a6M (p σ)
open bd8.bd9 (ge8 dTi ge9)
open ahk.Shift
variable(W:aj0){C:Ideal bdH}{D:ℕ}
def t8t(hC:Witness C D):
  ↥(agu hC W.aFk)→ ge4 L (ge1 C hC):=
 fun i=>toFX L (ge1 C hC) i.val
def gfw(hC:Witness C D)(τ:ℕ):ℤ:=
 (Module.finrank (RatFunc L) (lx4.t8v (RatFunc L) (ge4 L (ge1 C hC))
  (t8t W hC) (τ-1)):ℤ) -
  Module.finrank (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))*(τ:ℤ)
theorem t8u(hC:Witness C D)(hs:gdA C W.front):
  Submodule.span (RatFunc (RatFunc L)) (Set.range (t8t W hC))= ⊤ := by
 rw[eq_top_iff,←r6c W hs hC (show W.gdG W.aFk from rfl)]
 apply Submodule.span_mono
 intro x hx
 obtain⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
 exact⟨⟨a,ha⟩,rfl⟩
theorem gfx(hC:Witness C D)(hs:gdA C W.front)(τ:ℕ):
  0≤gfw W hC τ:=by
 have h:=(Nat.mul_le_mul_left _ (show τ≤τ-1+1 by omega)).trans
  (t7V (t8t W hC) (t8u W hC hs) (τ-1))
 unfold gfw
 exact sub_nonneg.mpr (by exact_mod_cast h)
lemma gfO(τ:ℕ)(hτ:0<τ)(M:Curve.Model)(jet:K→Fin 4→dVZ)(hs:gdA C W.front)
   (hC:Witness C D)
  (Γ_C:Finset K)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC))
   (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
    (gft (MvPolynomial.aeval (jet γ) p)))<1):
  let Γ_miss:=Γ_C.filter fun γ=>
   Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))≠1
  2*(Γ_miss.card:ℤ) +
   Divisor.deg (RatFunc L) (ge4 L (ge1 C hC))
    (gfz (RatFunc L) (ge4 L (ge1 C hC))) ≤
   2*(W.weight hC-gfw W hC τ):=by
 dsimp only
 let f:=t8t W hC
 have hs':Submodule.span (RatFunc (RatFunc L)) (Set.range f)= ⊤ := t8u W hC hs
 have hs_exp:∀i, ∃e∈W.support,
   f i=gfC hC (MvPolynomial.monomial e (1:dVZ)):=by
  intro i
  obtain⟨p,hp,he⟩:=Finset.mem_image.mp (Finset.mem_filter.mp i.2).1
  obtain⟨e,hu,rfl⟩:=Finset.mem_image.mp hp
  exact⟨e,W.finite.mem_toFinset.mp hu,congrArg (toFX L (ge1 C hC)) he.symm⟩
 have hmem:∀i,f i∈k3Y (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):=by
  intro i
  obtain⟨e,he,heq⟩:=hs_exp i
  rw[heq]
  exact mzU hC he
 let Γ_miss:=Γ_C.filter fun γ=>
  Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))≠1
 let mkZ:K→RatFunc L:=fun γ=>RatFunc.C (algebraMap K L (M.label γ))
 have hmkZ_inj:Function.Injective mkZ:=fun γ₁ γ₂ h=>by
  have h1:Polynomial.C (algebraMap K L (M.label γ₁)) =
    Polynomial.C (algebraMap K L (M.label γ₂)):=
   IsFractionRing.injective L[X] (RatFunc L) h
  have h2:M.label γ₁=M.label γ₂:=(algebraMap K L).injective (Polynomial.C_injective h1)
  unfold Curve.Model.label at h2
  exact sub_left_inj.mp h2
 let T_miss:Finset (RatFunc L):=Γ_miss.image mkZ
 have hT_card:T_miss.card=Γ_miss.card:=Finset.card_image_of_injective _ hmkZ_inj
 have hbound:=lx4.t8s
  (RatFunc L) (ge4 L (ge1 C hC)) hs' hmem (τ-1) T_miss (by
   intro t₀ ht₀
   obtain⟨γ,hγm,rfl⟩:=Finset.mem_image.mp ht₀
   have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγm).1
   have hdeg_ne1:Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))≠1:=
    (Finset.mem_filter.mp hγm).2
   refine⟨v_of γ,hv_under γ hγC, ?_⟩
   have hΔ_nn:0≤W.pole hC (Sum.inl (v_of γ)):=mz2 hC _ _
   by_cases hΔ0:W.pole hC (Sum.inl (v_of γ))=0
   · right
     refine⟨hΔ0, ?_,fun i=> ?_⟩
     · have:=Place.deg_pos (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ));omega
     · obtain⟨e,_,hs_eq⟩:=hs_exp i
       refine⟨gft
        (MvPolynomial.aeval (jet γ) (MvPolynomial.monomial e (1:dVZ))), ?_⟩
       rw[hs_eq];exact hv_lt γ hγC (MvPolynomial.monomial e 1)
   · left
     intro i
     obtain⟨e,_,hs_eq⟩:=hs_exp i
     rw[hs_eq]
     exact(hv_le γ hγC (MvPolynomial.monomial e 1)).trans_lt
      (by rw[←WithZero.exp_zero,WithZero.exp_lt_exp];omega))
 rw[hT_card,Nat.cast_sub hτ,Nat.cast_one,sub_add_cancel] at hbound
 unfold aj0.weight gfw
 dsimp only[f,Γ_miss] at hbound
 linarith only[hbound]
end
end a6I.aae
end
section
/- Derived from the revised 71.20 window proof in RevisedSky012/013.
   All old declarations are retained. -/
namespace a6I.aae
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical Polynomial
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW gfh
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6J.a6M (p σ)
open bd8.bd9 (ge8 dTi ge9)
open a6I.Curve (Model Family gfG gf6 gf5)
open bd8.bd9 (gf4)
variable(W:aj0){C:Ideal bdH}{D:ℕ}
lemma t8w(τ:ℕ)(hτ:0<τ)(M:Model)(jet:K→Fin 4→dVZ)
  (h₃:∀γ,jet γ 3=algebraMap L[X] dVZ (Polynomial.C (algebraMap K L (M.label γ))))
  (L0:dTg)(hC:Witness C D)(hs:gdA C W.front)
  (heps:1000000*gf4 178276 (131071+M.gfZ.toNat) L0≤29*129*bb9)
  (hG_pos:0<Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC))))
  (Γ_C:Finset K)
  (hprep:gff W jet Γ_C (bd8.bd9.gf4 178276 (131071+M.gfZ.toNat) L0))
  (hΓ_vanish:∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (jet γ) f=0)
  (v_of:K→IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))))
  (hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]))
  (hv_le:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1)
  (hv_lt:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC))
   (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
    (gft (MvPolynomial.aeval (jet γ) p)))<1):
  (Γ_C.card:ℚ)≤89/10 *
   max ((W.weight hC:ℚ)-(gfw W hC τ:ℚ))
     (941/1000*(W.weight hC:ℚ)-248/1000*(gfw W hC τ:ℚ)):=by
 let k_deg:ℕ:=131071+M.gfZ.toNat
 have ha_pos_z:1≤Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):=
  W.weight_pos hC
 let a:ℕ:=(Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC)).toNat
 have ha_cast:(a:ℤ)=Divisor.deg (RatFunc L) (ge4 L (ge1 C hC)) (W.pole hC):=
  Int.toNat_of_nonneg (by omega)
 have ha_pos:1≤a:=by omega
 obtain⟨Q,amJ,hfactor⟩:=hprep
 let S_fin:=agu hC Q
 have hne_S:S_fin.Nonempty:=gfW W hC amJ
 have h0_S:∀m∈S_fin,m≠0:=fun _ hm=>gfV hC Q hm
 have hmiss_bound:=gfO W τ hτ M jet hs hC Γ_C v_of hv_under hv_le hv_lt
 obtain⟨hb0_nn,hG_le⟩:=gfU W hs hC amJ
 let S_fin_sw:Finset (gfr L (ge1 C hC)):=S_fin
 let hneZ:(S_fin_sw.image (toFX L (gfr L (ge1 C hC)))).Nonempty:=hne_S.image _
 let Δ_Z:=gfQ (RatFunc L) (ge5 L (ge1 C hC))
  (S_fin_sw.image (toFX L (gfr L (ge1 C hC)))) hneZ
 let b_0:ℕ:=(Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z).toNat
 have hb0_cast:(b_0:ℤ)=Divisor.deg (RatFunc L) (ge5 L (ge1 C hC)) Δ_Z:=
  Int.toNat_of_nonneg hb0_nn
 let Γ_rat:Finset K:=Γ_C.filter fun γ=>
  Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))=1
 let Γ_miss:Finset K:=Γ_C.filter fun γ=>
  Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))≠1
 have hcard_split:Γ_rat.card+Γ_miss.card=Γ_C.card:=
  Finset.card_filter_add_card_filter_not _
 obtain⟨S,_,hnef,hAA,hBB,hAB_eq,_,_,hRA_eq,hRB_eq,hnoX,hnoZ⟩:=
  gfE (C:=L) (K:=ge1 C hC) (ge1.ggg C hC)
 have hAB_pos:0< inter S (gfo.gf0 S) (gfo.gf1 S):=by
  rw[hAB_eq,ge1.gfH C hC];have:=hC.deg_pos;omega
 have hG_S_pos:0< inter S (gfB S) (gfo.gf1 S):=by
  rw[hRB_eq];exact hG_pos
 have hDA_le:inter S (gfP S S_fin hne_S) (gfo.gf0 S)≤(a:ℤ):=by
  rw[gfR S hnoX S_fin hne_S,
   gfX W hC amJ,ha_cast]
 have hDB_eq:inter S (gfP S S_fin hne_S) (gfo.gf1 S)=(b_0:ℤ):=by
  rw[gfS S hnoZ S_fin hne_S];exact hb0_cast.symm
 have hG_S_le:inter S (gfB S) (gfo.gf1 S)≤2*(b_0:ℤ):=by
  rw[hRB_eq,hb0_cast];exact hG_le
 have hcredit:=gfx W hC hs τ
 have hRA_nn:0≤Divisor.deg (RatFunc L) (ge4 L (ge1 C hC))
   (gfz (RatFunc L) (ge4 L (ge1 C hC))):=by
  unfold Divisor.deg
  rw[Finsupp.sum]
  exact Finset.sum_nonneg fun P _=>
   mul_nonneg (gfA (RatFunc L) (ge4 L (ge1 C hC)) P) (Nat.cast_nonneg _)
 let b:=(W.weight hC-gfw W hC τ).toNat
 have hb_cast:(b:ℤ)=W.weight hC-gfw W hC τ:=
  Int.toNat_of_nonneg (by omega)
 have hmiss_S:2*(Γ_miss.card:ℤ) +
   inter S (gfB S) (gfo.gf0 S)≤2*(b:ℤ):=by
  rw[hRA_eq,hb_cast]
  exact hmiss_bound
 let z_of:K→ L:=fun γ=>algebraMap K L (M.label γ)
 have hz_inj:Set.InjOn z_of Γ_rat:=fun γ₁ _ γ₂ _ h=>by
  have hlbl:M.label γ₁=M.label γ₂:=(algebraMap K L).injective h
  unfold Model.label at hlbl
  exact sub_left_inj.mp hlbl
 let C_pair:K→{ D:S.toProjModel.gfg // ge6 S D }:=fun γ=>
  (gfJ S hnoX).symm (Sum.inl (v_of γ))
 let C_i:K→ S.toProjModel.gfg:=fun γ=>(C_pair γ).1
 have hG_lift:∀γ∈Γ_rat,ge7 S (z_of γ) (C_i γ):=fun γ hγ=>by
  have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγ).1
  have hdeg1:Place.deg (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))=1:=
   (Finset.mem_filter.mp hγ).2
  constructor
  · rw[gfK S hnoX (C_pair γ),Equiv.apply_symm_apply]
    have hfx_eq:
      toFX L (ge1 C hC) (zk L (ge1 C hC)-algebraMap L (ge1 C hC) (z_of γ)) =
      gfC hC (MvPolynomial.X (3:Fin 4)) -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C (z_of γ)):=by
     rw[map_sub,gfD hC];rfl
    rw[hfx_eq]
    have hlt:=hv_lt γ hγC (MvPolynomial.X (3:Fin 4))
    have h3:gft
      (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R:=dVZ) (3:Fin 4))) =
      RatFunc.C (z_of γ):=by
     rw[MvPolynomial.aeval_X,h₃ γ]
     change gft
      (algebraMap (Polynomial L) dVZ (Polynomial.C (z_of γ)))=RatFunc.C (z_of γ)
     rw[gfu];rfl
    rw[h3] at hlt
    have hne:gfC hC (MvPolynomial.X (3:Fin 4)) -
      algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C (z_of γ))≠0:=by
     rw[gfD hC]
     have hrew:
       algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))
        (RatFunc.X:RatFunc (RatFunc L)) -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (RatFunc.C (z_of γ)) =
       algebraMap (RatFunc (RatFunc L)) (ge4 L (ge1 C hC))
        (RatFunc.X-RatFunc.C (RatFunc.C (z_of γ))):=by
      rw[map_sub];congr 1
     rw[hrew]
     refine(map_ne_zero_iff _
      (gfG (algebraMap (RatFunc (RatFunc L))
       (ge4 L (ge1 C hC))))).mpr ?_
     rw[←RatFunc.algebraMap_X, ←RatFunc.algebraMap_C, ←map_sub]
     exact(map_ne_zero_iff _
      (IsFractionRing.injective (RatFunc L)[X] (RatFunc (RatFunc L)))).mpr
      (Polynomial.X_sub_C_ne_zero (RatFunc.C (z_of γ)))
    change Place.val (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ)) _<1 at hlt
    rw[Place.ggk (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ)) hne,
     ←WithZero.exp_zero,WithZero.exp_lt_exp] at hlt
    omega
  · rw[gfL S hnoX (C_i γ) (C_pair γ).2,
     Equiv.apply_symm_apply,hdeg1];rfl
 have hpoly_lift:∀γ∈Γ_rat, ∃g:L[X],
   (∃m₀∈S_fin, ∃hm₀:m₀∈(C_i γ).1,IsLocalRing.residue (C_i γ).1 ⟨m₀,hm₀⟩≠0) ∧
   (∀m∈S_fin, ∃(q:L[X])(hmC:m∈(C_i γ).1)(hXC:Xk L (ge1 C hC)∈(C_i γ).1),
    q.natDegree≤bd8.bd9.gf4 178276 k_deg L0 ∧
    IsLocalRing.residue (C_i γ).1 ⟨m,hmC⟩ =
     Polynomial.aeval (IsLocalRing.residue (C_i γ).1 ⟨Xk L (ge1 C hC),hXC⟩)
      (g*q)):=by
  intro γ hγ
  have hγC:γ∈Γ_C:=(Finset.mem_filter.mp hγ).1
  obtain⟨g,hfact⟩:=hfactor γ hγC
  refine⟨g, ?_, ?_⟩
  · obtain⟨P_idx,hidx,p,hp_ne,hev_eq⟩:=aj0.gfF amJ hfact
    let m₀:ge1 C hC:=ge1.gfI C hC P_idx
    have hm₀_ne:m₀≠0:=by
     intro h0
     have hmemC:P_idx∈C:=by
      rw[←ge1.gfM C hC,RingHom.mem_ker];exact h0
     have hev0:MvPolynomial.aeval (jet γ) P_idx=0:=hΓ_vanish γ hγC P_idx hmemC
     rw[hev_eq] at hev0
     exact hp_ne ((map_eq_zero_iff _ (IsFractionRing.injective L[X] dVZ)).mp hev0)
    have hm₀_S:m₀∈S_fin:=
     Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hidx,hm₀_ne⟩
    have hx_le:Place.val (RatFunc L) (ge4 L (ge1 C hC))
      (gfJ S hnoX (C_pair γ)) (toFX L (ge1 C hC) m₀)≤1:=by
     rw[Equiv.apply_symm_apply];exact hv_le γ hγC P_idx
    have hx_lt:Place.val (RatFunc L) (ge4 L (ge1 C hC))
      (gfJ S hnoX (C_pair γ))
      (toFX L (ge1 C hC) m₀ -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC)) (algebraMap L[X] (RatFunc L) p))<1:=by
     rw[Equiv.apply_symm_apply]
     have h:=hv_lt γ hγC P_idx
     rw[hev_eq,gfu] at h
     exact h
    obtain⟨hm₀C,hXC,hres⟩:=gf6 S hnoX (C_pair γ) m₀ p hx_le hx_lt
    refine⟨m₀,hm₀_S,hm₀C, ?_⟩
    rw[hres]
    exact gf5 S (C_pair γ) p hp_ne hXC
  · intro m hm
    obtain⟨P_idx,hP_poly,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hm).1
    obtain⟨q,hq_deg,hev_eq⟩:=hfact _ hP_poly
    have hx_le:Place.val (RatFunc L) (ge4 L (ge1 C hC))
      (gfJ S hnoX (C_pair γ))
      (toFX L (ge1 C hC) (ge1.gfI C hC P_idx))≤1:=by
     rw[Equiv.apply_symm_apply]
     exact hv_le γ hγC P_idx
    have hx_lt:Place.val (RatFunc L) (ge4 L (ge1 C hC))
      (gfJ S hnoX (C_pair γ))
      (toFX L (ge1 C hC) (ge1.gfI C hC P_idx) -
       algebraMap (RatFunc L) (ge4 L (ge1 C hC))
        (algebraMap L[X] (RatFunc L) (g*q)))<1:=by
     rw[Equiv.apply_symm_apply]
     have h:=hv_lt γ hγC P_idx
     rw[hev_eq,gfu] at h
     exact h
    obtain⟨hmC,hXC,hres⟩:=
     gf6 S hnoX (C_pair γ) _ (g*q) hx_le hx_lt
    exact⟨q,hmC,hXC,hq_deg,hres⟩
 have hp_pos:0<ringChar L:=by rw[gf7];decide
 have heps_char:1000*gf4 178276 k_deg L0<129*ringChar L:=by
  rw[gf7]
  unfold k_deg
  unfold bb9 at heps ⊢
  omega
 have hcore:=gfv hnoX hnoZ (ge1.ggg C hC) hnef hAA hBB hAB_pos
  hG_S_pos hp_pos S_fin hne_S h0_S a b_0 hDA_le hDB_eq hG_S_le (gf4 178276 k_deg L0)
  heps_char Γ_rat z_of C_i hz_inj hG_lift hpoly_lift b Γ_miss.card (107/100) (by norm_num) hmiss_S
 rw[hcard_split,gf7] at hcore
 change (a:ℤ)=W.weight hC at ha_cast
 have hc:(a:ℚ)=W.weight hC:=by exact_mod_cast ha_cast
 have hd:(b:ℚ)=(W.weight hC:ℚ)-(gfw W hC τ:ℚ):=by exact_mod_cast hb_cast
 have hba:(b:ℚ)≤a:=by exact_mod_cast (show b≤a by omega)
 have he:=hcore.trans (ahk.Shift.t8x _ _ _ (Nat.cast_nonneg _) hba
  (ahk.Shift.t8y heps))
 rw[hc,hd,sub_sub_cancel] at he
 exact he
end
end a6I.aae
end
section
/- Derived from the revised 71.20 window proof in RevisedSky012/013.
   All old declarations are retained. -/
namespace a6I.aae
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical Polynomial
open a6C (L a7X)
open dZX.dZY (hasse2)
open dRo.dTh (bb9 dVZ bdH gdz Poly3Z toPoly3Z)
open bd8.dTf (dTg geX gfj gfk gfy gfl
 ggl)
open bd8.gfi (gfe gf8 ggd gfN gf9
 gga ggb gfY
 ggc gge ggf)
open ge2 ge3 gfm gfn gfo
 gfq ge0 gfs geW gfh
open geU (gf7 gft gfu bcS)
open geV gfa geY geZ
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open a6J.a6M (p σ)
open bd8.bd9 (ge8 dTi ge9)
open a6I.Curve (Model Family ggU)
open bd8.bd9 (gf4)
variable(W:aj0){C:Ideal bdH}{D:ℕ}
theorem t82(τ:ℕ)(hτ:0<τ)(M:Model){Γ:Finset K}
  (F:Family M Γ)(hoh_lo:0≤M.gfZ)(hoh_hi:M.gfZ≤5588)
  (jet:K→Fin 4→dVZ)(h₀:∀γ,jet γ 0 =
   algebraMap L[X] dVZ (a7X (F.scalar γ)))
  (h₃:∀γ,jet γ 3=algebraMap L[X] dVZ (Polynomial.C (algebraMap K L (M.label γ))))
  (L0:dTg)(hC:Witness C D)(hs:gdA C W.front)
  (heps:1000000*gf4 178276 (131071+M.gfZ.toNat) L0≤29*129*bb9)
  (Γ_C:Finset K)(hΓ_sub:Γ_C⊆Γ)
  (hΓ_vanish:∀γ∈Γ_C, ∀f∈C,MvPolynomial.aeval (jet γ) f=0)
  (hprep:Γ_C.card≤1∨gff W jet Γ_C (bd8.bd9.gf4 178276 (131071+M.gfZ.toNat) L0)):
  (Γ_C.card:ℚ)≤89/10*gfy C (1,0,0,0) ∨
  (Γ_C.card:ℚ)≤89/10 *
   max ((W.weight hC:ℚ)-(gfw W hC τ:ℚ))
     (941/1000*(W.weight hC:ℚ)-248/1000*(gfw W hC τ:ℚ)):=by
 let W₀:=aj0.jet (1,0,0,0) (by decide)
 have hw₀:gfy C (1,0,0,0)=(W₀.weight hC:ℚ):=
  aj0.ggV hC (by unfold geX;decide) (by decide)
 by_cases hsmall:Γ_C.card≤1
 · left
   rw[hw₀]
   have hwe:(1:ℚ)≤(W₀.weight hC:ℚ):=by exact_mod_cast W₀.weight_pos hC
   have hc:(Γ_C.card:ℚ)≤1:=by exact_mod_cast hsmall
   linarith only[hc,hwe]
 replace hprep:=hprep.resolve_left hsmall
 have hΓ_empty:Γ_C≠ ∅ := by
  intro hh
  simp[hh] at hsmall
 obtain⟨γ_def,hγ_def⟩:=Finset.nonempty_iff_ne_empty.mpr hΓ_empty
 have hex_place:∀γ∈Γ_C,
   ∃v:IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))),
    v.asIdeal.under (RatFunc L)[X] =
     Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
      Set (RatFunc L)[X]) ∧
    (∀p:bdH,v.valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1) ∧
    (∀p:bdH,v.valuation (ge4 L (ge1 C hC))
     (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
      (gft (MvPolynomial.aeval (jet γ) p)))<1):=
  fun γ hγ=>ggU hC (jet γ) (hΓ_vanish γ hγ)
   (algebraMap K L (M.label γ)) (h₃ γ)
 let v_of:K→IsDedekindDomain.HeightOneSpectrum (gfb (RatFunc L) (ge4 L (ge1 C hC))):=
  fun γ=>if hγ:γ∈Γ_C then (hex_place γ hγ).choose else (hex_place γ_def hγ_def).choose
 have hv_under:∀γ∈Γ_C,(v_of γ).asIdeal.under (RatFunc L)[X] =
   Ideal.span ({Polynomial.X-Polynomial.C (RatFunc.C (algebraMap K L (M.label γ)))}:
    Set (RatFunc L)[X]):=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.1
 have hv_le:∀γ∈Γ_C, ∀p:bdH,
   (v_of γ).valuation (ge4 L (ge1 C hC)) (gfC hC p)≤1:=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.2.1
 have hv_lt:∀γ∈Γ_C, ∀p:bdH,(v_of γ).valuation (ge4 L (ge1 C hC))
   (gfC hC p-algebraMap (RatFunc L) (ge4 L (ge1 C hC))
    (gft (MvPolynomial.aeval (jet γ) p)))<1:=
  fun γ hγ=>by dsimp only[v_of];rw[dite_eq_left hγ];exact(hex_place γ hγ).choose_spec.2.2
 have hG_nn:0≤Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC))):=by
  unfold Divisor.deg;rw[Finsupp.sum]
  exact Finset.sum_nonneg fun P _=>
   mul_nonneg (gfA (RatFunc L) (ge5 L (ge1 C hC)) P) (Nat.cast_nonneg _)
 by_cases hG0:Divisor.deg (RatFunc L) (ge5 L (ge1 C hC))
   (gfz (RatFunc L) (ge5 L (ge1 C hC)))=0
 · have hv_z:∀γ∈Γ_C,Place.val (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))
     (gfC hC (MvPolynomial.X (3:Fin 4)) -
      algebraMap (RatFunc L) (ge4 L (ge1 C hC))
       (RatFunc.C (algebraMap K L (M.label γ))))<1:=fun γ hγ=>by
    have h:=hv_lt γ hγ (MvPolynomial.X (3:Fin 4))
    have h3:gft
      (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R:=dVZ) (3:Fin 4))) =
      RatFunc.C (algebraMap K L (M.label γ)):=by
     rw[MvPolynomial.aeval_X,h₃ γ]
     change gft
      (algebraMap (Polynomial L) dVZ (Polynomial.C (algebraMap K L (M.label γ)))) =
      RatFunc.C (algebraMap K L (M.label γ))
     rw[gfu];rfl
    rw[h3] at h;exact h
   have hv_Y:∀γ∈Γ_C,Place.val (RatFunc L) (ge4 L (ge1 C hC)) (Sum.inl (v_of γ))
     (gfC hC (MvPolynomial.X (0:Fin 4)) -
      algebraMap (RatFunc L) (ge4 L (ge1 C hC))
       (algebraMap L[X] (RatFunc L) (a7X (F.scalar γ))))<1:=fun γ hγ=>by
    have h:=hv_lt γ hγ (MvPolynomial.X (0:Fin 4))
    have h0:gft
      (MvPolynomial.aeval (jet γ) (MvPolynomial.X (R:=dVZ) (0:Fin 4))) =
      algebraMap L[X] (RatFunc L) (a7X (F.scalar γ)):=by
     rw[MvPolynomial.aeval_X,h₀ γ]
     change gft
      (algebraMap (Polynomial L) dVZ (a7X (F.scalar γ)))=_
     exact gfu _
    rw[h0] at h;exact h
   left
   rw[hw₀]
   exact agJ W₀ M F hoh_lo hoh_hi hC hG0 Γ_C hΓ_sub (fun γ=>Sum.inl (v_of γ)) hv_z hv_Y
 right
 exact t8w W τ hτ M jet h₃ L0 hC hs heps
  (lt_of_le_of_ne hG_nn (Ne.symm hG0)) Γ_C hprep hΓ_vanish v_of hv_under hv_le hv_lt
end
end a6I.aae
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open dRo.dTh (bb9 dVZ bdH)
open bd8.bd9 (dTi ge9)
open bd8.dTf (dTg geX gfy)
open Curve aae
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem Input.nzL(τ:ℕ)(hτ:0<τ)(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {k:ℕ}(hk₀:B.natDegree-a≤k)(hk₁:k≤5588)
  (keep:ggT){L0:dTg}{C:Ideal bdH}(hk:Admissible keep L0)
  (hch:geX L0)(hp:1≤L0.1)
  (heps:1000000*bd8.bd9.gf4 178276 (131071+k) L0≤29*129*bb9)
  {D:ℕ}(hC:Witness C D)(hspan:gdA C (Slice L0))
  (hv:∀z∈Γ, ∀f∈C,MvPolynomial.eval (ggX keep g z) f=0):
  (Γ.card:ℚ)≤89/10*gfy C (1,0,0,0) ∨
  (Γ.card:ℚ)≤89/10 *
   max (gfy C L0-(gfw (aj0.jet L0 hp) hC τ:ℚ))
     (941/1000*gfy C L0-248/1000*(gfw (aj0.jet L0 hp) hC τ:ℚ)):=by
 let fam:Family (model r k) t:={
  scalar:=g
  aqL:=fun z hz=>
   { bad:=⟨marks r (g z),h.akt z hz⟩
     ggZ:=by
      right
      have h₀:=h.degree z hz
      simp only[model]
      omega
     gg0:=fun i hi=>(Finset.mem_filter.mp hi).2 }
  distinct:=h.inj }
 have hm:(model r k).gfZ.toNat=k:=by simp[model]
 have hs:0≤(model r k).gfZ:=by simp[model]
 have ht:(model r k).gfZ≤5588:=by
  simp only[model]
  omega
 rw[aj0.ggV hC hch hp]
 refine t82 (aj0.jet L0 hp) τ hτ _ fam hs ht
  (gg1 keep _ fam) (fun _=>rfl) (fun _=>rfl) L0 hC
  (by rwa[aj0.gdH]) (by rwa[hm]) Γ hΓ ?_
  (ggY keep _ fam hs ht L0 hch hp hk Γ hΓ)
 intro z hz f hf
 have hj:gg1 keep _ fam z=ggX keep g z:=by
  simp only[gg1,fam,model,Model.label,sub_zero]
  rfl
 rw[hj]
 exact hv z hz f hf
end a6I
end
end
section
/-! The alternative from the physical sample chart, retaining the gain and the
    same physical witness throughout the expensive branch. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Submodule MvPolynomial baw.baA abk.Geometry
open ahk.Geo ahk.Parameter ahk.avW ahk.Height
open dRo.dTh (bdH Poly3Z gdz)
open bd8.dTf (dTg geX ghQ ghX gfy)
open bd8.bd9 (gf4)
open a6I.aae
open ghP.Curve (ggT Admissible ggX)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
variable{E:Type} [Field E][Algebra Ω E][Algebra dVZ E][IsScalarTower dVZ Ω E]
  [Algebra gdz E][IsScalarTower dVZ gdz E]{y:Fin 3→E}
  {D τ:ℕ}
theorem ghR(W:aj0)(hc:Witness (curve y) D)(τ:ℕ):
  (gfw W hc τ:ℚ)=aaK hc W.aFk τ:=by
 unfold gfw aaK
 push_cast
 rfl
theorem ghW(y:Fin 3→E){F:Set (Fin 3 →₀ ℕ)}{J:Ideal R}
  {f:R →ₐ[Ω] E}(h:dcu Ω y F)(c:Chart J f y)
  (hy:y 0∈gdh.map f.toLinearMap):gfy (curve y) (1,0,0,0)≤mixed J [gdh]:=by
 apply h.cap c (by unfold geX;decide) gdi
 apply ghS
 rw[m6j]
 rintro d (rfl|hd)
 · simp only[MvPolynomial.monomial_zero',map_one]
   exact⟨1,gdi.1,map_one f⟩
 rw[Set.mem_singleton_iff] at hd
 rw[hd,←MvPolynomial.X,MvPolynomial.aeval_X]
 exact hy
variable[Algebra (Generic 1) E][IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]
  [Algebra gdz (Generic 1)][IsScalarTower gdz (Generic 1) E]
  {J:Ideal R}{f:R →ₐ[Ω] E}{c:Ω}{r:I→K}{G F:a5j}{t Γ:Finset K}
  {B V:Polynomial K}{a k:ℕ}{w:K}{u:ggT}{s:dTg}{W:System}
theorem t60(p:Data J f y (ggX u G) Γ)
  (h:a6I.Input r G t B V F a w)(hΓ:Γ⊆t)
  (hFloor:B.natDegree-a≤k)(hTop:k≤5588)
  (hseed:avW.seed E=src E c)(hn:finrank (Generic 1) E<bb9)
  (h0:Transcendental dVZ (y 0))(hτ:0<τ)
  (hk:Admissible u s)(hch:geX s)(hp:1≤ s.1)
  (heps:1000000*gf4 178276 (131071+k) s≤29*129*bb9)
  (hy:∀i,y i=0∨Finsupp.single i 1∈Slice s)
  (hu:y 0∈gdh.map f.toLinearMap)(hU:2*mixed J [gdh]≤mixed J [W])
  (hW:amg W)(hw:∀m∈Slice s,avW.value y m∈W.map f.toLinearMap)
  (hspan:∀q,aeval (R:=Generic 1) y q∈space (Generic 1) y (Slice s)):
  (Γ.card:ℚ)≤6*mixed J [W] ∨
  ∃(D:ℕ) (hc:Witness (curve y) D),
    dcu Ω y (Slice s) ∧
    let δ:=aaK hc (aj0.jet s hp).aFk τ
    10/89*(Γ.card:ℚ)≤ max (mixed J [W]-δ) (941/1000*mixed J [W]-248/1000*δ):=by
 rcases p.alternative hseed hn h0 (ghX ..) (ghQ ..) hy hW hw hspan
  with hl|hr
 · exact .inl hl
 obtain⟨D,hc⟩:=(ghT hr.core).witness
 rcases a6I.Input.nzL τ hτ h hΓ hFloor hTop ⟨u.first,u.second⟩ hk hch hp heps hc hr.gd1 p.evaluation with hs|hs
 · left
   linarith only[hU,hs,ghW y hr p.toChart hu,gdM (Flow.gdW gdi) p.small]
 right
 refine⟨D,hc,hr,?_⟩
 have hA:gfy (curve y) s≤mixed J [W]:=by
  apply hr.cap p.toChart hch hW
  apply ghS
  rw[←ghU]
  rintro _ ⟨m,hm,rfl⟩
  rw[ghV]
  exact hw _ hm
 rw[ghR] at hs
 dsimp only
 refine le_trans (b:=max (gfy (curve y) s-aaK hc (aj0.jet s hp).aFk τ)
  (941/1000*gfy (curve y) s-248/1000*aaK hc (aj0.jet s hp).aFk τ)) ?_ ?_
 · linarith only[hs]
 exact max_le_max (sub_le_sub hA le_rfl) (sub_le_sub
  (mul_le_mul_of_nonneg_left hA (by norm_num:(0:ℚ)≤941/1000)) le_rfl)
end ahk.Shift
end
end
section
/-! The order in S is at most the degree of the projection to the jet plane. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Submodule MvPolynomial Geo Geo.Flow
open baw baw.baA abk.Geometry
open scoped Classical Pointwise
variable{C:Ideal R}{H:R}{n t j:ℕ}
local notation "S₀" => (MvPolynomial.X 3 : R)
def t9Z(n t:ℕ)(z: ↥(aS6 n n 0)×Fin t):=
 tip z.1.val.1 z.1.val.2 z.2.val
theorem t90(n t:ℕ):Function.Injective (t9Z n t):=by
 rintro ⟨⟨⟨a,b⟩,ha⟩,⟨c,hc⟩⟩ ⟨⟨⟨i,j⟩,hi⟩,⟨r,hr⟩⟩ he
 simp[t9Z] at he
 simp[he]
theorem t9X(b:Branch C H)(ht:t≤bbf H)(h₀:0<t)
  (n:ℕ)(hj:t≤j):
  (((aS6 n n 0).card*t:ℕ):ℤ)≤baA.col C
   ((standard (Fin 5) Ω)^j*(frame 1 1)^n):=by
 let A:=(standard (Fin 5) Ω)^j*(frame 1 1)^n
 let ψ:=(Ideal.Quotient.mkₐ Ω C).toLinearMap
 let v:=(basisMonomials (Fin 5) Ω) ∘ t9Z n t
 have hi:LinearIndependent Ω v:=
  (basisMonomials (Fin 5) Ω).linearIndependent.comp _ (t90 n t)
 have hr:LinearIndependent Ω (ψ ∘ v):=by
  rw[Fintype.linearIndependent_iff] at hi ⊢
  intro g hg
  let P:= ∑i,g i•v i
  have hv:P∈C:=by
   rw[←Ideal.Quotient.eq_zero_iff_mem]
   change ψ P=0
   simpa only[P,map_sum,map_smul,Function.comp_apply] using hg
  have hm:∀m∈P.support,m 2=0∧m 4=0∧m 3<t:=by
   intro m hh
   obtain⟨z,_,hz⟩:=Finset.mem_biUnion.mp (support_sum hh)
   change m∈(g z•monomial (t9Z n t z) (1:Ω)).support at hz
   rw[Finset.mem_singleton.mp (support_monomial_subset (support_smul hz))]
   simp[t9Z]
  have h₂:degreeOf 2 P=0:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr
   fun m hh=>(hm m hh).1.le)
  have h₄:degreeOf 4 P=0:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr
   fun m hh=>(hm m hh).2.1.le)
  have h₃:degreeOf 3 P<t:=
   Nat.lt_of_le_pred h₀ (degreeOf_le_iff.mpr fun m hh=>Nat.le_pred_of_lt (hm m hh).2.2)
  have hd:=(b.test P h₂ h₄).mp hv
  have hP:P=0:=by
   by_contra hn
   have hu:=syc 3 hd hn
   change bbf H≤degreeOf 3 P at hu
   omega
  exact hi g hP
 have:Module.Finite Ω (A.map ψ):=
  Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp
   (((ptD (Fin 5) Ω).pow j).mul ((gdo 1 1).pow n)).2).map ψ)
 have hA:Fintype.card (↥(aS6 n n 0)×Fin t)≤finrank Ω (A.map ψ):=by
  apply t72 hr
  rintro ⟨⟨⟨a,b⟩,hm⟩,r⟩
  rw[stair_mem] at hm
  apply Submodule.mem_map_of_mem
  change monomial (tip a b r.val) (1:Ω)∈A
  rw[t5Y,map_one,one_mul,mul_comm]
  have hS:S₀^r.val∈(standard (Fin 5) Ω)^j:=by
   rw[rPD,mem_restrictTotalDegree]
   exact(totalDegree_pow _ _).trans (by rw[totalDegree_X,mul_one];omega)
  exact mul_mem_mul hS (t9Y (by omega))
 rw[Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at hA
 exact Int.ofNat_le.mpr hA
theorem t9W(t:ℕ):
  Coeff (fun n=>(((aS6 n n 0).card*t:ℕ):ℤ)) 2 (t:ℤ):=by
 have eq (i:ℕ):2*(((aS6 i i 0).card*t:ℕ):ℤ) =
   ((i:ℤ)+1)*((i:ℤ)+2)*t:=by
  have e:=t8R (l:=i) le_rfl
  rw[show 2*i+2-i=i+2 by omega] at e
  have h:=congrArg (· * t) e
  rw[Nat.mul_assoc 2] at h
  exact_mod_cast h
 refine⟨0,fun n _=> ?_⟩
 change (((aS6 (n+1+1) (n+1+1) 0).card*t:ℕ):ℤ)-(((aS6 (n+1) (n+1) 0).card*t:ℕ):ℤ) -
  ((((aS6 (n+1) (n+1) 0).card*t:ℕ):ℤ)-(((aS6 n n 0).card*t:ℕ):ℤ))=t
 have e₀:=eq n
 have e₁:=eq (n+1)
 have e₂:=eq (n+1+1)
 push_cast at e₀ e₁ e₂ ⊢
 linarith only[e₀,e₁,e₂]
theorem t8i(b:Branch C H)(hc:gc9 C)(hd:dim C=2):
  (bbf H:ℚ)≤mixed C [frame 1 1,frame 1 1]:=by
 obtain⟨m,hm⟩:=sxx (ptC (Fin 5) Ω) (ptD _ _) (gdo 1 1)
  (u:=0) (v:=2) (I:=C) hd.le
 let j:=m+bbf H
 let f:ℕ→ℤ:=fun n=>baA.col C ((standard (Fin 5) Ω)^j*(frame 1 1)^n)
 have h:Coeff f 2 (symbol C [frame 1 1,frame 1 1]):=
  ⟨m,fun n hn=>hm j n (Nat.le_add_right ..) hn⟩
 have e:=(t9W (bbf H)).compare h
  ⟨0,fun n _=>t9X b le_rfl (gdB b hc) n (Nat.le_add_left ..)⟩
 unfold mixed
 exact_mod_cast e
end ahk.Shift
end
end
section
/-! Both mixed degrees used below equal the same integral projection multiplicity. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Submodule MvPolynomial Geo Geo.Flow
open baw baw.baA abk.Geometry
open scoped Classical Pointwise
variable{C:Ideal R}{H:R}
local notation "P₂" => MvPolynomial (Fin 2) Ω
local notation "π" => (rename svR : P₂ →ₐ[Ω] R)
local notation "L₂" => standard (Fin 2) Ω
local notation "axis" => fun i : Fin 2 => j4Q Ω (MvPolynomial.X i : P₂)
local notation "axisV" => j4Q Ω (MvPolynomial.X (1 : Fin 5) : R)
theorem t9i:frame 1 1≤carry π L₂:=by
 rw[frame,ba8,restrictSupport_eq_span]
 apply span_le.mpr
 rintro _ ⟨m,hm,rfl⟩
 have h₀:m 0+m 1+m 2≤1:=hm.1
 have h₁:m 1+2*m 2≤1:=hm.2.1
 change monomial m (1:Ω)∈_
 rw[t9k m hm,show m 2=0 by omega,pow_zero,mul_one]
 refine⟨MvPolynomial.X 0^m 0*MvPolynomial.X 1^m 1,?_,?_⟩
 · apply(mem_restrictTotalDegree _ 1 _).mpr
   refine(totalDegree_mul _ _).trans ?_
   refine(Nat.add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)).trans ?_
   rw[totalDegree_X,totalDegree_X,mul_one,mul_one]
   omega
 rw[AlgHom.toLinearMap_apply,map_mul,map_pow,map_pow,rename_X,rename_X]
 rfl
theorem ssr(i:Fin 2):
  carry π (axis i)=j4Q Ω (MvPolynomial.X (svR i):R):=by
 simp only[carry,j4Q,Submodule.map_span,Set.image_insert_eq,Set.image_singleton,
  AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply,map_one,rename_X]
theorem t8d(hp:C.IsPrime)(hd:dim C=2)(hc:gc9 C):
  mixed C [frame 1 1,frame 1 1]=mixed C [frame 1 1,gdh]:=by
 have h₀:dim (⊥:Ideal P₂)=2:=(pwB ..).trans (Fintype.card_fin 2)
 have hdim:dim C=dim (C.comap π):=by rw[show C.comap π=⊥ from hc,hd,h₀]
 obtain⟨d,hd',hm⟩:=rPp hp π hdim
 rw[show C.comap π=⊥ from hc] at hm
 have ha:=hm [L₂,L₂] (hEW.replicate (ptD (Fin 2) Ω) 2) h₀.le
 have hb:=hm [axis 0,axis 1] (by simp[hEW];exact⟨m6V _,m6V _⟩) h₀.le
 have h₁:mixed (⊥ : Ideal P₂) [L₂,L₂]=1:=by
  have he:=(agv (⊥ : Ideal P₂) le_rfl).trans ((t9h _).trans affineDegree_bot)
  rw[h₀] at he
  exact he
 rw[List.map_cons,List.map_cons,List.map_nil,h₁,mul_one] at ha
 rw[List.map_cons,List.map_cons,List.map_nil,ssr,ssr] at hb
 change mixed C [gdh,axisV]=(d:ℚ)*mixed (⊥:Ideal P₂) [axis 0,axis 1] at hb
 have hv:=t9l hp hd hc
 change 1≤mixed C [gdh,axisV] at hv
 rw[hb] at hv
 have hh:1≤mixed (⊥:Ideal P₂) [axis 0,axis 1]:=by
  have hpos:0<mixed (⊥:Ideal P₂) [axis 0,axis 1]:=by
   by_contra! ho
   have hu:=mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) d) ho
   linarith only[hv,hu]
  unfold mixed at hpos ⊢
  have hpos':0<symbol (⊥:Ideal P₂) [axis 0,axis 1]:=by exact_mod_cast hpos
  exact_mod_cast (show 1≤ symbol (⊥:Ideal P₂) [axis 0,axis 1] by omega)
 have hu:gdh≤frame 1 1:=t9j (by decide:(0:Fin 5)≤1)
 have hw:axisV≤frame 1 1:=t9j (by decide:(1:Fin 5)≤1)
 have hM:mixed C [frame 1 1,frame 1 1]≤d:=by
  rw[←ha]
  exact replicate_mono (I:=C) (l:=[]) (n:=2) (by simp[hEW]) hd.le
   (gdo ..) (rOX π (ptD ..)) t9i
 apply le_antisymm
 · refine hM.trans ?_
   rw[←one_mul (d:ℚ),mul_comm]
   apply(mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℚ) d)).trans
   rw[←hb,geT hd.le gdi (m6V _)]
   exact hJu (gdW gdi) hd.le (m6V _) (gdo ..) hw
 rw[geT hd.le (gdo ..) gdi]
 exact hJu (gdW (gdo ..)) hd.le gdi (gdo ..) hu
theorem t9m(b:Branch C H)(hp:C.IsPrime)(hd:dim C=2)(hc:gc9 C):
  (bbf H:ℚ)≤mixed C [frame 1 1,frame 1 1] ∧
  mixed C [frame 1 1,frame 1 1]=mixed C [frame 1 1,gdh]:=
 ⟨t8i b hc hd,t8d hp hd hc⟩
end ahk.Shift
end
end
section
/-! Local degree budgets for the polar cut on a surface with full plane projection. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Submodule MvPolynomial Geo Geo.Flow
open baw baw.baA abk.Geometry
open scoped Classical Pointwise
variable{C:Ideal R}{H Q:R}{m n u w:ℚ}{L:List (Ideal R)}
def gdg(C:Ideal R):=mixed C [frame 2 2,gdh]
def gdl(C:Ideal R)(H:R):=gdg C-2*bbf H
def geG(C:Ideal R):=mixed C [frame 2 2,frame 2 2]/2-gdg C
def t8b(C:Ideal R)(H:R)(n:ℚ):=
 (n+bbi H+1)*bbf H+((bbi H:ℚ)+1)*gdl C H/2
def t8c(C:Ideal R)(H:R)(m:ℚ):=
 (m+bbh H+1)*bbf H+((bbh H:ℚ)+1)*gdl C H/2+geG C
def t7K(H:R)(m n:ℚ):=
 ((bbh H:ℚ)-bbi H)*n+((bbi H:ℚ)+1)*m
theorem t8j(b:gc5 C H Q m n)(hc:gc9 C):
  2*mixed C [frame 1 1,frame 1 1]≤gdg C:=by
 rw[t8d b.prime b.size hc]
 exact geM (Z₀:=C) (gdW gdi) b.size.le
theorem gdm(b:gc5 C H Q m n)(hc:gc9 C):
  0≤gdl C H:=by
 unfold gdl
 linarith only[t8j b hc,t8i b.branch hc b.size]
theorem t8k(b:gc5 C H Q m n):
  2*mixed C [frame 2 2,frame 1 1]≤mixed C [frame 2 2,frame 2 2]:=by
 rw[geT b.size.le (gdo ..) (gdo 1 1)]
 exact geM (Z₀:=C) (gdW (gdo 2 2)) b.size.le
theorem gdn(b:gc5 C H Q m n):0≤geG C:=by
 have h:=t8e (C:=C) b.size.le (gdo 2 2)
 rw[geT b.size.le gdi (gdo ..),
   geT b.size.le (gdo 1 1) (gdo ..)] at h
 unfold geG gdg
 linarith only[t8k b,h]
theorem t8f(b:gc5 C H Q m n):
  mixed C [j4Q Ω Q,gdh]≤t8b C H n:=by
 have h:=b.cut.upper b.prime b.size.le le_rfl le_rfl
 unfold t8b gdl gdg
 linarith only[h,mul_le_mul_of_nonneg_left b.value (Nat.cast_nonneg (bbf H))]
theorem t8g(b:gc5 C H Q m n)(hc:gc9 C):
  mixed C [j4Q Ω Q,frame 1 1]≤t8c C H m:=by
 have hx:(1:ℚ)≤bbh H:=by
  rcases b.cut.kind with ⟨_,hx,_⟩ | ⟨_,_,p⟩
  · exact_mod_cast hx
  exact_mod_cast p.vertical.trans_le p.xy
 have h:=b.cut.second b.size.le le_rfl le_rfl
 have h₁:=mul_le_mul_of_nonneg_left (t8j b hc) (sub_nonneg.mpr hx)
 unfold t8c gdl geG gdg
 unfold gdg at h₁
 linarith only[h,h₁,t8k b,mul_le_mul_of_nonneg_left b.jet (Nat.cast_nonneg (bbf H))]
theorem t8h(b:gc5 C H Q m n)(hy:0<bbi H):
  mixed C [j4Q Ω Q,S]≤t7K H m n:=by
 rcases b.cut.kind with ⟨h,_,_⟩ | ⟨_,_,p⟩
 · exact(hy.ne' h).elim
 exact b.agx p
theorem tTP(b:gc5 C H Q m n)(h:Divisor C Q 1 L):
  (L.map fun J=>mixed J [gdh]).sum≤t8b C H n:=
 (h.ptj [gdh] _ (gdW gdi) rfl (m6V _) (subset_span (by simp))).trans (t8f b)
theorem t7L(b:gc5 C H Q m n)(hc:gc9 C)(h:Divisor C Q 1 L):
  (L.map fun J=>mixed J [frame 1 1]).sum≤t8c C H m:=
 (h.ptj [frame 1 1] _ (gdW (gdo ..)) rfl (m6V _) (subset_span (by simp))).trans
  (t8g b hc)
theorem ggM(b:gc5 C H Q m n)(hy:0<bbi H)(h:Divisor C Q 1 L):
  (L.map gdJ).sum≤t7K H m n:=
 (h.ptj [S] _ (gdW geD) rfl (m6V _) (subset_span (by simp))).trans (t8h b hy)
theorem qqP(b:gc5 C H Q m n)(hc:gc9 C)(h:Divisor C Q 1 L)
  (hu:0≤u)(hw:0≤w):
  u*(L.map fun J=>mixed J [gdh]).sum+w*(L.map fun J=>mixed J [frame 1 1]).sum ≤
   (u*(n+bbi H+1)+w*(m+bbh H+1))*bbf H +
   (((bbi H:ℚ)+1)*u+((bbh H:ℚ)+1)*w)*gdl C H/2+w*geG C:=by
 refine(add_le_add (mul_le_mul_of_nonneg_left (tTP b h) hu)
  (mul_le_mul_of_nonneg_left (t7L b hc h) hw)).trans ?_
 unfold t8b t8c
 exact le_of_eq (by ring)
end ahk.Shift
end
end
section
/-! A telescoping square majorant with no integer search. -/
noncomputable section
namespace ahk.Shift
open Finset
theorem t9L(a b t:ℕ):
  40*t*(a-b)+(2*a-(2*b+5*t))^2≤(2*a+5*t-2*b)^2:=by
 by_cases h:a≤b
 · rw[Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le (by omega:2*a≤2*b+5*t)]
   simp
 let x:=a-b
 rw[show 2*a-(2*b+5*t)=2*x-5*t by unfold x;omega,
   show 2*a+5*t-2*b=2*x+5*t by unfold x;omega]
 change 40*t*x+(2*x-5*t)^2≤(2*x+5*t)^2
 rcases le_total (2*x) (5*t) with h'|h'
 · rw[Nat.sub_eq_zero_of_le h']
   have h₁:(40:ℤ)*t*x+(0:ℤ)^2≤(2*(x:ℤ)+5*t)^2:=by
    nlinarith only[sq_nonneg (2*(x:ℤ)-5*t)]
   exact_mod_cast h₁
 have he:=Nat.sub_add_cancel h'
 rw[show 2*x+5*t=2*x-5*t+10*t by omega]
 nlinarith only[congrArg (fun j:ℕ=>20*t*j) he]
theorem t9M(a b t n:ℕ):
  40*t*(∑i∈range n,(a-(b+5*i*t)))+(2*a+5*t-2*(b+5*n*t))^2 ≤
   (2*a+5*t-2*b)^2:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  have h:=t9L a (b+5*n*t) t
  rw[sum_range_succ,mul_add,
   show 2*a+5*t-2*(b+5*(n+1)*t)=2*a-(2*(b+5*n*t)+5*t) by
    rw[mul_add 5 n,add_mul];omega]
  exact le_trans (le_of_eq (add_assoc ..)) ((Nat.add_le_add_left h _).trans ih)
theorem t8V(l w x y t d:ℕ):
  40*t*t8U l w x y t d≤((2*(l+2*w+(x+2*y))+5)*t-2*d)^2:=by
 have h:=(Nat.le_add_right _ _).trans (t9M ((l+2*w+(x+2*y))*t) d t (w+1))
 rw[show(2*(l+2*w+(x+2*y))+5)*t=2*((l+2*w+(x+2*y))*t)+5*t by ring]
 exact h
end ahk.Shift
end
end
section
/-! Verification of two square tests and four affine endpoint tests.
The subscript ₂ denotes a doubled quantity. Rates are not scaled. -/
noncomputable section
namespace ahk.Shift
structure gdx(M₂ i D₂ z R d₂ ρ q b₀ G₂:ℚ):Prop where
 R0:0≤R
 d0:0≤d₂
 r0:0≤ρ
 rq:ρ≤q
 q1:q≤1
 b0:0≤b₀
 z0:0≤z
 start:max (i+5) 0^2≤20*(D₂-d₂)
 finish:max (i+5+2*R) 0^2≤20*D₂
 left:G₂≤d₂
 left':G₂≤(1-q)*M₂+b₀*d₂
 right:G₂≤(1-ρ)*2*z*R
 right':G₂≤(1-q)*M₂+(q-ρ)*2*z*R
variable{M₂ i D₂ z R d₂ ρ q b₀ G₂ t ξ δ P A N:ℚ}
theorem t7N{a:ℚ}(hX:0≤ξ)(hY:ξ≤R*t)(hR:0≤R):
  (max (a*t+2*ξ) 0)^2*R^2 ≤
   R*t*((R*t-ξ)*(max a 0)^2+ξ*(max (a+2*R) 0)^2):=by
 let u:=max a 0
 let v:=max (a+2*R) 0
 have hu:a≤u:=le_max_left _ _
 have hv:a+2*R≤v:=le_max_left _ _
 have hu':0≤u:=le_max_right _ _
 have hv':0≤v:=le_max_right _ _
 have hw:=sub_nonneg.mpr hY
 have h:max (a*t+2*ξ) 0*R≤(R*t-ξ)*u+ξ*v:=by
  rw[max_mul_of_nonneg _ _ hR,zero_mul]
  refine max_le ?_ (add_nonneg (mul_nonneg hw hu') (mul_nonneg hX hv'))
  calc
   _=(R*t-ξ)*a+ξ*(a+2*R):=by ring
   _≤_:=add_le_add (mul_le_mul_of_nonneg_left hu hw) (mul_le_mul_of_nonneg_left hv hX)
 rw[←mul_pow]
 refine(pow_le_pow_left₀ (mul_nonneg (le_max_right _ _) hR) h 2).trans ?_
 exact sub_nonneg.mp (show 0≤R*t*((R*t-ξ)*u^2+ξ*v^2)-((R*t-ξ)*u+ξ*v)^2 by
  rw[show R*t*((R*t-ξ)*u^2+ξ*v^2)-((R*t-ξ)*u+ξ*v)^2=(R*t-ξ)*ξ*(u-v)^2 by ring]
  exact mul_nonneg (mul_nonneg hw hX) (sq_nonneg _))
theorem gdx.aNn(p:gdx M₂ i D₂ z R d₂ ρ q b₀ G₂)
  (ht:0<t)(hX:0≤ξ)(hd:0≤δ)
  (hr:20*t*(D₂*t-2*δ)≤(max ((i+5)*t+2*ξ) 0)^2):
  (R*t-ξ)*d₂≤2*δ*R:=by
 by_cases hY:R*t≤ξ
 · exact(mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hY) p.d0).trans
    (mul_nonneg (by positivity) p.R0)
 have hR:0<R:=pos_of_mul_pos_left (hX.trans_lt (lt_of_not_ge hY)) ht.le
 have hW:=sub_nonneg.mpr (le_of_not_ge hY)
 have h₀:=(mul_le_mul_of_nonneg_right hr (sq_nonneg R)).trans
  (t7N hX (le_of_not_ge hY) p.R0)
 have h₁:=h₀.trans (mul_le_mul_of_nonneg_left
  (add_le_add (mul_le_mul_of_nonneg_left p.start hW) (mul_le_mul_of_nonneg_left p.finish hX))
  (mul_nonneg p.R0 ht.le))
 apply le_of_mul_le_mul_left _ (show 0<20*(R*t) by positivity)
 linarith only[h₁]
private theorem combine{α β g y:ℚ}(hR:0≤R)(ht:0≤t)(hX:0≤ξ)
  (hy:0≤y)(hb:0≤β)(ha:g≤α)(hg:g≤β*R)
  (h:(R*t-ξ)*α≤y*R):g*t≤y+β*ξ:=by
 by_cases hY:R*t≤ξ
 · apply(mul_le_mul_of_nonneg_right hg ht).trans
   rw[mul_assoc]
   exact(mul_le_mul_of_nonneg_left hY hb).trans (le_add_of_nonneg_left hy)
 have hp:0<R:=pos_of_mul_pos_left (hX.trans_lt (lt_of_not_ge hY)) ht
 apply le_of_mul_le_mul_right _ hp
 linarith only[h,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr (le_of_not_ge hY)),
  mul_le_mul_of_nonneg_left hg hX]
theorem gdx.sound(p:gdx M₂ i D₂ z R d₂ ρ q b₀ G₂)
  (ht:0<t)(hX:0≤ξ)(hd:0≤δ)
  (hr:20*t*(D₂*t-2*δ)≤(max ((i+5)*t+2*ξ) 0)^2)
  (hp:M₂*t≤2*P)(hg:z*ξ≤P-A)
  (hn:N≤ max (A-δ) (q*A-b₀*δ)):
  N+ρ*(P-A)≤P-G₂*t/2:=by
 have hc:=p.aNn ht hX hd hr
 have he₁:=sub_nonneg.mpr (p.rq.trans p.q1)
 have he₂:=sub_nonneg.mpr p.rq
 have h₁:=combine p.R0 ht.le hX (show 0≤2*δ by positivity)
  (mul_nonneg (mul_nonneg he₁ (by norm_num:(0:ℚ)≤2)) p.z0) p.left p.right hc
 have h₂:=combine p.R0 ht.le hX (mul_nonneg p.b0 (show 0≤2*δ by positivity))
  (mul_nonneg (mul_nonneg he₂ (by norm_num:(0:ℚ)≤2)) p.z0)
  (sub_le_iff_le_add'.mpr p.left') (sub_le_iff_le_add'.mpr p.right')
  (by linarith only[mul_le_mul_of_nonneg_left hc p.b0])
 rcases le_max_iff.mp hn with h|h
 · linarith only[h,h₁,mul_le_mul_of_nonneg_left hg he₁]
 linarith only[h,h₂,mul_le_mul_of_nonneg_left hg he₂,
  mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr p.q1)]
end ahk.Shift
end
end
section
/-! Pay a projected line through the original sample positions. The vanished
coordinate is masked before evaluation, so no global On assumption is needed
for the projected ideal. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Submodule MvPolynomial baw baw.baA abk.Geometry
open ahk.Geo ahk.Geo.Flow ahk.Parameter ahk.avW
open dRo.dTh (gdz)
open ghP.Curve (ggT ggX)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
variable{J C:Ideal R}{H Q:R}{m n:ℚ}{l w:ℕ}
  {G:a5j}{s:K}{Γ:Finset K}
theorem t9g(hp:J.IsPrime)(hd:dim J=1)(hs:gdy J 3)
  {A:System}(ha:amg A)(hm:carry (mask true) A≤A):
  mixed (apx true J) [A]≤mixed J [A]:=by
 have he:=gdT hp hd hs true
 obtain⟨e,h₀,h⟩:=rPp hp (mask true) (hd.trans he.symm)
 have h₁:=h [A] (gdW ha) he.le
 rw[List.map_cons,List.map_nil] at h₁
 refine(le_mul_of_one_le_left (gdM (gdW ha) he.le)
  (show(1:ℚ)≤e by exact_mod_cast h₀)).trans ?_
 rw[apx,←h₁]
 exact hJu (l:=[]) (by simp[hEW]) hd.le (rOX _ ha) ha hm
theorem t9e(hp:J.IsPrime)(hd:dim J=1)(hs:gdy J 3):
  mixed (apx true J) [gdh]≤mixed J [gdh]:=by
 apply t9g hp hd hs gdi
 unfold gdh carry j4Q
 rw[Submodule.map_span]
 simp[mask]
theorem t9f(hp:J.IsPrime)(hd:dim J=1)(hs:gdy J 3):
  mixed (apx true J) [frame 1 1]≤mixed J [frame 1 1]:=
 t9g hp hd hs (gdo ..) (t9c ..)
theorem gdR(hu:gdy J 0):gdy (apx true J) 0:=by
 intro a ha
 rw[apx,Ideal.mem_comap,mask,map_sub,aeval_X,aeval_C] at ha
 exact hu a ha
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
  [IsScalarTower Ω (Generic 1) E]{f:R →ₐ[Ω] E}
  [Algebra dVZ E][IsScalarTower dVZ Ω E]
  [Algebra gdz E][IsScalarTower dVZ gdz E]
theorem gdS(hf:Fibre (apx true J) f)(hd:dim (apx true J)≤1)
  (hz:On G s J Γ)(hs:avW.seed E=src E (Geo.label s))(l w:ℕ):
  Data (apx true J) f (jet f (pick (gdD true l w)))
   (ggX (pick (gdD true l w)) G) Γ:=by
 let keep:=pick (gdD true l w)
 let P:=fun z i=>aeval (R:=Ω) (point G s z) (mask true (MvPolynomial.X i))
 have he (z):aeval (R:=Ω) (P z)=(aeval (point G s z)).comp (mask true):=by
  ext i
  rw[aeval_X]
  rfl
 have hP:∀i∈Γ, ∀q∈apx true J,aeval (P i) q=0:=by
  intro i hi q hq
  rw[he,AlgHom.comp_apply]
  exact hz i hi _ hq
 have hm (j:Fin 4):mask true (lTu keep s j)=lTu keep s j:=by
  fin_cases j
  · exact aeval_X _ _
  · by_cases hw:1≤w<;>simp[keep,lTu,mask,pick,gdD,hw]
  · simp[keep,lTu,pick,gdD]
  simp[lTu,mask]
 apply Data.t9d hf.acv hd (lTu keep s) _ (t9b s keep)
  (t9a G keep) P hP
 · intro z hz j
   rw[he,AlgHom.comp_apply,hm]
   exact t89 G s z keep j
 intro i
 fin_cases i
 · rfl
 · by_cases h:keep.first=true<;>simp[lTu,avW.coords,jet,h,show pick (gdD true l w)=keep from rfl]
 · by_cases h:keep.second=true<;>simp[lTu,avW.coords,jet,h,show pick (gdD true l w)=keep from rfl]
 exact(hf.shift s).trans hs.symm
variable[Module.Finite (Generic 1) E]
theorem gdU(b:gc5 C H Q m n)(hy:0<bbi H)
  (hp:J.IsPrime)(hd:dim J=1)(hs:gdy J 3)
  (hle:C≤J)(hq:Q∈J)(hf:Fibre (apx true J) f)
  (hl:(l:ℚ)+1=2*m)(hw:(w:ℚ)+1=2*n):
  ∀q,aeval (R:=Generic 1) (jet f (pick (gdD true l w))) q ∈
   space (Generic 1) (jet f (pick (gdD true l w))) (ghP.aae.Slice (gdD true l w)):=by
 obtain⟨A,hA,ha,hx,hf'⟩:=b.branch.over b.prime b.seed
 obtain⟨N,D,p⟩:=b.cut.kind.resolve_left (fun h=>hy.ne' h.1)
 have hb:=b.direct p b.width b.height b.cut.proper hp hd hle hq
 have hbox:Plane.srL (Plane.total A) A.natDegree (finrank (Generic 1) E) m n:=by
  rw[hx,ha,←hf.degree]
  exact⟨hb.one,hb.order,hb.horizontal,hb.vertical,hb.more,(gdK hp hd hs true).trans hb.size⟩
 obtain⟨d,v,hd₀,hv₀,hd₁,hv₁,hfit⟩:=hbox.bio (M:=l+1) (N:=w+1) (by simpa using hl) (by simpa using hw)
 have he:d=l:=by exact_mod_cast (show(d:ℚ)=l by linarith only[hd₁,hl])
 have hv:v≤w:=by exact_mod_cast (show(v:ℚ)≤w by linarith only[hv₁,hw])
 subst d
 have hr:=hfit.span hA (hf.mMP (hle b.branch.mem) b.branch.free hf') (ha.symm ▸ hy)
  (hf.m7E (hle b.graph))
 intro q
 suffices h:Plane.support (Generic 1) (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1)) l v ≤
    space (Generic 1) (jet f (pick (gdD true l w))) (ghP.aae.Slice (gdD true l w)) by
  rw[hr] at h
  exact h mem_top
 apply span_le.mpr
 rintro _ ⟨i,j,hij,hj,rfl⟩
 rw[←map_pow,←map_pow,←map_mul]
 exact t88 f hij (hj.trans hv)
end ahk.Shift
end
end
section
/-! Scaled loss inequality on a projected curve with a genuine rational
parameter degree. The upper bounds x,y may be larger than planeX H,planeY H. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Submodule MvPolynomial Geo Geo.Flow baw baw.baA abk.Geometry
open ahk.avW
open dRo.dTh (gdz bdH)
open a6I.aae
open a6C (L)
open scoped Classical Pointwise
theorem t8T(a b:ℕ):((a-b:ℕ):ℚ)=max ((a:ℚ)-b) 0:=by
 rcases le_total a b with h|h
 · rw[Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]
 rw[Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
theorem t8Y{l w x y t d r j:ℕ}{j₁:ℚ}(hw:w≤l)
  (hr:(w+1)*(2*l+2-w)*t≤2*(r+t8U l w x y t d))(hj:(j:ℚ)≤j₁):
  20*(t:ℚ)*(((w+1:ℚ)*(2*l+2-w)-2*j₁)*t-2*((r:ℚ)-j*(t:ℚ))) ≤
  max ((2*((l:ℚ)+2*w+((x:ℚ)+2*y))+5)*t-2*d) 0^2:=by
 have h₀:=Nat.cast_le (α:=ℚ) |>.mpr (t8V l w x y t d)
 rw[Nat.cast_pow,t8T] at h₀
 push_cast at h₀
 have h₁:=Nat.cast_le (α:=ℚ) |>.mpr hr
 rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega:w≤2*l+2)] at h₁
 push_cast at h₁
 have ht:0≤(t:ℚ):=Nat.cast_nonneg _
 apply le_trans _ h₀
 have h₂:=mul_le_mul_of_nonneg_right hj ht
 linarith only[mul_le_mul_of_nonneg_left h₁ ht,mul_le_mul_of_nonneg_left h₂ ht]
def t8Z(C:Ideal R)(H:R)(n y:ℚ):=
 (n+y+1)*bbf H+(y+1)*gdl C H/2
def t81(C:Ideal R)(H:R)(m x:ℚ):=
 (m+x+1)*bbf H+(x+1)*gdl C H/2+geG C
def total(C:Ideal R)(H:R)(m n x y:ℚ):=
 (2*m-2*n)*t8Z C H n y+(2*n-1)*t81 C H m x
def gdI(J:Ideal R)(m n:ℚ):=
 (2*m-2*n)*mixed J [gdh]+(2*n-1)*mixed J [frame 1 1]
def gdp(m n x y:ℚ):=
 2*(2*m-2*n)*(n+y+1)+(2*n-1)*(2*m+2*x+2)
def aJx(C:Ideal R)(H:R)(J₀:Ideal R)(m n x y:ℚ):=
 2*(t8Z C H n y-mixed J₀ [gdh])+(t81 C H m x-mixed J₀ [frame 1 1])
def shape(m n j₁:ℚ):=2*n*(4*m-2*n+1)-2*j₁
variable{C J J₀:Ideal R}{H P:R}{l w d D:ℕ}{m n x y j₁:ℚ}
  {E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
  [IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]{f:R →ₐ[Ω] E}
  [Algebra dVZ E][IsScalarTower dVZ Ω E][Algebra gdz E]
  [IsScalarTower dVZ gdz E]{c:Ω}{Q:Finset bdH}
theorem t7H(b:gc5 C H P m n)(hc:gc9 C)(h:0≤y):
  (n+y+1)*bbf H≤t8Z C H n y:=by
 exact le_add_of_nonneg_right (div_nonneg
  (mul_nonneg (by linarith only[h]) (gdm b hc)) (by norm_num))
theorem dXU(b:gc5 C H P m n)(hc:gc9 C)(h:0≤x):
  (m+x+1)*bbf H≤t81 C H m x:=by
 unfold t81
 refine le_trans (le_add_of_nonneg_right ?_) (le_add_of_nonneg_right (gdn b))
 exact div_nonneg (mul_nonneg (by linarith only[h]) (gdm b hc)) (by norm_num)
theorem t8X(b:gc5 C H P m n)(hc:gc9 C)
  (hx:(bbh H:ℚ)≤x)(hy:(bbi H:ℚ)≤y)
  (hl:(l:ℚ)+1=2*m)(hw:(w:ℚ)+1=2*n)
  (hd:(d:ℚ)=mixed J₀ [frame 1 1]+2*mixed J₀ [gdh]):
  (2*((l:ℚ)+2*w+((bbh H:ℚ)+2*bbi H))+5)*bbf H-2*d ≤
   ((2*m+4*n-12)+5)*bbf H+2*aJx C H J₀ m n x y:=by
 have h₀:=t7H b hc ((Nat.cast_nonneg _).trans hy)
 have h₁:=dXU b hc ((Nat.cast_nonneg _).trans hx)
 have ht:=Nat.cast_nonneg (α:=ℚ) (bbf H)
 unfold aJx
 linarith only[h₀,h₁,hd,mul_le_mul_of_nonneg_right hx ht,mul_le_mul_of_nonneg_right hy ht,
  congrArg (·*(bbf H:ℚ)) hl,congrArg (·*(bbf H:ℚ)) hw]
theorem t80{A:System}(ha:amg A)(hd:dim J≤1):∃d:ℕ,mixed J [A]=d:=by
 have hh:=sxw (l:=[A]) (I:=J) (gdW ha) hd
 refine⟨(symbol J [A]).toNat,?_⟩
 unfold mixed
 rw[←Int.cast_natCast,Int.toNat_of_nonneg hh]
theorem gdF(b:gc5 C H P m n)(hc:gc9 C)
  (hv:0<bbi H)(hle:C≤J)(hp:J.IsPrime)(hd:dim J=1)
  (hf:Fibre (apx true J) f)(hu:gdy J 0)(hs:gdy J 3)
  (hj:gdJ (apx true J)≤j₁)
  (hx:(bbh H:ℚ)≤x)(hy:(bbi H:ℚ)≤y)
  (hl:(l:ℚ)+1=2*m)(hw:(w:ℚ)+1=2*n)(h₀:1≤w)(h₁:w≤l)
  (hseed:avW.seed E=Parameter.src E c)
  (hready:dcu Ω (jet f (pick (gdD true l w))) (Slice (gdD true l w)))
  (hZ:Witness (avW.curve (jet f (pick (gdD true l w)))) D)
  (hQ:(aj0.jet (gdD true l w) (show 1≤l from h₀.trans h₁)).gdG Q):
  20*(bbf H:ℚ)*(shape m n j₁*bbf H-2*aaK hZ Q (bbf H)) ≤
   max (((2*m+4*n-12)+5)*bbf H+2*aJx C H (apx true J) m n x y) 0^2:=by
 have hdim:=(gdT hp hd hs true).le
 obtain⟨u,hu'⟩:=t80 gdi hdim
 obtain⟨v,hv'⟩:=t80 (gdo 1 1) hdim
 have he:((v+2*u:ℕ):ℚ)=mixed (apx true J) [frame 1 1]+2*mixed (apx true J) [gdh]:=by
  rw[hu',hv'];push_cast;rfl
 have h₂:=t8W b.branch b.prime hc hv hle hp hd (hle b.graph) hf hu hs he.le h₁ h₀ hseed hZ hQ
 have h₃:=t8Y h₁ h₂ ((t7z hready hseed hf hZ).trans hj)
 have h₄:=t8X b hc hx hy hl hw he
 rw[show shape m n j₁=((w:ℚ)+1)*(2*l+2-w)-2*j₁ by
  rw[shape,show 4*m=2*((l:ℚ)+1) by linarith only[hl],←hw];ring]
 exact h₃.trans (pow_le_pow_left₀ (le_max_right _ _) (max_le_max h₄ le_rfl) 2)
end ahk.Shift
end
end
section
/-! Account for both polar mixed degrees before applying the affine tests. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Geo Geo.Flow baw baw.baA abk.Geometry
variable{C J:Ideal R}{H P:R}{m n x y z:ℚ}
theorem t7I(b:gc5 C H P m n)(hc:gc9 C)(hy:(bbi H:ℚ)≤y):
  t8b C H n≤t8Z C H n y:=by
 unfold t8b t8Z
 linarith only[mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg (bbf H)),
  mul_le_mul_of_nonneg_right hy (gdm b hc)]
theorem t7J(b:gc5 C H P m n)(hc:gc9 C)(hx:(bbh H:ℚ)≤x):
  t8c C H m≤t81 C H m x:=by
 unfold t8c t81
 linarith only[mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (bbf H)),
  mul_le_mul_of_nonneg_right hx (gdm b hc)]
theorem t9C(b:gc5 C H P m n)(hc:gc9 C)
  (hp:J.IsPrime)(hd:dim J=1)(hs:gdy J 3)(hle:C≤J)(hq:P∈J)
  (hx:(bbh H:ℚ)≤x)(hy:(bbi H:ℚ)≤y):
  mixed (apx true J) [gdh]≤t8Z C H n y ∧
  mixed (apx true J) [frame 1 1]≤t81 C H m x:=by
 have h {A:System} (ha:amg A):=m7F b.prime b.size b.cut.proper hp hd hle hq
  (gdW ha) rfl (m6V P) (Submodule.subset_span (by simp))
 exact⟨(t9e hp hd hs).trans ((h gdi).trans
  ((t8f b).trans (t7I b hc hy))),
  (t9f hp hd hs).trans ((h (gdo ..)).trans
  ((t8g b hc).trans (t7J b hc hx)))⟩
theorem gdL(b:gc5 C H P m n)(hc:gc9 C)
  (hp:J.IsPrime)(hd:dim J=1)(hs:gdy J 3)(hle:C≤J)(hq:P∈J)
  (hx:(bbh H:ℚ)≤x)(hy:(bbi H:ℚ)≤y)
  (hz:0≤z)(hz₁:2*z≤2*m-2*n)(hz₂:z≤2*n-1):
  0≤aJx C H (apx true J) m n x y ∧
  gdp m n x y*bbf H≤2*total C H m n x y ∧
  z*aJx C H (apx true J) m n x y≤total C H m n x y-gdI (apx true J) m n:=by
 obtain⟨hU,hV⟩:=t9C b hc hp hd hs hle hq hx hy
 unfold aJx gdp total gdI
 refine⟨by linarith only[hU,hV],?_,?_⟩
 · have hu:=t7H b hc ((Nat.cast_nonneg _).trans hy)
   have hv:=dXU b hc ((Nat.cast_nonneg _).trans hx)
   linarith only[mul_le_mul_of_nonneg_left hu (show 0≤2*m-2*n by linarith only[hz,hz₁]),
    mul_le_mul_of_nonneg_left hv (hz.trans hz₂)]
 linarith only[mul_le_mul_of_nonneg_right hz₁ (sub_nonneg.mpr hU),
  mul_le_mul_of_nonneg_right hz₂ (sub_nonneg.mpr hV)]
theorem a5h(C:Ideal R)(H:R)(m n x y:ℚ):
  total C H m n x y =
   gdp m n x y*bbf H/2+((y+1)*(2*m-2*n)+(x+1)*(2*n-1))*gdl C H/2 +
   (2*n-1)*geG C:=by
 unfold total gdp t8Z t81
 ring
theorem gib(hp:J.IsPrime)(hd:dim J=1)(hs:gdy J 3)
  (hm:n≤m)(hn:1≤2*n):gdI (apx true J) m n≤gdI J m n:=
 add_le_add (mul_le_mul_of_nonneg_left (t9e hp hd hs) (by linarith))
  (mul_le_mul_of_nonneg_left (t9f hp hd hs) (by linarith))
theorem gdY{l w:ℕ}(hd:dim J≤1)
  (hw:w≤l)(hl:(l:ℚ)+1=2*m)(hv:(w:ℚ)+1=2*n):
  mixed J [aBV l w 0 0]=gdI J m n:=by
 rw[rQM (l:=[]) (by simp[hEW]) hd hw]
 simp only[Nat.cast_zero,zero_mul,add_zero]
 unfold gdI
 rw[←hl,←hv]
 ring
theorem gd2{l w:ℕ}(hd:dim J≤1)
  (h:2≤l)(hl:(l:ℚ)+1=2*m)(hv:(w:ℚ)+1=2*n):
  2*mixed J [gdh]≤gdI J m n:=by
 have hu:=gdM (gdW gdi) hd
 have hℓ:(2:ℚ)≤l:=by exact_mod_cast h
 unfold gdI
 rw[←hl,←hv]
 linarith only[mul_le_mul_of_nonneg_right hℓ hu,
  mul_le_mul_of_nonneg_left (m7O hd) (Nat.cast_nonneg w)]
end ahk.Shift
end
end
section
/-! Single-curve pricing on a proper polar component, using the actual
    s20shearE packet and a certificate made entirely of rational numbers. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Submodule MvPolynomial Geo Geo.Flow baw baw.baA abk.Geometry
open ahk.Parameter ahk.avW
open dRo.dTh (gdz bdH)
open a6I.aae
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
variable{C J:Ideal R}{H P:R}{l w d D h:ℕ}
  {m n x y j₁ z r d₂ ρ q b₀ G₂ N:ℚ}
  {E:Type} [Field E][Algebra Ω E][Algebra (Generic 1) E]
  [IsScalarTower Ω (Generic 1) E][Module.Finite (Generic 1) E]{f:R →ₐ[Ω] E}
  [Algebra dVZ E][IsScalarTower dVZ Ω E][Algebra gdz E]
  [IsScalarTower dVZ gdz E]{c:Ω}{Q:Finset bdH}
  {G:a5j}{s:K}{Γ t:Finset K}
theorem t6Z(b:gc5 C H P m n)(hc:gc9 C)
  (hv:0<bbi H)(hle:C≤J)(hP:P∈J)(hp:J.IsPrime)(hd:dim J=1)
  (hf:Fibre (apx true J) f)(hu:gdy J 0)(hs:gdy J 3)
  (hj:gdJ (apx true J)≤j₁)
  (hx:(bbh H:ℚ)≤x)(hy:(bbi H:ℚ)≤y)
  (hl:(l:ℚ)+1=2*m)(hw:(w:ℚ)+1=2*n)(h₀:1≤w)(h₁:w≤l)
  (hseed:avW.seed E=Parameter.src E c)
  (hready:dcu Ω (jet f (pick (gdD true l w))) (Slice (gdD true l w)))
  (hZ:Witness (avW.curve (jet f (pick (gdD true l w)))) D)
  (hQ:(aj0.jet (gdD true l w) (show 1≤l from h₀.trans h₁)).gdG Q)
  (hpay:N≤ max (gdI (apx true J) m n-aaK hZ Q (bbf H))
   (941/1000*gdI (apx true J) m n-248/1000*aaK hZ Q (bbf H)))
  (ep:gdx (gdp m n x y) (2*m+4*n-12) (shape m n j₁) z r d₂ ρ q b₀ G₂)
  (hzu:2*z≤2*m-2*n)(hzv:z≤2*n-1)
  (hq:941/1000≤q)(hb:b₀≤248/1000):
  N+ρ*(total C H m n x y-gdI (apx true J) m n) ≤
   total C H m n x y-G₂*bbf H/2:=by
 obtain⟨hX,hm,hg⟩:=gdL b hc hp hd hs hle hP hx hy ep.z0 hzu hzv
 have hv':=gdF b hc hv hle hp hd hf hu hs hj hx hy hl hw h₀ h₁ hseed hready hZ hQ
 have ht:(0:ℚ)<bbf H:=by exact_mod_cast gdB b.branch hc
 have hsp:gdA (curve (jet f (pick (gdD true l w))))
   (aj0.jet (gdD true l w) (show 1≤l from h₀.trans h₁)).front:=by
  rw[aj0.gdH];exact hready.gd1
 have ha:=aN1 hZ hsp hQ (bbf H)
 have hdim:=(gdT hp hd hs true).le
 have hA:0≤gdI (apx true J) m n:=
  add_nonneg
   (mul_nonneg (by linarith only[b.order]) (gdM (gdW gdi) hdim))
   (mul_nonneg (by linarith only[hw,Nat.cast_nonneg (α:=ℚ) w])
    (gdM (gdW (gdo ..)) hdim))
 exact ep.sound ht hX ha hv' hm hg (hpay.trans (max_le_max le_rfl
  (sub_le_sub (mul_le_mul_of_nonneg_right hq hA) (mul_le_mul_of_nonneg_right hb ha))))
theorem t6Y(b:gc5 C H P m n)(hc:gc9 C)
  (hv:0<bbi H)(hle:C≤J)(hP:P∈J)(hp:J.IsPrime)(hd:dim J=1)
  (hu:gdy J 0)(hs:gdy J 3)
  (hz:On G s J Γ)(p:gc8 G s t h)(hlow:1097≤h)(hhigh:h≤5588)(hΓ:Γ⊆t)
  (hj:gdJ (apx true J)≤j₁)
  (hx:(bbh H:ℚ)≤x)(hy:(bbi H:ℚ)≤y)
  (hl:(l:ℚ)+1=2*m)(hw:(w:ℚ)+1=2*n)(h₀:1≤w)(h₁:w≤l)(h₂:2≤l)
  (heps:t5J h l w)
  (ep:gdx (gdp m n x y) (2*m+4*n-12) (shape m n j₁) z r d₂ ρ q b₀ G₂)
  (hzu:2*z≤2*m-2*n)(hzv:z≤2*n-1)
  (hq:941/1000≤q)(hb:b₀≤248/1000):
  (Γ.card:ℚ)≤6*gdI (apx true J) m n ∨
  10/89*(Γ.card:ℚ)+ρ*(total C H m n x y-gdI (apx true J) m n) ≤
   total C H m n x y-G₂*bbf H/2:=by
 have hdim:=gdT hp hd hs true
 have ad3:=gdY hdim.le h₁ hl hw
 have hU:2*mixed (apx true J) [gdh]≤mixed (apx true J) [aBV l w 0 0]:=by
  rw[ad3];exact gd2 hdim.le h₂ hl hw
 have hsmall:=(gdK hp hd hs true).trans_lt (b.small hp hd hle hP)
 obtain⟨r',B,V,F,a,hI,he⟩:=p.input hlow hhigh
 apply gd4 (show(apx true J).IsPrime from hp.comap _) hdim (gdV hs true)
 intro E _ _ _ _ _ f hf
 rw[hf.degree] at hsmall
 apply gd5 E (Parameter.trans (Geo.label s))
 intro _ _ _ _ _ _ hseed
 have hspan:=gdU b hv hp hd hs hle hP hf hl hw
 have h0:Transcendental dVZ (f (MvPolynomial.X 0)):=
  Transcendental.restrictScalars (algebraMap dVZ Ω).injective
   (gdC hf.acv (gdR hu))
 have he₁:=gdE true h₁
 have hi:1≤(gdD true l w).1:=h₀.trans h₁
 have hdeg:finrank (Generic 1) E<bb9:=by exact_mod_cast hsmall
 have htest:=t60 (gdS hf hdim.le hz hseed l w) hI hΓ he hhigh hseed
  hdeg h0 (gdB b.branch hc) (gdP _) he₁ hi (heps.raw h₁ hhigh)
  (gdO f he₁ hi) (gd3 f) hU (gdZ ..) (gd0 f l w) hspan
 rw[ad3] at htest
 rcases htest with hcheap | ⟨D,hZ,hready,hpay⟩
 · exact .inl hcheap
 exact .inr (t6Z b hc hv hle hP hp hd hf hu hs hj hx hy hl hw h₀ h₁ hseed hready
  hZ (Q:=(aj0.jet (gdD true l w) hi).aFk) rfl hpay ep hzu hzv hq hb)
end ahk.Shift
end
end
section
/-! Scalar interface for a finite test on (M,n), M = 2m. -/
noncomputable section
namespace ahk.Shift
open Dual
def aas(g:ℚ):ℚ:=max (372/10*g) (121/10*g^2+2)
structure dZS where
 d:ℕ
 v:ℕ
def dZS.size(p:dZS)(x y:ℚ):ℚ:=
 min (x*(p.d+3-x)) (x*(p.v+2)+y*((p.d:ℚ)-p.v+1-2*x+y))
structure dZS.OK(p:dZS) (m n s:ℚ):Prop where
 pos:1≤p.d
 order:p.v≤p.d
 agE:m≤p.d+2
 full:n≤p.v+1
 slope:(p.d:ℚ)-p.v+1≤2*m-2*n
 azV:(p.d:ℚ)≤ s*(2*m-1)
 vert:(p.v:ℚ)≤ s*(2*n-1)
def count(m n x y:ℚ):ℚ:=(x-y)*n+(y+1)*m
def gex(b r s:dZS)(m n stop x y:ℚ):Prop:=
 count m n x y<b.size x y+r.size x y ∧
 count m n x y≤ stop+s.size x y
def atH(m n A ρ j:ℚ):Prop:=
 ∃z R d₂:ℚ,2*z≤2*m-2*n∧z≤2*n-1 ∧
  gdx (gdp m n m n) (2*m+4*n-12) (shape m n j)
   z R d₂ ρ (941/1000) (248/1000) (gdp m n m n-A)
def t7O(m n A:ℚ):Prop:=
 3≤2*m∧900/1000*gdp m n m n≤A ∧
 ∃(b r s:dZS) (stop upper:ℚ),
  b.OK m n (900/1000)∧r.OK m n (600/1000)∧s.OK m n (540/1000) ∧
  gex b r s m n stop 1 1∧gex b r s m n stop n n∧gex b r s m n stop m n ∧
  count m n m n≤upper∧atH m n A (600/1000) stop∧atH m n A (540/1000) upper
structure dZu(m n A B:ℚ):Prop where
 scalar:2*m*(n+1)+(2*m+1)/4≤A
 axis:2*((n+1)*(2*m-2*n)+(m+1)*(2*n-1))≤A
 jet:2*n-1≤B
 afn:gdp m n m n≤A∨t7O m n A
def Cell(M N:ℕ):Prop:=
 let m:=(M:ℚ)/2
 let n:ℚ:=N
 let Q:=aas (Plane.fee θ m n)
 t5J 5588 (M-1) (2*N-1)∧dZu m n (4*Plane.a θ*Q) (gc6.c θ*Q)
def Uniform:Prop:=
 ∀M N:ℕ,1≤N→2*N≤M→28896*M+118256*N≤8802400→ Cell M N
end ahk.Shift
end
end
section
noncomputable section
namespace ahk.Shift.gd6
open ahk.Dual
def ghY(M n a:ℕ):dZS:=
 let w:=(2*n-1)*a/1000
 ⟨min ((M-1)*a/1000) (M-2*n+w-1),w⟩
def ghZ(M n k:ℕ)(p:dZS):Bool:=
 decide (1≤p.d∧p.v≤p.d∧M≤2*(p.d+2)∧n≤p.v+1 ∧
  p.d+1+2*n≤M+p.v∧1000*p.d+k≤k*M∧1000*p.v+k≤k*(2*n))
def tip(M n:ℕ)(p:dZS):ℕ:=
 min (M*(2*p.d+6-M)) (2*M*(p.v+2)+4*n*(p.d+1+n)-4*n*(p.v+M))
def t52(M n:ℕ)(p:dZS):Bool:=
 decide (M≤2*p.d+6∧4*n*(p.v+M)≤2*M*(p.v+2)+4*n*(p.d+1+n))
def corner(p:dZS)(n:ℕ):ℕ:=4*n*(p.d+3-n)
def tri(j v w x z:ℕ):Bool:=decide (j<v+w∧j≤4*z+x)
def fits(M n z:ℕ)(b r s:dZS):Bool:=
 t52 M n b && t52 M n r && t52 M n s &&
 tri (4*M) (4*(b.d+2)) (4*(r.d+2)) (4*(s.d+2)) z &&
 tri (2*(n+1)*M) (corner b n) (corner r n) (corner s n) z &&
 tri (4*n*(M-n)+2*M) (tip M n b) (tip M n r) (tip M n s) z
def gev(M n:ℕ):=8*n*(M-n)-2
def stop(M n:ℕ):=930*(4*n*(M-n)+2*M)/4000
def upper(M n:ℕ):=(4*n*(M-n)+2*M+3)/4
def t51(t v a:ℕ):=if (a+v)*(a+v)≤t then a+v else a
def gh5(t:ℕ):=
 let a:=t51 t 512 0
 let a:=t51 t 256 a
 let a:=t51 t 128 a
 let a:=t51 t 64 a
 let a:=t51 t 32 a
 let a:=t51 t 16 a
 let a:=t51 t 8 a
 let a:=t51 t 4 a
 let a:=t51 t 2 a
 t51 t 1 a
def gh2(T A D k z L R d:ℕ):Bool:=
 decide (L*L+20*d≤20*D∧(L+2*R)*(L+2*R)≤20*D ∧
  1000*T≤A+1000*d∧1000*T≤A+59*T+248*d ∧
  1000*T+k*z*R≤A+1000*z*R∧1000*T+k*z*R≤A+59*T+941*z*R)
def pay(M n A k j:ℕ):Bool:=
 let L:=M+4*n-7
 let D:=2*n*(2*(M-n)+1)-2*j
 let R:=(gh5 (20*D)-L)/2
 let d:=D-(L*L+19)/20
 let z:=min (M-2*n) (2*(2*n-1))
 decide (2*j≤2*n*(2*(M-n)+1)) && gh2 (gev M n) A D k z L R d
def f8l(M n A:ℕ):Bool:=
 let b:=ghY M n 900
 let r:=ghY M n 600
 let s:=ghY M n 540
 let z:=stop M n
 let j:=upper M n
 decide (3≤M∧7≤M+4*n∧900*gev M n≤A∧4*n*(M-n)+2*M≤4*j) &&
  ghZ M n 900 b && ghZ M n 600 r && ghZ M n 540 s &&
  fits M n z b r s && pay M n A 600 z && pay M n A 540 j
def den:ℕ:=400*88024*88024
def G(M n:ℕ):=28896*M+118256*n
def abE(M n:ℕ):=
 max (1210*G M n*G M n+2*den) (7440*88024*G M n)
def cap(M n:ℕ):=abE M n*2*28896*147152*1000/(den*88024*88024)
local instance (h l w:ℕ):Decidable (t5J h l w):=by unfold t5J;infer_instance
def base(M n A:ℕ):Bool:=
 decide (t5J 5588 (M-1) (2*n-1) ∧
  1000*M*(n+1)+250*(M+1)≤A ∧
  1000*(2*(M-2*n)*(n+1)+(2*n-1)*(M+2))≤A ∧
  (2*n-1)*2*88024*88024*den≤28896*28896*abE M n)
def check(M n:ℕ):Bool:=
 let A:=cap M n
 base M n A && (decide (1000*gev M n≤A) || f8l M n A)
def aEe(n r:ℕ):Bool:=
 match r with
 | 0=>true
 | k+1=>check (2*n+k) n && aEe n k
def limit(n:ℕ):=(8802400-118256*n)/28896+1-2*n
def block(n:ℕ):=aEe n (limit n)
end ahk.Shift.gd6
end
end
section
noncomputable section
namespace ahk.Shift.gd6
open ahk.Dual
variable{M n k:ℕ}{p:dZS}
theorem gh0(h:ghZ M n k p=true):
  p.OK (M/2:ℚ) n ((k:ℚ)/1000):=by
 simp only[ghZ,decide_eq_true_eq] at h
 obtain⟨a,b,c,d,e,f,g⟩:=h
 refine⟨a,b,?_,?_,?_,?_,?_⟩
 · qify at c
   linarith only[c]
 · exact_mod_cast d
 · qify at e
   linarith only[e]
 · qify at f
   linarith only[f]
 · qify at g
   linarith only[g]
theorem at_one(p:dZS):
  (↑(4*(p.d+2):ℕ):ℚ)=4*p.size 1 1:=by
 unfold dZS.size
 push_cast
 rw[min_eq_left (by linarith)]
 ring
theorem t7m{s:ℚ}(h:p.OK (M/2:ℚ) n s):
  (corner p n:ℚ)=4*p.size n n:=by
 have hn:n≤p.d+3:=by
  have:n≤p.v+1:=by exact_mod_cast h.full
  have hv:=h.order
  omega
 unfold corner dZS.size
 rw[Nat.cast_mul,Nat.cast_sub hn]
 push_cast
 rw[min_eq_left (by linarith)]
 ring
theorem t7n(h:t52 M n p=true):
  (tip M n p:ℚ)=4*p.size (M/2) n:=by
 simp only[t52,decide_eq_true_eq] at h
 unfold tip dZS.size
 rw[Nat.cast_min,Nat.cast_mul,Nat.cast_sub h.1,Nat.cast_sub h.2,
  mul_min_of_nonneg _ _ (by norm_num:(0:ℚ)≤4)]
 push_cast
 congr 1<;>ring
theorem t7o{j u v w z:ℕ}{b r s:dZS}{x y:ℚ}
  (h:tri j u v w z=true)
  (hj:(j:ℚ)=4*count (M/2) n x y)
  (hb:(u:ℚ)=4*b.size x y)(hr:(v:ℚ)=4*r.size x y)
  (hs:(w:ℚ)=4*s.size x y):
  gex b r s (M/2) n z x y:=by
 simp only[tri,decide_eq_true_eq] at h
 obtain⟨ht,hc⟩:=h
 qify at ht hc
 exact⟨by linarith only[hj,hb,hr,ht],by linarith only[hj,hs,hc]⟩
theorem gh9(hn:n≤M):
  (↑(4*n*(M-n)+2*M:ℕ):ℚ)=4*count (M/2) n (M/2) n:=by
 unfold count
 rw[Nat.cast_add,Nat.cast_mul,Nat.cast_sub hn]
 push_cast
 ring
theorem cover{z:ℕ}{b r s:dZS}{f g h:ℚ}(hn:n≤M)
  (B:b.OK (M/2:ℚ) n f)(R:r.OK (M/2:ℚ) n g)(S:s.OK (M/2:ℚ) n h)
  (t:fits M n z b r s=true):
  gex b r s (M/2) n z 1 1∧gex b r s (M/2) n z n n ∧
  gex b r s (M/2) n z (M/2) n:=by
 simp only[fits,Bool.and_eq_true] at t
 obtain⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,u⟩,v⟩,w⟩:=t
 exact⟨t7o u (by unfold count;push_cast;ring) (at_one b) (at_one r) (at_one s),
  t7o v (by unfold count;push_cast;ring) (t7m B) (t7m R) (t7m S),
  t7o w (gh9 hn) (t7n h₁) (t7n h₂) (t7n h₃)⟩
end ahk.Shift.gd6
end
end
section
noncomputable section
namespace ahk.Shift.gd6
open ahk.Dual
variable{M n k A j u L D T R d:ℕ}{a:ℚ}
theorem total(hn:1≤n)(hm:2*n≤M):
  (gev M n:ℚ)=gdp (M/2) n (M/2) n:=by
 have hu:n≤M:=by omega
 have h:2≤8*n*(M-n):=by
  have:=Nat.mul_le_mul (show 1≤n from hn) (show 1≤M-n by omega)
  nlinarith
 unfold gev gdp
 rw[Nat.cast_sub h,Nat.cast_mul,Nat.cast_sub hu]
 push_cast
 ring
theorem dOm(h:gh2 T A D k u L R d=true)
  (ha:(A:ℚ)≤1000*a)(hk:k≤941):
  gdx T ((L:ℚ)-5) D ((u:ℚ)/2) R d ((k:ℚ)/1000) (941/1000) (248/1000) ((T:ℚ)-a):=by
 simp only[gh2,decide_eq_true_eq] at h
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆⟩:=h
 qify at h₁ h₂ h₃ h₄ h₅ h₆ hk
 refine⟨by positivity,by positivity,by positivity,by linarith only[hk],
  by norm_num,by norm_num,by positivity,?_,?_,?_,?_,?_,?_⟩
 · rw[sub_add_cancel,max_eq_left (by positivity)]
   linarith only[h₁]
 · rw[sub_add_cancel,max_eq_left (by positivity)]
   linarith only[h₂]
 · linarith only[h₃,ha]
 · linarith only[h₄,ha]
 · linarith only[h₅,ha]
 · linarith only[h₆,ha]
theorem ticket(hn:1≤n)(hm:2*n≤M)(hg:7≤M+4*n)
  (ha:(A:ℚ)≤1000*a)(hk:k≤941)(h:pay M n A k j=true):
  atH (M/2) n a ((k:ℚ)/1000) j:=by
 simp only[pay,Bool.and_eq_true,decide_eq_true_eq] at h
 have he:=dOm h.2 ha hk
 have hl:(↑(M+4*n-7:ℕ):ℚ)-5=2*((M:ℚ)/2)+4*n-12:=by
  rw[Nat.cast_sub hg]
  push_cast
  ring
 have hd:(↑(2*n*(2*(M-n)+1)-2*j:ℕ):ℚ)=shape (M/2) n j:=by
  rw[Nat.cast_sub h.1,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
   Nat.cast_sub (by omega:n≤M)]
  unfold shape
  push_cast
  ring
 rw[total hn hm,hl,hd] at he
 refine⟨_,_,_,?_,?_,he⟩
 · have h₁:=min_le_left (M-2*n) (2*(2*n-1))
   have h₂:(↑(min (M-2*n) (2*(2*n-1)):ℕ):ℚ)≤ ↑(M-2*n:ℕ):=by exact_mod_cast h₁
   rw[Nat.cast_sub hm] at h₂
   push_cast at h₂ ⊢
   linarith only[h₂]
 · have h₁:=min_le_right (M-2*n) (2*(2*n-1))
   have h₂:(↑(min (M-2*n) (2*(2*n-1)):ℕ):ℚ)≤ ↑(2*(2*n-1):ℕ):=by exact_mod_cast h₁
   rw[Nat.cast_mul,Nat.cast_sub (by omega:1≤2*n)] at h₂
   push_cast at h₂ ⊢
   linarith only[h₂]
end ahk.Shift.gd6
end
end
