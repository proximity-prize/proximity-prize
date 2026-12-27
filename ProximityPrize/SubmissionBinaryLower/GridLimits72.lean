import ProximityPrize.SubmissionBinaryLower.GridColumns72

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.Grid72
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402SeedCoordinates
open B6402MixedDegree B6407TotalDegree B6407MixedTotal
local notation (priority := high) "X" => Polynomial.X
open scoped BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
variable {K:Type} [Field K]
local notation "BP" => BiPoly (Polynomial K)
local notation "CP" => ContactPoly (Polynomial K)
noncomputable section

structure Limits (P:CP) (w W s q T J:ℕ) : Prop where
 slope : P.natDegree≤s
 weight : wdeg w P≤W
 seed : mixed q P≤T
 total : totalDegree P≤J

variable {P Q:ContactPoly (Polynomial K)} {w W W' s s' q T T' J J':ℕ}

theorem Limits.at_term (h:Limits (K:=K) P w W s q T J) (k j i:ℕ)
  (ne:((P.coeff k).coeff j).coeff i≠0) :
 k≤s ∧ i+j*w+k*(w-1)≤W ∧ (((P.coeff k).coeff j).coeff i).natDegree+q*(j+k)≤T ∧ k+j≤J:=by
 have hc:(P.coeff k).coeff j≠0:=fun z=>ne (by simp[z])
 have hd:P.coeff k≠0:=fun z=>hc (by simp[z])
 exact ⟨(le_natDegree_of_ne_zero hd).trans h.slope,
   (wdeg_le_iff _ _ _).mp h.weight k j i ne,(mixed_le_iff _ _ _).mp h.seed k j i ne,
   le_of_not_gt (fun hlt=>hc (totalDegree_le.mp h.total _ _ hlt))⟩

theorem Limits.mk' (h:∀k j i,((P.coeff k).coeff j).coeff i≠0 →
 k≤s ∧ i+j*w+k*(w-1)≤W ∧ (((P.coeff k).coeff j).coeff i).natDegree+q*(j+k)≤T ∧ k+j≤J) :
 Limits (K:=K) P w W s q T J:=by
 refine ⟨?_,(wdeg_le_iff _ _ _).mpr (fun k j i ne=>(h k j i ne).2.1),
   (mixed_le_iff _ _ _).mpr (fun k j i ne=>(h k j i ne).2.2.1),totalDegree_le.mpr ?_⟩
 ·by_cases z:P=0
  ·simp[z]
  have hc:=leadingCoeff_ne_zero.mpr z
  exact (h _ _ _ (leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hc))).1
 ·intro k j lt
  by_contra ne
  exact (not_lt_of_ge (h k j _ (leadingCoeff_ne_zero.mpr ne)).2.2.2) lt

theorem Limits.mono (h:Limits (K:=K) P w W s q T J) (a:W≤W') (b:s≤s') (c:T≤T') (d:J≤J') :
 Limits (K:=K) P w W' s' q T' J':=⟨h.slope.trans b,h.weight.trans a,h.seed.trans c,h.total.trans d⟩

theorem Limits.add (h:Limits (K:=K) P w W s q T J) (g:Limits (K:=K) Q w W s q T J) :
 Limits (K:=K) (P+Q) w W s q T J:=by
 apply Limits.mk'
 intro k j i ne
 simp only [coeff_add] at ne ⊢
 by_cases hp:((P.coeff k).coeff j).coeff i=0
 ·rw[hp,zero_add] at ne ⊢
  exact g.at_term k j i ne
 by_cases hq:((Q.coeff k).coeff j).coeff i=0
 ·rw[hq,add_zero]
  exact h.at_term k j i hp
 obtain ⟨a,b,c,d⟩:=h.at_term k j i hp
 have e:=(g.at_term k j i hq).2.2.1
 refine ⟨a,b,?_,d⟩
 exact (Nat.add_le_add_right (natDegree_add_le _ _) _).trans (by omega)

theorem Limits.zero : Limits (0:CP) w W s q T J:=by
 apply Limits.mk'
 simp

theorem Limits.mul (h:Limits (K:=K) P w W s q T J) (g:Limits (K:=K) Q w W' s' q T' J') :
 Limits (K:=K) (P*Q) w (W+W') (s+s') q (T+T') (J+J'):=by
 by_cases hp:P=0
 ·rw[hp,zero_mul];exact Limits.zero
 by_cases hq:Q=0
 ·rw[hq,mul_zero];exact Limits.zero
 refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.slope g.slope),
   (wdeg_mul w hp hq).le.trans (Nat.add_le_add h.weight g.weight),
   (mixed_mul q hp hq).le.trans (Nat.add_le_add h.seed g.seed),totalDegree_le.mpr ?_⟩
 intro k j lt
 by_contra ne
 rw[coeff_mul,finsetSum_coeff] at ne
 obtain ⟨⟨k₁,k₂⟩,hk,n⟩:=Finset.exists_ne_zero_of_sum_ne_zero ne
 rw[coeff_mul] at n
 obtain ⟨⟨j₁,j₂⟩,hj,n⟩:=Finset.exists_ne_zero_of_sum_ne_zero n
 have ek:k₁+k₂=k:=Finset.mem_antidiagonal.mp hk
 have ej:j₁+j₂=j:=Finset.mem_antidiagonal.mp hj
 have p:k₁+j₁≤J:=le_of_not_gt (fun H=>left_ne_zero_of_mul n (totalDegree_le.mp h.total _ _ H))
 have u:k₂+j₂≤J':=le_of_not_gt (fun H=>right_ne_zero_of_mul n (totalDegree_le.mp g.total _ _ H))
 omega

theorem Limits.pow (h:Limits (K:=K) P w W s q T J) (n:ℕ) :
 Limits (K:=K) (P^n) w (n*W) (n*s) q (n*T) (n*J):=by
 induction n with
 | zero =>
  rw[pow_zero]
  apply Limits.mk'
  intro k j i ne
  by_cases hk:k=0 <;> by_cases hj:j=0 <;> by_cases hi:i=0 <;>
   simp [coeff_one,hk,hj,hi] at ne ⊢
 | succ n ih =>
  simp only [pow_succ,Nat.succ_mul]
  exact ih.mul h

theorem limH (H:K[X][X]) (cap:∀i,(H.coeff i).natDegree≤42*q):
 Limits (C (C H):CP) w H.natDegree 0 q (42*q) 0:=by
 apply Limits.mk'
 intro k j i ne
 by_cases hk:k=0
 ·subst k
  by_cases hj:j=0
  ·subst j
   simp only [coeff_C_zero] at ne ⊢
   simpa using And.intro (le_natDegree_of_ne_zero ne) (cap i)
  ·simp [coeff_C,hj,Ne.symm hj] at ne
 ·simp [coeff_C,hk,Ne.symm hk] at ne

theorem limF (F:CP) (h:wdeg w F≤5660000) (g:mixed q F≤42*q) (t:totalDegree F≤5):
 Limits (C (F.coeff 0):CP) w 5660000 0 q (42*q) 5:=by
 apply Limits.mk'
 intro k j i ne
 by_cases hk:k=0
 ·subst k
  simp only [coeff_C_zero] at ne ⊢
  exact ⟨le_rfl, (Limits.at_term (P:=F) (s:=F.natDegree) ⟨le_refl _,h,g,t⟩ 0 j i ne).2⟩
 ·simp [coeff_C,hk,Ne.symm hk] at ne

abbrev Slots (D q T:ℕ):=Extra 1054 (200*D) (T-21979*q+1)
def additional (F:CP) (H:K[X][X]) (q T:ℕ) (p:Slots H.natDegree q T→K) : CP :=
 (C (F.coeff 0))^400 * (C (blade p)*X^912)

theorem limBlade {D:ℕ} (p:Slots D q T→K) (ht:21979*q≤T):
 Limits (C (blade p)*X^912:CP) 1048575 (400*D + 2106*1048575 + 912*1048574) 912 q (T-16800*q) 3018:=by
 apply Limits.mk'
 intro k j i ne
 by_cases hk:k=912
 ·subst k
  simp only [coeff_C_mul_X_pow,if_true] at ne ⊢
  obtain ⟨a,b,c⟩:=blade_size p j i ne
  have hq:=Nat.mul_le_mul_left q (show j+912≤3018 by omega)
  omega
 ·simp [coeff_C_mul_X_pow,hk,Ne.symm hk] at ne

private theorem spaceAdditional (D:ℕ) (hw:5179*1048575≤W) :
 400*5660000 + (400*D + 2106*1048575 + 912*1048574) ≤ W+400*D:=by
 rw [Nat.add_comm (400*D),Nat.add_right_comm _ (400*D),←Nat.add_assoc]
 exact Nat.add_le_add_right ((by decide : 400*5660000+(2106*1048575 + 912*1048574) ≤ 5179*1048575).trans hw) _

theorem limAdditional (F:CP) (H:K[X][X]) (p:Slots H.natDegree q T→K) (hw:5179*1048575≤W)
 (ht:21979*q≤T) (h:wdeg 1048575 F≤5660000) (g:mixed q F≤42*q) (t:totalDegree F≤5) :
 Limits (additional F H q T p) 1048575 (W+400*H.natDegree) 912 q T 5179:=by
 have base:=((limF F h g t).pow 400).mul (limBlade (D:=H.natDegree) p ht)
 have w0:=spaceAdditional H.natDegree hw
 have t0:400*(42*q)+(T-16800*q)≤T:=by clear * - ht;omega
 exact base.mono w0 (by decide) t0 (by decide)

theorem deriv_additional [CharP K 2] (F:CP) (H:K[X][X]) (p:Slots H.natDegree q T→K) :
 contactDeriv (additional F H q T p)=0:=by
 have he (P:CP) (n:ℕ):contactDeriv (P^(2*n))=0:=by
  rw[pow_mul]
  exact contactDeriv_pow _ _ (contactDeriv_sq P)
 unfold additional
 rw[contactDeriv_mul,show 400=2*200 by rfl,he,contactDeriv_mul,blade_is_contact,show 912=2*456 by rfl,he]
 simp

end
end ProximityPrize.SubmissionBinaryLower.Grid72
