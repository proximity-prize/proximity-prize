import ProximityPrize.SubmissionBinaryLower.JointMinor51
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6444Field ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "emb" => (algebraMap BF64 K)
noncomputable section


private theorem lowpow51 (p:K[X]) {j n:ℕ} (hn:0<n) (lt:n<2^j) :
    (p^(2^j)).coeff n=0:=by
  by_contra ne
  obtain ⟨r,e,_⟩:=support_pow _ _ _ ne
  have rp:1≤r:=by by_contra! u; rw [show r=0 by omega,zero_mul] at e;omega
  have:=Nat.mul_le_mul_right (2^j) rp
  rw [one_mul] at this
  omega

private theorem lowmul51 (p q:K[X]) {j n:ℕ} (lt:n<2^j) :
    (p^(2^j)*q).coeff n=(p^(2^j)).coeff 0*q.coeff n:=by
  rw [coeff_mul,Finset.sum_eq_single_of_mem (0,n) (by simp)]
  rintro ⟨a,b⟩ h ne
  have ab:a+b=n:=Finset.mem_antidiagonal.mp h
  have ha:0<a:=by
    by_contra! u
    exact ne (Prod.ext (by dsimp;omega) (by dsimp;omega))
  exact mul_eq_zero_of_left (lowpow51 p ha (by omega)) _

theorem readHat51 (j:ℕ) (F:Fin 3→K[X]) {n:ℕ} (pos:0<n) (lt:n<2^(j+2)):
    (hat51 j F).coeff n=((F 1)^(2^(j+2))).coeff 0*(lo51 j).coeff n+
      ((F 2)^(2^(j+2))).coeff 0*((lo51 j)^2).coeff n:=by
  rw [hat51,coeff_add,coeff_add,lowpow51 _ pos lt,zero_add,lowmul51 _ _ lt,lowmul51 _ _ lt]

private theorem unpow51 {j:ℕ} {p:K[X]} (d:p.natDegree=0)
    (z:(p^(2^j)).coeff 0=0):p=0:=by
  apply eq_zero_of_pow_eq_zero (n:=2^j)
  rw [eq_C_of_natDegree_eq_zero (show (p^(2^j)).natDegree=0 by rw [natDegree_pow,d,mul_zero]),z,map_zero]

private theorem hat0deg51 {j:ℕ} {G:Fin 3→K[X]} (one:G 1=0) (two:G 2=0)
    (d:(hat51 j G).natDegree<2^(j+2)):(G 0).natDegree=0:=by
  simp only [hat51,one,two,zero_pow (show 2^(j+2)≠0 by positivity),zero_mul,add_zero,
    natDegree_pow] at d
  by_contra nz
  have:=Nat.mul_le_mul_left (2^(j+2)) (show 1≤(G 0).natDegree by omega)
  rw [mul_one] at this;omega

theorem highJoint51 {j:ℕ} (hj:j=6 ∨ j=7) {S:Source K} {p:K[X]}
    (f:Frame S (2^(j+2)) (524288/2^j) (hi51 j) (lo51 j) p)
    (F G:Fin 3→K[X]) (bd:max S.e.natDegree p.natDegree≤limit51 j)
    (W:K[X]) (wn:W≠0)
    (fg:hat51 j F=(lower51 j*S.e+p)*W) (gg:hat51 j G=S.e*W)
    (d1:(G 1).natDegree=0) (d2:(G 2).natDegree=0) (dw:W.natDegree≤12)
    (alt:2*max p.natDegree S.e.natDegree≤(upper51 j).natDegree+6 ∨ F 2=0):False:=by
  have hj':j=5 ∨ j=6 ∨ j=7:=.inr hj
  have small:(hat51 j G).natDegree<2^j:=by
    rw [gg]
    apply natDegree_mul_le.trans_lt
    rcases hj with rfl|rfl <;> norm_num [limit51] at bd ⊢ <;> omega
  have kill:=minorLL51 hj' (x:=((G 1)^(2^(j+2))).coeff 0) (y:=((G 2)^(2^(j+2))).coeff 0)
    (by
      intro i lo hi
      rw [←readHat51 _ _ (by positivity) (Nat.pow_lt_pow_right (by decide) (by omega : i<j+2))]
      exact coeff_eq_zero_of_natDegree_lt (small.trans_le (Nat.pow_le_pow_right (by decide) lo)))
  have g1:=unpow51 d1 kill.1
  have g2:=unpow51 d2 kill.2
  have g0:=hat0deg51 g1 g2 (small.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have ge:hat51 j G=C ((hat51 j G).coeff 0):=by
    apply eq_C_of_natDegree_eq_zero
    simp only [hat51,g1,g2,zero_pow (show 2^(j+2)≠0 by positivity),zero_mul,add_zero,
      natDegree_pow,g0,mul_zero]
  let a:K:=(hat51 j G).coeff 0
  have an:a≠0:=by
    intro az
    change hat51 j G=C a at ge
    rw [az,map_zero,gg] at ge
    exact mul_ne_zero f.en wn ge
  have fe:hat51 j F=C a*lower51 j+p*W:=by
    rw [fg,add_mul,mul_assoc,←gg,←show hat51 j G=C a from ge,mul_comm (lower51 j)]
  let b:=((F 1)^(2^(j+2))).coeff 0
  let c:=((F 2)^(2^(j+2))).coeff 0
  have line (i:ℕ) (lt:(p*W).natDegree<2^i) (hi:i≤j+1):
      -a*(lower51 j).coeff (2^i)+b*(lo51 j).coeff (2^i)+c*((lo51 j)^2).coeff (2^i)=0:=by
    have e:=readHat51 j F (n:=2^i) (by positivity) (Nat.pow_lt_pow_right (by decide) (by omega))
    rw [fe,coeff_add,coeff_C_mul,coeff_eq_zero_of_natDegree_lt lt,add_zero] at e
    unfold b c
    linear_combination -e
  rcases alt with tight|z
  · have ds:=(deg51 hj').1
    have sm:(p*W).natDegree<2^(j-1):=by
      apply natDegree_mul_le.trans_lt
      rcases hj with rfl|rfl <;> norm_num at ds ⊢ <;> omega
    have m:=minorHLL51 hj' (x:=-a) (y:=b) (z:=c) (fun i l h=>
      line i (sm.trans_le (Nat.pow_le_pow_right (by decide) l)) h)
    exact an (neg_eq_zero.mp m.1)
  · have sm:(p*W).natDegree<2^j:=by
      apply natDegree_mul_le.trans_lt
      rcases hj with rfl|rfl <;> norm_num [limit51] at bd ⊢ <;> omega
    have cz:c=0:=by simp [c,z]
    have m:=minorHL51 hj' (x:=-a) (y:=b) (by
      intro i l h
      simpa only [cz,zero_mul,add_zero] using line i (sm.trans_le (Nat.pow_le_pow_right (by decide) l)) h)
    exact an (neg_eq_zero.mp m.1)


private theorem binary51 {n:ℕ} (lt:n<128) (z:n=0 ∨ ∃ i:ℕ,n=2^i):
    n≤32 ∨ n=64:=by
  rcases z with rfl|⟨i,rfl⟩
  · decide
  have h:i<7:=by
    by_contra! ge
    exact Nat.not_le.mpr lt (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ge)
  by_cases k:i=6
  · subst i;decide
  exact .inl (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : i≤5))

private theorem hatSupport51 (G:Fin 3→K[X]) {n:ℕ} (lt:n<128) (nz:(hat51 5 G).coeff n≠0):
    n≤32 ∨ n=64:=by
  apply binary51 lt
  by_cases z:n=0
  · exact .inl z
  have pos:=Nat.pos_of_ne_zero z
  rw [readHat51 _ _ pos lt] at nz
  have sl:Sparse (lo51 5):=sparse_linear emb _
  right
  by_cases l:(lo51 5).coeff n=0
  · exact (sl.twist 1) n pos (by intro h;change (lo51 5^2).coeff n=0 at h; simp [l,h] at nz)
  exact sl n pos l

private theorem cross51 (G:Fin 3→K[X]) (a:ℕ) (ha:a=16 ∨ a=32):
    (lower51 5*hat51 5 G).coeff (a+64)=
    (lower51 5).coeff a*(hat51 5 G).coeff 64+(lower51 5).coeff 64*(hat51 5 G).coeff a:=by
  let t:Finset (ℕ×ℕ):={(a,64),(64,a)}
  have sub:t⊆Finset.antidiagonal (a+64):=by
    simp [t,Finset.insert_subset_iff,Nat.add_comm]
  rw [coeff_mul,←Finset.sum_subset sub]
  · have ne:(a,64)≠((64,a):ℕ×ℕ):=by simp;omega
    simp [t,ne]
  rintro ⟨u,v⟩ h out
  have eq:u+v=a+64:=Finset.mem_antidiagonal.mp h
  change (lower51 5).coeff u*(hat51 5 G).coeff v=0
  by_contra bad
  have su:u≤32 ∨ u=64:=by
    apply binary51 (by omega)
    by_cases z:u=0
    · exact .inl z
    exact .inr (sparse_linear emb _ u (Nat.pos_of_ne_zero z) (left_ne_zero_of_mul bad))
  have sv:=hatSupport51 G (n:=v) (by omega) (right_ne_zero_of_mul bad)
  simp [t] at out
  omega

theorem quadG51 {S:Source K} {p:K[X]} (F G:Fin 3→K[X]) (W:K[X])
    (fg:hat51 5 F=(lower51 5*S.e+p)*W) (gg:hat51 5 G=S.e*W)
    (d1:(G 1).natDegree=0) (d2:(G 2).natDegree=0) (dw:W.natDegree≤12)
    (tight:2*max p.natDegree S.e.natDegree≤(upper51 5).natDegree+6):
    G 1=0 ∧ G 2=0 ∧ (G 0).natDegree=0:=by
  have ds:(upper51 5).natDegree=128:=(deg51 (j:=5) (.inl rfl)).1
  have eq (a:ℕ) (ha:a=16 ∨ a=32 ∨ a=64):
      (lower51 5).coeff a*(hat51 5 G).coeff 64+(lower51 5).coeff 64*(hat51 5 G).coeff a=0:=by
    by_cases z:a=64
    · rw [z,CharTwo.add_self_eq_zero]
    rw [←cross51 G a (by omega)]
    have low:(p*W).natDegree<a+64:=natDegree_mul_le.trans_lt (by omega)
    have top:(hat51 5 F).coeff (a+64)=0:=by
      by_contra ne
      have:=hatSupport51 F (n:=a+64) (by omega) ne
      omega
    rw [fg,add_mul,mul_assoc,←gg,coeff_add,coeff_eq_zero_of_natDegree_lt low,add_zero] at top
    exact top
  let u:=((G 1)^(2^(5+2))).coeff 0
  let v:=((G 2)^(2^(5+2))).coeff 0
  let h:=(lower51 5).coeff 64
  have hn:h≠0:=by
    unfold h lower51
    rw [show (64:ℕ)=2^6 by decide,coeff_linear]
    exact (map_ne_zero emb).mpr (by decide +kernel)
  have m:=minorHLL51 (j:=5) (.inl rfl) (x:=(hat51 5 G).coeff 64) (y:=h*u) (z:=h*v) (by
    intro i lo hi
    have w:2^i=16 ∨ 2^i=32 ∨ 2^i=64:=by
      have:i=4 ∨ i=5 ∨ i=6:=by omega
      rcases this with rfl|rfl|rfl <;> decide
    have e:=eq (2^i) w
    rw [readHat51 5 G (n:=2^i) (by positivity) (by omega)] at e
    unfold h u v
    linear_combination e)
  have one:=unpow51 d1 ((mul_eq_zero.mp m.2.1).resolve_left hn)
  have two:=unpow51 d2 ((mul_eq_zero.mp m.2.2).resolve_left hn)
  refine ⟨one,two,hat0deg51 (j:=5) one two ?_⟩
  rw [gg]
  exact natDegree_mul_le.trans_lt (by omega)


private theorem linHat51 (A:K[X]) (d:A.natDegree≤1) (G:Fin 3→K[X]):
    (A*hat51 5 G).coeff 96=0:=by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,k⟩ h
  have ik:i+k=96:=Finset.mem_antidiagonal.mp h
  change A.coeff i*(hat51 5 G).coeff k=0
  by_contra bad
  have u:=(le_natDegree_of_ne_zero (left_ne_zero_of_mul bad)).trans d
  have v:=hatSupport51 G (n:=k) (by omega) (right_ne_zero_of_mul bad)
  omega

private theorem killLin51 (G:Fin 3→K[X]) (d:(G 1).natDegree=0) (z:G 2=0)
    (e:(lower51 5*hat51 5 G).coeff 96=0):G 1=0:=by
  let u:=((G 1)^(2^(5+2))).coeff 0
  let h:=(lower51 5).coeff 64
  have hn:h≠0:=by
    unfold h lower51
    rw [show (64:ℕ)=2^6 by decide,coeff_linear]
    exact (map_ne_zero emb).mpr (by decide +kernel)
  have m:=minorHL51 (j:=5) (.inl rfl) (x:=(hat51 5 G).coeff 64) (y:=h*u) (by
    intro i lo hi
    have w:2^i=32 ∨ 2^i=64:=by
      have:i=5 ∨ i=6:=by omega
      rcases this with rfl|rfl <;> decide
    have b:(lower51 5).coeff (2^i)*(hat51 5 G).coeff 64+
        (lower51 5).coeff 64*(hat51 5 G).coeff (2^i)=0:=by
      rcases w with ha|ha
      · rw [ha,←cross51 G 32 (.inr rfl)]
        exact e
      · rw [ha,CharTwo.add_self_eq_zero]
    rw [readHat51 5 G (n:=2^i) (by positivity) (by omega),z,
      zero_pow (by decide : 2^(5+2)≠0),coeff_zero,zero_mul,add_zero] at b
    unfold h u
    linear_combination b)
  exact unpow51 d ((mul_eq_zero.mp m.2).resolve_left hn)

private theorem nonconstant51 {A:K[X]} (d:A.natDegree=128):A≠0:=by
  intro z
  rw [z,natDegree_zero] at d
  omega

theorem linearG51 {S:Source K} {p:K[X]}
    (f:Frame S 128 16384 (hi51 5) (lo51 5) p)
    (F G:Fin 3→K[X]) (rel:sub51 F p S.e=upper51 5*sub51 G p S.e)
    (gn:sub51 G p S.e≠0) (bd:max S.e.natDegree p.natDegree≤146)
    (W:K[X]) (fg:hat51 5 F=(lower51 5*S.e+p)*W) (gg:hat51 5 G=S.e*W)
    (cases51:(F 0).natDegree≤1 ∧ (F 1).natDegree≤1 ∧ F 2=0 ∧
        (G 0).natDegree≤1 ∧ (G 1).natDegree=0 ∧ G 2=0 ∧ W.natDegree≤4):
    G 1=0 ∧ G 2=0 ∧ (G 0).natDegree=0:=by
  obtain ⟨a,b,c,d,u,v,w⟩:=cases51
  have dh:(upper51 5).natDegree=128:=(deg51 (j:=5) (.inl rfl)).1
  let H:=G 0*S.e+G 1*p
  have rz:sub51 G p S.e=H*S.e:=by unfold H sub51;rw [v];ring
  rw [rz] at gn
  have nz:H≠0:=left_ne_zero_of_mul gn
  have he:upper51 5*H=F 0*S.e+F 1*p:=by
    apply mul_right_cancel₀ f.en
    rw [mul_assoc,←rz,←rel]
    unfold sub51
    rw [c]
    ring
  have small:H.natDegree≤19:=by
    have ub:(upper51 5*H).natDegree≤147:=by
      rw [he]
      exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega))
        (natDegree_mul_le.trans (by omega)))
    rw [natDegree_mul (nonconstant51 dh) nz,dh] at ub
    omega
  have one:G 1=0:=by
    by_contra bad
    apply bad
    apply killLin51 G u v
    have id:H*W=G 0*hat51 5 G+G 1*hat51 5 F-G 1*(lower51 5*hat51 5 G):=by
      rw [gg,fg]
      unfold H
      ring
    have z:(H*W).coeff 96=0:=coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
    have eq:=eq_C_of_natDegree_eq_zero u
    rw [id,coeff_sub,coeff_add,linHat51 _ d,linHat51 (G 1) (by omega),
      eq,coeff_C_mul,zero_add,zero_sub,neg_eq_zero] at z
    exact (mul_eq_zero.mp z).resolve_left (by intro h;exact bad (by rw [eq,h,map_zero]))
  refine ⟨one,v,hat0deg51 (j:=5) one v ?_⟩
  unfold H at nz small
  rw [one,zero_mul,add_zero] at nz small
  rw [natDegree_mul (left_ne_zero_of_mul nz) f.en] at small
  rw [gg]
  exact natDegree_mul_le.trans_lt (by omega)

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
