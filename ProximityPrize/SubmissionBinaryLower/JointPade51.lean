import ProximityPrize.SubmissionBinaryLower.JointBase51
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open B6444Field
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section

private theorem sub_zero51 {p e:K[X]} (en:e≠0) (co:IsCoprime p e)
    (F:Fin 3→K[X]) (sm:∀i,(F i).natDegree<max e.natDegree p.natDegree)
    (z:sub51 F p e=0) : ∀i,F i=0:=by
  unfold sub51 at z
  by_cases h:p.natDegree≤e.natDegree
  · simp only [max_eq_left h] at sm
    have t : e ∣ F 2 := (co.symm.pow_right (n:=2)).dvd_of_dvd_mul_right
      ⟨-(F 0*e+F 1*p),by linear_combination z⟩
    have z2:F 2=0:=by by_contra ne; exact (sm 2).not_ge (natDegree_le_of_dvd t ne)
    have z1':F 0*e+F 1*p=0:=by
      apply mul_right_cancel₀ en
      rw [z2] at z
      linear_combination z
    have t1 : e ∣ F 1 := co.symm.dvd_of_dvd_mul_right ⟨-F 0,by linear_combination z1'⟩
    have z1:F 1=0:=by by_contra ne; exact (sm 1).not_ge (natDegree_le_of_dvd t1 ne)
    have z0:F 0=0:=by rw [z1,zero_mul,add_zero] at z1'; exact (mul_eq_zero.mp z1').resolve_right en
    intro i; fin_cases i <;> assumption
  · have pn:p≠0:=by intro eq;rw [eq,natDegree_zero] at h;omega
    simp only [max_eq_right (le_of_not_ge h)] at sm
    have t : p ∣ F 0 := (co.pow_right (n:=2)).dvd_of_dvd_mul_right
      ⟨-(F 2*p+F 1*e),by linear_combination z⟩
    have z0:F 0=0:=by by_contra ne; exact (sm 0).not_ge (natDegree_le_of_dvd t ne)
    have z1':F 2*p+F 1*e=0:=by
      apply mul_right_cancel₀ pn
      rw [z0] at z
      linear_combination z
    have t1 : p ∣ F 1 := co.dvd_of_dvd_mul_right ⟨-F 2,by linear_combination z1'⟩
    have z1:F 1=0:=by by_contra ne; exact (sm 1).not_ge (natDegree_le_of_dvd t1 ne)
    have z2:F 2=0:=by rw [z1,zero_mul,add_zero] at z1'; exact (mul_eq_zero.mp z1').resolve_right pn
    intro i; fin_cases i <;> assumption

private theorem dim51 {ι:Type} [Fintype ι] (B:ι→K[X]) (n:ℕ)
    (bd:∀i,(B i).natDegree≤n) (ct:n+1<Fintype.card ι):
    ∃ w:ι→K,w≠0 ∧ ∑i,C (w i)*B i=0:=by
  let T : (ι→K) →ₗ[K] (Fin (n+1)→K) :=
    { toFun := fun w u => ∑i, w i * (B i).coeff u.val
      map_add' := by intro w v;ext u;simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
      map_smul' := by intro a w;ext u;simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
        mul_assoc,Finset.mul_sum] }
  have ne : ∃ w : ι → K, w≠0 ∧ T w=0 := by
    by_contra h
    push Not at h
    have inj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
      intro w hw
      by_contra hn
      exact h w hn hw
    have hi := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin] at hi
    omega
  obtain ⟨w,hn,h⟩ := ne
  refine ⟨w,hn,?_⟩
  apply Polynomial.ext; intro u
  by_cases hu:u<n+1
  · simp only [finsetSum_coeff,coeff_C_mul,coeff_zero]
    exact congrFun h ⟨u,hu⟩
  have top:(∑i,C (w i)*B i).natDegree≤n:=
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (bd i)
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt top (by omega : n<u)),coeff_zero]

private theorem relation51 (p e u:K[X]) (s q M:ℕ)
    (en:e≠0) (co:IsCoprime p e) (eq:max e.natDegree p.natDegree=q)
    (du:u.natDegree≤M) (sq:s<q) (count:M+2*q+s+1<6*(s+1)):
    ∃ F G:Fin 3→K[X],(∀i,(F i).natDegree≤s)∧(∀i,(G i).natDegree≤s)∧
      sub51 F p e=u*sub51 G p e ∧ sub51 G p e≠0:=by
  let a:Fin 3→K[X]:= ![e^2,p*e,p^2]
  let b:Bool→K[X]:=fun j=>if j then -u else 1
  let B (i:Bool × Fin 3 × Fin (s+1)):=b i.1 * a i.2.1 * Polynomial.X^i.2.2.val
  have ad:∀i,(a i).natDegree≤2*q:=by
    intro i;fin_cases i <;> simp [a,natDegree_pow] <;> first | omega | exact natDegree_mul_le.trans (by omega)
  have bd:∀i,(b i).natDegree≤M:=by
    intro i;cases i <;> simp [b,du]
  have hd:∀i,(B i).natDegree≤M+2*q+s:=by
    rintro ⟨j,i,t⟩
    exact natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add (bd j) (ad i)))
      (by rw [natDegree_X_pow];omega))
  obtain ⟨w,hn,hw⟩:=dim51 B _ hd (by simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin];omega)
  let f (j:Bool) (i:Fin 3):=row (fun t=>w (j,i,t))
  have fd:∀j i,(f j i).natDegree≤s:=fun _ _=>row_deg _
  have line (j:Bool) : (∑t:Fin 3 × Fin (s+1), C (w (j,t))*B (j,t))=b j*sub51 (f j) p e:=by
    rw [Fintype.sum_prod_type]
    have atI (i:Fin 3): (∑t:Fin (s+1),C (w (j,i,t))*B (j,i,t))=b j*a i*f j i:=by
      unfold f row
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      unfold B
      ring
    simp only [atI,Fin.sum_univ_three,sub51]
    simp [a]
    <;> ring
  rw [Fintype.sum_prod_type,Fintype.sum_bool,line,line] at hw
  simp only [b,if_true,Bool.false_eq_true,if_false,one_mul] at hw
  have rel : sub51 (f false) p e=u*sub51 (f true) p e:=by linear_combination hw
  refine ⟨f false,f true,fd _,fd _,rel,?_⟩
  intro z
  have hz:∀j,sub51 (f j) p e=0:=by
    rintro (_|_)
    · rw [rel,z,mul_zero]
    · exact z
  apply hn
  funext ⟨j,i,t⟩
  exact row_zero _ (sub_zero51 en co (f j) (fun l=>(fd j l).trans_lt (by omega)) (hz j) i) t

def Mixed51 : Prop :=
  ∀ {j:ℕ} (hj:j=5 ∨ j=6 ∨ j=7)
    {S:Source K} {p:K[X]} (f:Frame S (2^(j+2)) (524288/2^j) (hi51 j) (lo51 j) p)
    (F G:Fin 3→K[X]) (rel:sub51 F p S.e=upper51 j*sub51 G p S.e)
    (gn:sub51 G p S.e≠0) (bd:max S.e.natDegree p.natDegree≤limit51 j)
    {s:ℕ} (df:∀i,(F i).natDegree≤s) (dg:∀i,(G i).natDegree≤s)
    (sm:s<max S.e.natDegree p.natDegree) , aux51 j F G p S.e≠0

private theorem hat_eq51 {j:ℕ} {p e:K[X]} (σ:K[X]→+*L)
    (u:σ p^(2^(j+2))=σ (lo51 j)*σ e^(2^(j+2))) (F:Fin 3→K[X]):
    σ (sub51 F p e)^(2^(j+2))=σ (hat51 j F)*(σ e^(2^(j+2)))^2:=by
  simp only [sub51,hat51,map_add,map_mul,map_pow,add_pow_char_pow _ _ 2,mul_pow]
  rw [show (σ p^2)^(2^(j+2))=(σ p^(2^(j+2)))^2 by rw [← pow_mul,Nat.mul_comm,pow_mul],
      show (σ e^2)^(2^(j+2))=(σ e^(2^(j+2)))^2 by rw [← pow_mul,Nat.mul_comm,pow_mul],u]
  ring

private theorem aux_zero51 {j:ℕ} (hj:j=5 ∨ j=6 ∨ j=7)
    {S:Source K} {p:K[X]} (f:Frame S (2^(j+2)) (524288/2^j) (hi51 j) (lo51 j) p)
    (F G:Fin 3→K[X]) (rel:sub51 F p S.e=upper51 j*sub51 G p S.e)
    (σ:K[X]→+*L) (hz:σ S.J=0) (hu:σ S.U=0) : σ (aux51 j F G p S.e)=0:=by
  have nz : σ S.e≠0:=by
    intro z
    obtain ⟨u,v,w⟩:=f.red
    have a:=congrArg σ w
    simp [hz,z] at a
  rw [f.eu,f.len,map_add,map_mul,map_pow,map_pow,add_comm] at hu
  have u:=eq_neg_of_add_eq_zero_left hu
  rw [CharTwo.neg_eq] at u
  have a:=congrArg (fun z=>σ z^(2^(j+2))) rel
  rw [map_mul,mul_pow,hat_eq51 σ u,hat_eq51 σ u,←mul_assoc] at a
  have b:=mul_right_cancel₀ (pow_ne_zero 2 (pow_ne_zero _ nz)) a
  rw [f.ej,hi_eq51 hj,map_add,map_mul,map_add,map_pow] at hz
  rw [aux51,map_add,map_mul,map_mul,map_add,map_mul,b]
  linear_combination σ (hat51 j G)*hz

private theorem hat_deg51 {j s:ℕ} (F:Fin 3→K[X]) (bd:∀i,(F i).natDegree≤s)
    (ld:(lo51 j).natDegree=2^(j+1)):
    (hat51 j F).natDegree≤2^(j+2)*s+2^(j+2):=by
  have t : 2^(j+2)=2^(j+1)*2:=pow_succ _ _
  have a (i:Fin 3) : (F i^(2^(j+2))).natDegree≤2^(j+2)*s:=by
    rw [natDegree_pow]
    exact Nat.mul_le_mul_left _ (bd _)
  unfold hat51
  refine (natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ((a _).trans (by omega))
      (natDegree_mul_le.trans (Nat.add_le_add (a _) (by omega)))))
    (natDegree_mul_le.trans (Nat.add_le_add (a _) ?_)))
  rw [natDegree_pow,ld];omega

theorem mixed_bound51 (ne:Mixed51) {j:ℕ} (hj:j=5 ∨ j=6 ∨ j=7)
    {S:Source K} {p:K[X]} (f:Frame S (2^(j+2)) (524288/2^j) (hi51 j) (lo51 j) p)
    (s q B:ℕ) (eq:max S.e.natDegree p.natDegree=q)
    (bd:q≤limit51 j) (sm:s<q)
    (ct:524288/2^j/2^(j+2)+2*q+s+1<6*(s+1))
    (cut:2^(j+2)*s+2^(j+2)+max (S.e.natDegree+2^(j+1)) q≤B):
    Witness S B:=by
  obtain ⟨up,h0,ld⟩:=deg51 hj
  have co:IsCoprime p S.e:=by
    obtain ⟨u,v,w⟩:=f.red
    rw [f.ej] at w
    exact ⟨u,v+u*hi51 j,by linear_combination w⟩
  obtain ⟨F,G,df,dg,rel,gn⟩:=relation51 p S.e (upper51 j) s q _ f.en co eq up.le sm ct
  have nz:=ne hj f F G rel gn (by omega) df dg (by omega)
  have dd:(aux51 j F G p S.e).natDegree≤B:=by
    unfold aux51
    refine (natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))
    · have:=hat_deg51 F df ld;omega
    · have:=hat_deg51 G dg ld
      have a:=natDegree_add_le (lower51 j*S.e) p
      have b:(lower51 j*S.e).natDegree≤(lower51 j).natDegree+S.e.natDegree:=natDegree_mul_le
      omega
  have n:((aux51 j F G p S.e).map jK)≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr nz
  refine ⟨1,by decide,_,n,natDegree_map_le.trans_lt (by omega),?_⟩
  intro x hx hy
  apply (rootMultiplicity_pos n).mpr
  have a:=aux_zero51 hj f F G rel (eval₂RingHom jK x)
  rw [eval_map] at hx hy
  unfold IsRoot
  rw [eval_map]
  exact a hx hy
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
