import ProximityPrize.SubmissionLower.PolarStable90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical
open K1_14 (Shape FX Jet L atX seedEmbedding)
open K1_14_2 (Ambient toJet ODE jetMarkHom OnJet)
open K1_14_2_2 (Active sectionDegree RowCaps jetPlaneIncl fixedOn)
open MvPolynomial
variable {I J:Ideal Ambient}
open K1_14 (liftPoly)
variable (P Q:Ambient) (i:Fin 4)
local notation "δ" => det P Q i
local notation "𝒱" => flow P Q i
lemma leib_pow (n:ℕ) : δ * 𝒱 (δ^n)= (n:Ambient) * 𝒱 δ *δ^n :=by
  induction n with
  | zero =>
    have e:=flow_leib P Q i 1 1
    rw [mul_one,mul_one,one_mul] at e
    have h:𝒱 1=0:=by linear_combination -e
    simp [h]
  | succ n ih =>
    rw [pow_succ,show _ = _ from flow_leib P Q i (δ^n) δ,Nat.cast_succ]
    linear_combination δ * ih

def hj : ℕ → Ambient
  | 0 => yo
  | n+1 => cX ((↑(n+1 : ℕ):FX)⁻¹)*(δ*𝒱 (hj n) - cX (2*n:ℕ)*𝒱 δ * hj n)
lemma der_hasse (S:Polynomial K1.K) (k:ℕ) :
    Dx (atX (hasseDeriv k S)) = ((k+1:ℕ):FX)*atX (hasseDeriv (k+1) S):=by
  have e:derivative (hasseDeriv k S)=Polynomial.C ((k+1:ℕ):K1.K)*hasseDeriv (k+1) S:=by
    have h:=LinearMap.congr_fun (hasseDeriv_comp (R:=K1.K) 1 k) S
    simpa [hasseDeriv_one',Nat.choose_one_right,nsmul_eq_mul,Polynomial.C_eq_natCast,Nat.add_comm,add_mul] using h
  rw [Dx_atX,e]
  simp [atX,liftPoly]
lemma next (S:Polynomial K1.K) {n:ℕ} (h:n+1<K1.p) :
    cX ((↑(n+1 : ℕ):FX)⁻¹)*
      (δ * 𝒱 (δ^(2*n)*cX (atX (hasseDeriv n S))) -
        cX (2*n:ℕ)*𝒱 δ*(δ^(2*n)*cX (atX (hasseDeriv n S))))=
      δ^(2*(n+1))*cX (atX (hasseDeriv (n+1) S)) := by
  have hn : (↑(n+1:ℕ):FX)≠0:=by
    intro e
    exact h.not_ge (Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff FX K1.p (n+1)).mp e))
  have inv : cX ((↑(n+1 : ℕ):FX)⁻¹)*cX ((n+1:ℕ):FX)=1:=by rw [←map_mul,inv_mul_cancel₀ hn,map_one]
  rw [show _ = _ from flow_leib P Q i (δ^(2*n)) _,flow_cX,der_hasse,map_mul,
      map_natCast cX (2*n),Nat.mul_add,pow_add,Nat.mul_one]
  linear_combination
    cX ((↑(n+1 : ℕ):FX)⁻¹)*cX (atX (hasseDeriv n S))*leib_pow P Q i (2*n)
    + δ^(2*n)*δ^2*cX (atX (hasseDeriv (n+1) S))*inv
lemma hj_mod (s:Polynomial K1.K) (st:∀ x∈fibre I s,𝒱 x∈fibre I s) (n:ℕ) (h:n<K1.p) :
    proj (fibre I s) (hj P Q i n) =
    proj (fibre I s) (δ^(2*n)*cX (atX (hasseDeriv n s))) := by
  induction n with
  | zero =>
    simp only [hj,mul_zero,pow_zero,one_mul,hasseDeriv_zero']
    exact Ideal.Quotient.eq.mpr (Ideal.mem_sup_right <| Ideal.subset_span (by simp))
  | succ n ih =>
    have e:=ih (by omega)
    have de:=st _ (Ideal.Quotient.eq.mp e)
    rw [map_sub] at de
    rw [hj,← next P Q i s h]
    simp only [map_mul,map_sub,Ideal.Quotient.eq.mpr de] at e ⊢
    rw [e]

lemma w_cX (b j u:ℕ) (a:FX) : W b j u (cX a)=0:=
  weightedTotalDegree_C _ _
lemma w_hj (b j u:ℕ) (n:ℕ) :
    W b j u (hj P Q i n) ≤ b+2*n*(b+j+(W b j u P+W b j u Q)) :=by
  induction n with
  | zero => simpa only [hj, Nat.mul_zero,Nat.zero_mul,Nat.add_zero,yo] using
      (show W b j u yo ≤ b from w_X b j u 2)
  | succ n ih =>
    have g:= w_det P Q i b j u
    have f:= w_flow P Q i b j u (hj P Q i n)
    have e:= w_flow P Q i b j u δ
    have e1:=w_mul g f
    have e2:= w_mul (w_mul (le_of_eq (w_cX b j u (2*n:ℕ))) e) ih
    rw [hj]
    apply (w_mul (le_of_eq (w_cX b j u _)) le_rfl).trans
    rw [zero_add,Nat.mul_succ,Nat.add_mul]
    exact w_sub (e1.trans (by omega)) (e2.trans (by omega))

end Band78A1.Chart90
end

