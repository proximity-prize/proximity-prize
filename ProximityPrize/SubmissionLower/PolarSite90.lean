import ProximityPrize.SubmissionLower.PolarJet90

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
def center : FX := algebraMap (Polynomial L) FX Polynomial.X
def point (x:K1.K) : FX := seedEmbedding x-center

lemma point_inj : Function.Injective point:=by
  intro a b e
  exact seedEmbedding.injective (sub_left_inj.mp e)
lemma seed_sum (d:ℕ) (s:Polynomial K1.K) (hs:s.natDegree≤d) (x:K1.K) :
    ∑ n∈range (d+1), point x^n *atX (hasseDeriv n s) = seedEmbedding (s.eval x):=by
  have hd : (Polynomial.taylor center (s.map seedEmbedding)).natDegree<d+1:=by
    rw [Polynomial.natDegree_taylor]
    exact Nat.lt_succ.mpr (Polynomial.natDegree_map_le.trans hs)
  have he:=Polynomial.eval_eq_sum_range' hd (point x)
  rw [point,Polynomial.taylor_eval_sub,Polynomial.eval_map_apply] at he
  have ev (q : Polynomial K1.K) : (q.map seedEmbedding).eval center=atX q:=by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => simp only [Polynomial.map_add,Polynomial.eval_add,ha,hb,atX,liftPoly,map_add]
    | monomial n a =>
      simp [← Polynomial.C_mul_X_pow_eq_monomial,atX,liftPoly,seedEmbedding,center]
  rw [he]
  refine sum_congr rfl ?_
  intro n hn
  rw [taylor_coeff,hasseDeriv_map,ev,mul_comm]
  rfl

variable (P Q:Ambient) (i:Fin 4)
local notation "δ" => det P Q i
local notation "𝒱" => flow P Q i
def body (d n:ℕ) : Ambient :=
  δ^(2*(d-n))*hj P Q i n
def cut (d:ℕ) (x w:K1.K) : Ambient :=
  (∑ n∈range (d+1), cX (point x ^ n)*body P Q i d n) - cX (seedEmbedding w) * δ^(2*d)

lemma body_zero (d:ℕ) : body P Q i d 0 = δ^(2*d)*yo:=by simp [body,hj]
lemma cut_mod (d:ℕ) (small:d<K1.p) (s:Polynomial K1.K) (hs:s.natDegree≤d)
    (st:∀ x∈fibre I s,𝒱 x∈fibre I s) (x:K1.K) :
    cut P Q i d x (s.eval x)∈fibre I s:=by
  unfold cut
  apply Ideal.Quotient.eq.mp
  rw [map_sum,←seed_sum d s hs x,map_sum,Finset.sum_mul,map_sum]
  refine sum_congr rfl ?_
  intro n hn
  have le : n≤d:=Nat.lt_succ.mp (mem_range.mp hn)
  unfold body
  rw [map_mul,map_mul]
  have h:=hj_mod P Q i s st n (le.trans_lt small)
  simp only [proj] at h
  rw [h]
  have e:δ^(2*d)=δ^(2*(d-n))*δ^(2*n):=by
    rw [←pow_add,←mul_add,Nat.sub_add_cancel le]
  rw [e]
  simp only [map_mul]
  ring

lemma w_body (b j u d n:ℕ) (hn:n≤d) :
    W b j u (body P Q i d n) ≤ b+2*d*(b+j+(W b j u P+W b j u Q)) :=by
  let L:=b+j+(W b j u P+W b j u Q)
  have he : W b j u δ ≤ L := (w_det P Q i b j u).trans (Nat.le_add_left _ _)
  have hm:2*d*L = 2*(d-n)*L+2*n*L:=by
    rw [←Nat.add_mul,←Nat.mul_add,Nat.sub_add_cancel hn]
  exact (w_mul (w_pow he _) (w_hj P Q i b j u n)).trans (by
    change 2*(d-n)*L+(b+2*n*L)≤b+2*d*L
    omega)

lemma w_cut (b j u d:ℕ) (x w:K1.K) :
    W b j u (cut P Q i d x w) ≤ b+2*d*(b+j+(W b j u P+W b j u Q)) :=by
  apply w_sub
  · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    apply Submodule.sum_mem
    intro n hn
    apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
    exact (w_mul (le_of_eq (w_cX b j u _))
      (w_body P Q i b j u d n (Nat.lt_succ.mp (mem_range.mp hn)))).trans (by omega)
  · exact (w_mul (le_of_eq (w_cX b j u _))
      (w_pow ((w_det P Q i b j u).trans (Nat.le_add_left _ (b+j))) (2*d))).trans (by omega)

end Band78A1.Chart90
end

