import ProximityPrize.SubmissionLower.PolarCount90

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
open K1_14_2_2 (weight dot)
variable (P Q:Ambient) (i:Fin 4) (d:ℕ)
def bill (I:Ideal Ambient) (d:ℕ) (s:Shape) : Shape :=
  ⟨0,sectionDegree I 1+sectionDegree I 2 + (1+2*d*(1+s.B)),sectionDegree I 1+2*d*(1+s.J),2*d*s.U⟩
def crossed (G:ODE) (x w:K1.K) : Ambient :=
  pderiv 3 (jetPlaneIncl G)*cut P Q i d x w

lemma w_crossed {G:ODE} (face:FAxis I G) {s:Shape}
    (cap:∀b j u:ℕ,W b j u P+W b j u Q≤amount b j u s)
    (x w:K1.K) (b j u:ℕ) :
    W b j u (crossed P Q i d G x w) ≤ amount b j u (bill I d s):=by
  apply (w_mul (w_pd 3 (face.degree b j u)) (w_cut P Q i b j u d x w)).trans
  apply le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (cap b j u) _)) _) _)
  simp only [amount,bill]
  exact Nat.le.intro (k:=b*sectionDegree I 1) (by ring)
lemma crossed_through {G:ODE} (face:FAxis I G) (act:Active I) (i2:i≠2) (i3:i≠3)
    (p:P∈I) (q:Q∈I) (n:det P Q i∉I) (small:d<K1.p)
    (s:Polynomial K1.K) (hs:s.natDegree≤d) (z x:K1.K)
    (on:OnJet I z s) :
    crossed P Q i d G x (s.eval x)∈fibre I s:=by
  by_cases good:jetMarkHom z s (pderiv 3 (jetPlaneIncl G))=0
  · have e:=axis_eval s z (I:=I) (J:=fibre I s) le_rfl G.derivative
    rw [←d_axis_z,good] at e
    rw [map_zero,map_zero] at e
    exact (fibre I s).mul_mem_right _ (Ideal.Quotient.eq_zero_iff_mem.mp e)
  · have st:=stable_fibre P Q i s z on G face.ax i2 i3
      (flow_tangent P Q i act p q n) good
    exact (fibre I s).mul_mem_left _ (cut_mod P Q i d small s hs st x)
lemma through_card {G:ODE} (face:FAxis I G) (act:Active I) (i2:i≠2) (i3:i≠3)
    (p:P∈I) (q:Q∈I) (n:det P Q i∉I) (small:d<K1.p)
    {s:Shape} (sj:s.J≤s.B)
    (cap:∀b j u:ℕ,W b j u P+W b j u Q≤amount b j u s)
    (x w:K1.K) (proper:cut P Q i d x w∉I)
    {T:Finset K1.K} {Z₀:K1.K→K1.K} {A:K1.K→Polynomial K1.K}
    (on:∀ z∈T,OnJet I (Z₀ z) (A z)) (inj:Set.InjOn A T)
    (deg:∀z∈T,(A z).natDegree ≤ d) (all:∀z∈T,(A z).eval x=w) :
    T.card ≤ dot (weight (bill I d s) 0) (sectionDegree I):= by
  obtain ⟨F,eq⟩:=jet_universal (crossed P Q i d G x w)
  have f:toJet F∉I:=eq.symm ▸ (fun h=>proper ((act.prime.mem_or_mem h).resolve_left face.der))
  have wf:RowCaps F (bill I d s):=by
    rw [w_caps,eq]
    exact w_crossed P Q i d face cap x w
  have jj:(bill I d s).J≤(bill I d s).B:=by
    have le:=Nat.mul_le_mul_left (2*d) (Nat.add_le_add_left sj 1)
    simp only [bill]
    omega
  apply fibre_card act face on inj jj wf f
  intro z hz
  rw [eq,←all z hz]
  exact crossed_through P Q i d face act i2 i3 p q n small _ (deg z hz) _ x (on z hz)

end Band78A1.Chart90
end

