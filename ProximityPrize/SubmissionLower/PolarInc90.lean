import ProximityPrize.SubmissionLower.PolarCount90

section MergedPolarThrough90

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


end MergedPolarThrough90

section MergedPolarInc90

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
open K1_14_2_2 (dot weight dual)
lemma site_incidence {T:Finset K1.K} {ι : Type} [Fintype ι] (A:ℕ)
    (test:K1.K→ι→Prop) [dt:∀ z i,Decidable (test z i)] (sites:Finset ι) (D:ℕ) (size:sites.card<A)
    (ratio:Fintype.card ι - sites.card≤3*(A-sites.card))
    (fit:∀z∈T,∃ B:Finset ι,A≤B.card∧∀i∈B,test z i)
    (cut:∀i∉sites,(T.filter (fun z=>test z i)).card≤D) :
    T.card ≤ 3*D:=by
  let nodes :Finset ι:=univ \ sites
  let hits (z:K1.K) := nodes.filter (test z)
  have fz (z:K1.K) (hz:z∈T) : A-sites.card≤(hits z).card:=by
    obtain ⟨B,hB,tests⟩:=fit z hz
    have sb : B \ sites ⊆ hits z:=by
      intro i hi
      obtain ⟨u,v⟩:=Finset.mem_sdiff.mp hi
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,v⟩,tests i u⟩
    exact (Nat.sub_le_sub_right hB _).trans ((le_card_sdiff _ _).trans (card_le_card sb))
  apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt size)
  calc
    _ = ∑ z∈T,(A-sites.card) := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
    _ ≤ ∑ z∈T,(hits z).card :=sum_le_sum fz
    _ = ∑ i∈nodes,(T.filter (fun z=>test z i)).card :=by simp only [hits,card_filter];rw [sum_comm]
    _ ≤ ∑ _∈nodes,D :=sum_le_sum (fun i hi=>cut i (mem_sdiff.mp hi).2)
    _ = (Fintype.card ι-sites.card)*D:=by
      rw [sum_const,smul_eq_mul,show nodes=univ \ sites from rfl,card_sdiff_of_subset (subset_univ _),
          card_univ]
    _ ≤ _ :=by apply (Nat.mul_le_mul_right _ ratio).trans; exact le_of_eq (by ring)
lemma chart_bound {s:Shape} (sj:s.J≤s.B)
    (act:Active I) {G:ODE} (face:FAxis I G)
    {P Q:Ambient} {i:Fin 4} (i2:i≠2) (i3:i≠3) (p:P∈I) (q:Q∈I)
    (n:det P Q i ∉ I) (cap:∀b j u:ℕ,W b j u P+W b j u Q≤amount b j u s)
    {T:Finset K1.K} {Z₀:K1.K→K1.K} {A:K1.K→Polynomial K1.K}
    (on:∀ z∈T,OnJet I (Z₀ z) (A z)) (inj:Set.InjOn A T)
    {req d:ℕ} (size:d<req) (small:d<K1.p) (deg:∀z∈T,(A z).natDegree ≤ d)
    {ι:Type} [Fintype ι] (node w:ι→K1.K) (xs:Function.Injective node)
    (ratio:Fintype.card ι - d ≤ 3*(req-d))
    (fit:∀z∈T,∃ B:Finset ι,req≤B.card∧∀i∈B,(A z).eval (node i)=w i) :
    T.card ≤ 3*dot (weight (bill I d s) 0) (sectionDegree I):= by
  let sites:=univ.filter fun k=>cut P Q i d (node k) (w k)∈I
  have sm : sites.card≤d := bad_sites P Q i d act n node w xs sites (fun _ hm=>(mem_filter.mp hm).2)
  apply site_incidence req (fun z k=>(A z).eval (node k)=w k) sites _ (by omega) (by omega) fit
  intro k hk
  have good : cut P Q i d (node k) (w k)∉I:=fun b=>hk (mem_filter.mpr ⟨mem_univ _,b⟩)
  apply through_card P Q i d face act i2 i3 p q n small sj cap (node k) (w k) good
    (Z₀:=Z₀) (A:=A) (fun z h=>on z (mem_filter.mp h).1) (inj.mono (filter_subset _ _))
  · exact fun z h=>deg z (mem_filter.mp h).1
  · exact fun z h=>(mem_filter.mp h).2

end Band78A1.Chart90
end


end MergedPolarInc90
