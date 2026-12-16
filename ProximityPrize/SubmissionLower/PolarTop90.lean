import ProximityPrize.SubmissionLower.PolarSelect90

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
open K1_14 (Seeds Equation)
local instance (priority := 5000) : CommRing Equation := @AddMonoidAlgebra.commRing Seeds ℕ inferInstance _
local instance (priority := 5000) : CommRing Jet := @AddMonoidAlgebra.commRing Equation ℕ inferInstance _
local instance : UniqueFactorizationMonoid FX := PrincipalIdealRing.to_uniqueFactorizationMonoid
local instance : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
local instance : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D:=Seeds)
local instance : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D:=Equation)
open K1_14_2_2 (ODECaps dual dot weight)
open K1_14_3_2 (ProperPair)
lemma new_pair {P Q D:Jet} {t:Shape} (pair:ProperPair P Q)
    (pm:toJet P∈I) (qm:toJet Q∈I) (pc:RowCaps P t) (qc:RowCaps Q t)
    (ir:Irreducible D) : ∃ X₀:Jet,toJet X₀∈I ∧ RowCaps X₀ t ∧ ProperPair D X₀ :=by
  have good (Y₀:Jet) (yn:Y₀≠0) (ny:¬D∣Y₀):ProperPair D Y₀:=by
    refine ⟨ir.ne_zero,yn,?_⟩
    intro f fi fd fy
    exact ny ((fi.dvd_symm ir fd).trans fy)
  by_cases h:D∣P
  · exact ⟨Q,qm,qc,good _ pair.right_ne (pair.no_common D ir h)⟩
  · exact ⟨P,pm,pc,good _ pair.left_ne h⟩

def spend (s t:Shape) (n:ℕ) :Shape:=⟨0,n*s.B+t.B,n*s.J+t.J,n*s.U+t.U⟩
lemma w_spend (s t:Shape) (n b j u:ℕ) :
    amount b j u (spend s t n)=n*amount b j u s+amount b j u t:=by
  simp only [spend,amount]
  ring

theorem price_witness {P Q:Jet} {s t:Shape} {n:ℕ} (a : Active I) (nd:¬dual I)
    (pair:ProperPair P Q) (pc:RowCaps P s) (pc':RowCaps P t) (qc:RowCaps Q t)
    (p:toJet P∈I) (q:toJet Q∈I) (js:s.J≤s.B) (jt:t.J≤t.B)
    (ns:n<K1.p) (us:s.U<K1.p) (smallX:sectionDegree I 1<K1.p)
    (big:s.U*t.J+t.U*s.J<n*sectionDegree I 1)
    {T:Finset K1.K} {Z₀:K1.K→K1.K} {A:K1.K→Polynomial K1.K}
    (on:∀ z∈T,OnJet I (Z₀ z) (A z)) (inj:Set.InjOn A T)
    {req d:ℕ} (size:d<req) (small:d<K1.p) (deg:∀z∈T,(A z).natDegree ≤ d)
    {ι:Type} [Fintype ι] (node w:ι→K1.K) (xs:Function.Injective node)
    (ratio:Fintype.card ι - d ≤ 3*(req-d))
    (fit:∀z∈T,∃ B:Finset ι,req≤B.card∧∀i∈B,(A z).eval (node i)=w i) :
    (∃G:ODE,ODECaps G s.B s.J ∧ fixedOn G I) ∨
    T.card ≤ 3*dot (weight (bill I d (spend s t n)) 0) (sectionDegree I):= by
  obtain ⟨G,face⟩:=make_axis a nd smallX
  rcases ir_smooth a pair.left_ne p pc us with e|⟨D,id,dc,dm,h⟩
  · exact Or.inl e
  obtain ⟨E,em,ec,de⟩:=new_pair pair p q pc' qc id
  obtain ⟨R,i,i2,i3,r,hx,cap⟩:=get_chart a de dc ec dm em ns
    (d_axis 0 (by decide) (by decide) G) (d_axis 1 (by decide) (by decide) G)
    face.ax face.der h big
  have sj:(spend s t n).J≤(spend s t n).B:=Nat.add_le_add (Nat.mul_le_mul_left n js) jt
  apply Or.inr
  exact chart_bound sj a face i2 i3 dm r hx
    (fun b j u=>by rw [w_spend];exact cap b j u) on inj size small deg node w xs ratio fit

end Band78A1.Chart90
end

