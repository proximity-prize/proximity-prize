import ProximityPrize.SubmissionLower.PolarInc90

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
open K1_14_2 (UsesSeed)
open K1_14_2_2 (fixedIncl ODECaps)
open K1_14_3R (fixed_of_no_seed)
open K1_14_2_2_2_1 (divisor_caps)

lemma pos_seed {F:Ambient} (pos:0<W 0 0 1 F) (cap:W 0 0 1 F<K1.p) :
    ∃i:Fin 4, (i=0 ∨ i=1) ∧ pderiv i F≠0:=by
  obtain ⟨d,hd,hpos⟩:=Finset.lt_sup_iff.mp pos
  have hc : d.weight (wage 0 0 1)<K1.p :=
    (Finset.le_sup (f:=fun e:Fin 4 →₀ ℕ=>e.weight (wage 0 0 1)) hd).trans_lt cap
  have eq:d.weight (wage 0 0 1)=d 0+d 1:=by
    simp [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_succ,wage]
  obtain ⟨i,hi,hup,hult⟩ : ∃i:Fin 4,(i=0∨i=1)∧0<d i∧d i<K1.p := by
    by_cases h:0<d 0
    · exact ⟨0,Or.inl rfl,h,by omega⟩
    · exact ⟨1,Or.inr rfl,by omega,by omega⟩
  let m:=d-Finsupp.single i 1
  have hsum:m+Finsupp.single i 1=d:=tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hup)
  have hm:(m i).succ=d i:=by
    change m i+1=d i
    simpa only [Finsupp.add_apply,Finsupp.single_eq_same] using congrArg (fun a:Fin 4 →₀ ℕ=>a i) hsum
  have nz:(↑(d i):FX)≠0:=by
    intro hz
    exact hult.not_ge (Nat.le_of_dvd hup ((CharP.cast_eq_zero_iff FX K1.p _).mp hz))
  have ne:(pderiv i F).coeff m≠0:=by
    rw [coeff_pderiv,←Nat.cast_succ,hm,hsum]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hd) nz
  exact ⟨i,hi,fun e=>ne (by simp [e])⟩

lemma fixed_if_null {F:Jet} {s:Shape} (nz:F≠0) (cap:RowCaps F s) (mem:toJet F∈I)
    (nul: W 0 0 1 (toJet F)=0) :
    ∃G:ODE,ODECaps G s.B s.J ∧ fixedOn G I:=by
  have no:¬UsesSeed F:=by
    rintro ⟨j,i,pos⟩
    obtain ⟨d,hd,hp⟩:=Finset.lt_sup_iff.mp pos
    have e:=(w_jet F 0 0 1 0).mp nul.le j i d (MvPolynomial.mem_support_iff.mp hd)
    simp only [zero_mul,zero_add,one_mul] at e
    exact hp.not_ge e
  obtain ⟨G,he⟩:=fixed_of_no_seed F no
  change fixedIncl G=F at he
  subst F
  refine ⟨G,⟨fun z=>nz (by simp [z]),?_,?_⟩,mem⟩
  · have n:G≠0:=fun z=>nz (by simp [z])
    have v:G.coeff G.natDegree ≠0:=by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr n
    have ht:=leadingCoeff_ne_zero.mpr v
    rw [←coeff_natDegree] at ht
    apply (cap G.natDegree (G.coeff G.natDegree).natDegree ?_).2.1
    simpa [fixedIncl,K1_14_3.fixedEmbedding,Polynomial.coeff_map] using ht
  · intro j i he
    apply (cap j i ?_).1
    simpa [fixedIncl,K1_14_3.fixedEmbedding,Polynomial.coeff_map] using he
open K1_14 (Seeds Equation)
local instance (priority := 5000) : CommRing Equation := @AddMonoidAlgebra.commRing Seeds ℕ inferInstance _
local instance (priority := 5000) : CommRing Jet := @AddMonoidAlgebra.commRing Equation ℕ inferInstance _
local instance : UniqueFactorizationMonoid FX := PrincipalIdealRing.to_uniqueFactorizationMonoid
local instance : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
local instance : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D:=Seeds)
local instance : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D:=Equation)

lemma ir_mem {F:Jet} (act:Active I) (nz:F≠0) (mem:toJet F∈I) :
    ∃D:Jet,Irreducible D ∧ D∣F ∧ toJet D∈I:=by
  induction F using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (nz rfl)
  | h₂ v hu => exact False.elim (act.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ mem (hu.map toJet)))
  | h₃ g f gn pf ih =>
    rw [map_mul] at mem
    rcases act.prime.mem_or_mem mem with mf|mg
    · exact ⟨f,pf.irreducible,dvd_mul_right _ _,mf⟩
    obtain ⟨D,id,d,m⟩:=ih gn mg
    exact ⟨D,id,d.trans (dvd_mul_left _ _),m⟩

lemma ir_smooth {F:Jet} {s:Shape} (act:Active I) (nz:F≠0)
    (mem:toJet F∈I) (cap:RowCaps F s) (small:s.U<K1.p) :
    (∃G:ODE,ODECaps G s.B s.J ∧ fixedOn G I) ∨
    ∃D:Jet,Irreducible D ∧ RowCaps D s ∧ toJet D∈I ∧
       (pderiv 0 (toJet D)∉I ∨ pderiv 1 (toJet D)∉I):=by
  let R (n:ℕ):=∃ D:Jet,D≠0 ∧ toJet D∈I ∧ RowCaps D s ∧ W 0 0 1 (toJet D)=n
  have some:∃n,R n:=⟨_,F,nz,mem,cap,rfl⟩
  obtain ⟨E,en,em,ec,ew⟩:=Nat.find_spec some
  obtain ⟨D,ir,d,m⟩:=ir_mem act en em
  have dc:=divisor_caps en ec d
  have pos : W 0 0 1 (toJet D)≤Nat.find some:=by
    obtain ⟨T,eq⟩:=d
    have dn:toJet D≠0:=by
      rw [K1_14_2_2_4_1.toJet_equiv]
      exact fun he=>ir.ne_zero (K1_14_2_2_4_1.ambientToJet.symm.injective (he.trans (map_zero _).symm))
    have tn:toJet T≠0:=by
      rw [K1_14_2_2_4_1.toJet_equiv]
      intro he
      have z:T=0:=K1_14_2_2_4_1.ambientToJet.symm.injective (he.trans (map_zero _).symm)
      exact en (by rw [eq,z,mul_zero])
    rw [←ew,eq,map_mul,W,W,weightedTotalDegree_mul _ _ _ dn tn]
    exact Nat.le_add_right _ _
  by_cases z:W 0 0 1 (toJet D)=0
  · exact Or.inl (fixed_if_null ir.ne_zero dc m z)
  have wsmall : W 0 0 1 (toJet D)<K1.p:=lt_of_le_of_lt (by
    simpa [amount] using (w_caps _ _).mp dc 0 0 1) small
  obtain ⟨i,hi,ne⟩:=pos_seed (Nat.pos_of_ne_zero z) wsmall
  have good:pderiv i (toJet D)∉I:=by
    intro bad
    obtain ⟨T,eq⟩:=jet_universal (pderiv i (toJet D))
    have tc:RowCaps T s:=by
      rw [w_caps,eq]
      exact fun b j u=> w_pd _ ((w_caps _ _).mp dc b j u)
    have tn:T≠0:=fun v=> ne (by rw [←eq,v,map_zero])
    have tm:toJet T∈I:=by rw [eq]; exact bad
    have mn := Nat.find_min' some (show R (W 0 0 1 (toJet T)) from ⟨T,tn,tm,tc,rfl⟩)
    have ht:=weightedTotalDegree_pderiv_le_sub (wage 0 0 1) i (toJet D)
    change W 0 0 1 (pderiv i (toJet D))≤W 0 0 1 (toJet D)-wage 0 0 1 i at ht
    have hu:wage 0 0 1 i=1:=by rcases hi with rfl|rfl <;>rfl
    rw [hu] at ht
    rw [eq] at mn
    omega
  exact Or.inr ⟨D,ir,dc,m,by rcases hi with rfl|rfl; exact Or.inl good; exact Or.inr good⟩

end Band78A1.Chart90
end

