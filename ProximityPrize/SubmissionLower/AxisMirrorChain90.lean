import ProximityPrize.SubmissionLower.AxisMirrorWindow90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90.Mirror
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {parents:Finset Surface} {H F : Equation} {P Q : Jet} {G:Pade.Row SeedField} {i k t:ℕ}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

variable {s:Slice} {N:Native G}

set_option backward.isDefEq.respectTransparency true in
private theorem nullity (U:Submodule FX Jet) [Module.Finite FX U] (f:U→ₗ[FX] Equation) :
    finrank FX f.range + finrank FX f.ker = finrank FX U := by
  have ht:=LinearMap.finrank_range_add_finrank_ker (K:=FX) (V:=↥U) (V₂:=Equation) f
  exact ht

theorem advance (gp:G.primitive) (r:Ready s N H)
    (wh:NativeWitnessBank.witnessed N parents H) (hi:Within s N)
    (on:s.active t=true) (less:t<k)
    {V:Submodule FX Jet} [Module.Finite FX V] (w:Uses s parents N (k+s.z) t V) :
    ∃ V':Submodule FX Jet, Module.Finite FX V' ∧ Uses s parents N (k+s.z) (t+1) V' ∧
      finrank FX V ≤ s.row t k + finrank FX V' := by
  let f:V→ₗ[FX] Equation :=(proj N (s.j t)).comp V.subtype
  let ker:f.ker→ₗ[FX] Jet:=V.subtype.comp f.ker.subtype
  have ki : Function.Injective ker:=V.subtype_injective.comp f.ker.subtype_injective
  have dvd (p:f.ker) : N.poly∣ker p :=
    proj_zero N gp (zone gp r (w p.val.val p.val.property)).top (LinearMap.mem_ker.mp p.property)
  obtain ⟨g,inj,eq⟩:=quotient_map (V:=↥f.ker) ker ki N.primitive.ne_zero dvd
  refine ⟨g.range,inferInstance,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    rw [pow_succ,mul_assoc,←eq]
    exact w _ p.val.property
  · rw [←nullity V f,LinearMap.finrank_range_of_inj inj,Slice.row,on,Bool.cond_true,if_pos less]
    have pay:=proj_bound gp r wh hi w
    rw [show k+s.z-t=s.z+(k-t) by omega, Slice.earlier, Nat.mul_add, Nat.mul_add,
      ←Nat.sub_sub, ←Nat.sub_sub] at pay
    exact Nat.add_le_add_right pay _

theorem chain (gp:G.primitive) (r:Ready s N H)
    (wh:NativeWitnessBank.witnessed N parents H) (hi:Within s N)
    (m:ℕ) (cap:t+m=901) (tk:t≤k)
    {V:Submodule FX Jet} [Module.Finite FX V] (w:Uses s parents N (k+s.z) t V) :
    finrank FX V ≤ ∑ i∈range m, s.row (t+i) k := by
  induction m generalizing t V with
  | zero=>
    have lim:=slot_cap gp r w
    have no:s.active t=false:=Bool.eq_false_iff.mpr (fun z=>by have:=(s.on t).mp z;omega)
    rw [Slice.edge,no,Bool.cond_false] at lim
    exact lim.trans (Nat.zero_le _)
  | succ m ih=>
    by_cases on:s.active t=true
    · rw [sum_range_succ',Nat.add_zero,add_comm]
      by_cases last:t=k
      · subst k
        have lim:=slot_cap gp r w
        rw [Slice.row,on,Bool.cond_true,if_neg (Nat.lt_irrefl _),if_pos rfl]
        rw [Slice.edge,on,Bool.cond_true] at lim
        exact lim.trans (Nat.le_add_right ..)
      obtain ⟨V',inst,u,bound⟩:=advance gp r wh hi on (by omega) w
      refine bound.trans (Nat.add_le_add_left ?_ _)
      convert ih (t:=t+1) (by omega) (by omega) u using 1
      refine sum_congr rfl ?_
      intro i _
      rw [show t+(i+1)=t+1+i by omega]
    · have lim:=slot_cap gp r w
      rw [Slice.edge,Bool.eq_false_iff.mpr on,Bool.cond_false] at lim
      exact lim.trans (Nat.zero_le _)

theorem reaches (cpos:0<s.c) (wide:2*s.c≤s.n) (act:s.active t=true) (low:t<s.force k) :
    s.ordinate t ≤ s.n*(k-t) := by
  obtain ⟨ta,ct,_,_⟩:=(s.on t).mp act
  unfold Slice.force at low
  simp only [lt_min_iff] at low
  have v:0<s.n-(2*s.c-1):=by omega
  have bound:=(Nat.le_div_iff_mul_le v).mp (Nat.succ_le_of_lt low.2)
  have stab:=Nat.mul_le_mul_left (s.c-1) (show s.j t≤900-t from min_le_left ..)
  have tmp : 0<(t+1)*(s.n-(2*s.c-1)):=Nat.mul_pos (Nat.succ_pos _) v
  have right:=Nat.le_of_lt (Nat.lt_of_sub_pos (tmp.trans_le bound))
  unfold Slice.ordinate Slice.b
  zify [ta,ct,low.1,show 1≤s.c by omega,show 1≤2*s.c by omega,show 2*s.c-1≤s.n by omega,
    show 1≤s.n*k+(s.n-(2*s.c-1)) by omega,
    right] at bound stab ⊢
  linarith

theorem extract (gp:G.primitive) (r:Ready s N H)
    (wh:NativeWitnessBank.witnessed N parents H)
    (cpos:0<s.c) (wide:2*s.c≤s.n)
    (u:Held s parents k P) (less:t≤s.force k) : N.poly^t∣P := by
  induction t with
  | zero=>simp
  | succ t ih=>
    obtain ⟨Q,eq⟩:=ih (by omega)
    by_cases qn:Q=0
    · simp [eq,qn]
    have x:Held s parents k (N.poly^t*Q):=eq ▸ u
    obtain ⟨act,b⟩:=shrink90 gp r x qn
    have d : N.poly∣Q := by
      apply proj_zero N gp b.top
      by_contra nz
      have low := natDegree_le_of_dvd (proj_dvd gp r wh x) nz
      rw [natDegree_pow] at low
      have high:=proj_upper gp r x
      have limit:=reaches cpos wide act (k:=k) (by omega)
      have hd:=Nat.mul_le_mul_left (k-t) r.order
      rw [Nat.mul_comm s.n] at limit
      omega
    rw [eq,pow_succ]
    exact mul_dvd_mul_left _ d

theorem count (gp:G.primitive) (r:Ready s N H)
    (wh:NativeWitnessBank.witnessed N parents H)
    (cpos:0<s.c) (wide:2*s.c≤s.n) (lite:Bool) (hi:lite=false→Within s N)
    (V:Submodule FX Jet) [Module.Finite FX V] (w:∀ P∈V,Held s parents k P) :
    finrank FX V ≤ s.cost lite k := by
  cases lite with
  | false=>
    have h:Uses s parents N k 0 V:=by intro P p;rw [pow_zero,one_mul];exact w _ p
    rw [Slice.cost,Bool.cond_false]
    split
    · exact slot_cap gp r h
    · have h' : Uses s parents N (k-s.z+s.z) 0 V:=by rwa [Nat.sub_add_cancel (by omega)]
      have b:=chain gp r wh (hi rfl) 901 (by omega) (by omega) h'
      simpa only [Slice.fee,zero_add] using b
  | true=>
    let t:=s.force k
    obtain ⟨f,inj,eq⟩:= quotient_map V.subtype V.subtype_injective (pow_ne_zero t N.primitive.ne_zero)
      (fun p=>extract gp r wh cpos wide (w p.val p.property) le_rfl)
    rw [←LinearMap.finrank_range_of_inj inj]
    apply slot_cap gp r (V:=f.range) (t:=t) (parents:=parents) (k:=k)
    rintro _ ⟨p,rfl⟩
    rw [←eq];exact w _ p.property

end Research6966.AxisWitness89.Ray90.Mirror
end

