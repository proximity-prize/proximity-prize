import ProximityPrize.SubmissionLower.Cycles95
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
namespace Jet91
open K1_13 (Shape)
open K1_13_6 K1_13_6_2
open PolyCycle91
open scoped Pointwise

private theorem product95 {A:Shape} {a:GeoJets5} (ha:Base A a)
    {P Q:Wide} {x y:GeoJets5} (hx:x∈Submodule.span GeoField (band A a P))
    (hy:y∈Submodule.span GeoField (band A a Q)):
    x*y∈Submodule.span GeoField (band A a (Plus P Q)):=by
  have he: Submodule.span GeoField (band A a P)*Submodule.span GeoField (band A a Q) ≤
      Submodule.span GeoField (band A a (Plus P Q)):=by
    rw [Submodule.span_mul_span,Submodule.span_le]
    rintro _ ⟨_,u,_,v,rfl⟩
    exact mult_mem ha u v
  exact he (Submodule.mul_mem_mul hx hy)

private theorem power95 {A:Shape} {a:GeoJets5} (ha:Base A a)
    {P:Wide} {x:GeoJets5} (hx:x∈Submodule.span GeoField (band A a P)) (n:ℕ) :
    x^n∈Submodule.span GeoField (band A a (Scale n P)):=by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Submodule.subset_span (one_mem _ _ _)
  | succ n ih =>
    rw [pow_succ,scale_add,scale_one]
    exact product95 ha ih hx

private theorem liftpow95 {A:Shape} {a:GeoJets5} (ha:Base A a)
    (hj:A.t≤A.j) {P:Wide} {x:GeoJets5}
    (hx:x∈Submodule.span GeoField (band A a P)) (n:ℕ) (hn:n≤6) :
    x^n∈Submodule.span GeoField (band A a (Scale 2 (six95 P))):=by
  have hfree:Submodule.span GeoField (band A a P) ≤
      Submodule.span GeoField (band A a (Free95 P)):=by
    apply Submodule.span_le.mpr
    rintro _ ⟨m,hm,rfl⟩
    apply Submodule.subset_span
    refine ⟨m,?_,rfl⟩
    change Allowed A P m at hm
    change Allowed A (Free95 P) m
    have := Nat.mul_le_mul_left (2*(m 4-P.u)) hj
    have hmx:=hm.2.1
    exact ⟨hm.1,hm.2.1,by
      change _+2*(m 4-P.u)*A.t≤P.L.j
      omega,hm.2.2.2⟩
  have hone : (1:GeoJets5)∈Submodule.span GeoField (band A a (Scale (6-n) (Free95 P))):=
    Submodule.subset_span (one_mem _ _ _)
  have he:Scale 2 (six95 P)=Scale (n+(6-n)) (Free95 P):=by
    rw [Nat.add_sub_of_le hn]
    simp [Scale,six95,Shape.scale,Nat.mul_assoc,← Nat.mul_assoc 2 3]
  rw [he,scale_add]
  simpa only [mul_one] using product95 ha (power95 ha (hfree hx) n) hone

theorem basis95 {A:Shape} {a:GeoJets5} (ha:Base A a) (hj:A.t≤A.j)
    (C:Fin 5→Wide) (hu:1≤(C 4).u) (hb:1≤(C 4).L.b) (hi:4≤(C 4).L.j) (ht:2≤(C 4).L.t):
    Cycle95.Basis (raws A a C) (forms95 A a C):=by
  refine ⟨fun _=>one_mem _ _ _,single_mem A a _ hu hb hi ht,unit95 A a C,?_,?_⟩
  · intro v
    refine ⟨4,?_⟩
    apply single_mem A a (Scale 2 (six95 (C 4)))
    all_goals simp only [Scale,six95,Free95,Shape.scale];omega
  · intro i D hD
    exact liftpow95 ha hj (P:=C i) hD

theorem caps_basis95 {p:Shape} {a:GeoJets5} (ha:Base (delta p) a)
    (hj:3*p.t≤p.j) (ht:2≤p.t) (q r:Shape):
    Cycle95.Basis (raws (delta p) a (caps p q r)) (forms95 (delta p) a (caps p q r)):=by
  obtain ⟨hu,hb,hi,h⟩ := last_max p q r
  exact basis95 ha (by simp only [delta];omega) _ hu hb hi h

theorem stretch_basis95 {p:Shape} {a:GeoJets5} (ha:Base (delta p) a)
    (hj:3*p.t≤p.j) (ht:2≤p.t) (q r:Shape):
    Cycle95.Basis (raws (delta p) a (stretch (caps p q r)))
      (forms95 (delta p) a (stretch (caps p q r))):=by
  obtain ⟨hu,hb,hi,h⟩ := last_max p q r
  apply basis95 ha (by simp only [delta];omega)
  all_goals simp only [stretch,ite_true,Scale,Shape.scale];omega

theorem stretch_curve95 {p:Shape} {a:GeoJets5} (ha:Base (delta p) a)
    (ht:2≤p.t) (hb:p.j≤p.b) (hj:3*p.t≤p.j) (q r:Shape)
    (P:Ideal GeoJets5) (hdim:K1_13_6_2_4.DimLE P 1):
    Cycle95.degree (forms95 (delta p) a (stretch (caps p q r))) P {4} =
    (120:ℚ)*Cycle95.degree (forms95 (delta p) a (caps p q r)) P {4}:=by
  unfold Cycle95.degree
  rw [←mul_div_assoc]
  apply congrArg (· / _)
  refine mixedDegree_scale4_curve _ (unit95 _ _ _) 120 (by decide)
    _ (fun i hi=>by simp [forms95,forms,stretch,hi]) (unit95 _ _ _) ?_ _ hdim
  simp only [forms95,forms,stretch,ite_true,last_lam]
  exact (pow95 ha (broad_lam hb hj ht (k:=133669) (by omega)) 120).symm

end Jet91

