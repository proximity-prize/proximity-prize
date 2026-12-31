import ProximityPrize.SubmissionLower.FastScalar14
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F:Type} [Field E] [Field F]
   {n m i j:ℕ} {x y:F}
variable {k H:Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d:Derivation ℤ E E} {δ:Derivation ℤ H H} {v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q:Polynomial F} {δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g:ℕ} {φ:MvPolynomial Coord E →+*F} {ψ:MvPolynomial Coord E →+*H}
  {M:Motion E Coord} {f:Family} {b:f.Basis} {ι:K →+*E} {u:E} {s:ℕ}
def planePoint (E H:Type) [Field E] [Field H] [Algebra (Polynomial F) H] [Algebra E H]
    (P Q:Polynomial F):MvPolynomial Coord E →ₐ[E] H:=
  MvPolynomial.aeval (fun i:Coord=> if i=3 then 0 else newJet H P Q i)
structure PlaneOld (k:Type) [Field k] [Algebra k F] [Algebra (Polynomial k) E]
    (φ:MvPolynomial Coord E →+*F) (δ₀:Derivation ℤ F F) (P Q:Polynomial F):Prop where
  old:Physical δ₀ (baseMap φ (algebraMap (Polynomial k) E Polynomial.X))
    (φ (MvPolynomial.X 0)) P Q
  scale: ∀ a:k,baseMap φ (lifted E a)=algebraMap k F a
  fixed: ∀ a:k,δ₀ (algebraMap k F a)=0
  jets: ∀ i:Coord,φ (MvPolynomial.X i)=if i=3 then 0 else δ₀^[i.val] (φ (MvPolynomial.X 0))
variable [Algebra E H] [Algebra k F]
variable (h:PlaneOld k φ δ₀ P Q) (hf:Fresh k F E H)
theorem q114 (P Q:Polynomial F) (i:Coord) :
    planePoint E H P Q (MvPolynomial.X i)=if i=3 then 0 else newJet H P Q i:=by
  rw [planePoint,MvPolynomial.aeval_X]
include h hf in
theorem PlaneOld.specialize :
    RingHom.ker (planePoint E H P Q).toRingHom≤RingHom.ker φ:=by
  refine q277 (v:=baseMap φ (ν Polynomial.X)) (fun a=> ?_) (fun i=> ?_)
  · change Same _ _ (planePoint E H P Q (MvPolynomial.C a))
    rw [show planePoint E H P Q (MvPolynomial.C a)=algebraMap E H a from
      (planePoint E H P Q).commutes _]
    exact hf.same (baseMap φ) h.scale a
  · change Same _ _ (planePoint E H P Q (MvPolynomial.X i))
    rw [h.jets i,q114]
    split
    · exact ⟨0,1,by simp,by simp,by simp⟩
    exact h.old.same_jet i
include h hf in
theorem PlaneOld.lift (R:MvPolynomial Coord (Polynomial k))
    (hR:Sheet Fin.val N g R) (hs:φ (MvPolynomial.map ν R)=0)
    (hn: ∀ i< g+N*102332,(i+1:F)≠0) :
    planePoint E H P Q (MvPolynomial.map ν R)=0:=by
  have hq:Q≠0:=fun hh=> h.old.live (by rw [hh,eval_zero])
  refine Cleared.q278 (q396 (φ:=φ)
    (ψ:=(planePoint E H P Q).toRingHom) ?_ ?_ h.old.right h.old.den hR)
    h.old.deriv hq hn hs
  · intro p
    refine ⟨p.map (algebraMap k F),q26 _ h.fixed _,?_,?_,?_⟩
    · exact (natDegree_map_le ..).trans (by omega)
    · rw [pow_zero,mul_one,q101 (baseMap φ) h.scale]
      rfl
    · rw [pow_zero,mul_one,←hf]
      exact ((planePoint E H P Q).commutes _).symm
  · intro j
    change Cleared _ _ _ _ _ _ (planePoint E H P Q (MvPolynomial.X j))
    rw [h.jets j,q114]
    split
    · exact Cleared.zero
    exact h.old.jet_cleared _
theorem PlaneOld.extend {R:MvPolynomial Coord E} (h:PlaneOld k φ δ₀ P Q) (hf:Fresh k F E H)
    (hchar: ∀ i:ℕ,i+1< 2130706433→(i+1:E)≠0)
    (hR:R∈RingHom.ker φ) (hr:ShortEq k R) :
    R∈RingHom.ker (planePoint E H P Q).toRingHom:=by
  obtain ⟨S,N',g',hs,hn,rfl⟩:=hr
  refine h.lift hf S hs hR ?_
  intro i hi
  have hh:=(map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr
    (hchar i (by omega))
  rwa [map_add,map_natCast,map_one] at hh
end Aster71
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F:Type} [Field E] [Field F]
   {n m i j:ℕ} {x y:F}
variable {k H:Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d:Derivation ℤ E E} {δ:Derivation ℤ H H} {v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q:Polynomial F} {δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g:ℕ} {φ:MvPolynomial Coord E →+*F} {ψ:MvPolynomial Coord E →+*H}
  {M:Motion E Coord} {f:Family} {b:f.Basis} {ι:K →+*E} {u:E} {s:ℕ}
variable {R:MvPolynomial Coord E}
def planeMotion (d:Derivation ℤ E E) (Q:MvPolynomial Coord E):=
  Implicit.motion d (after 2) Q 2 0
theorem q474 (d:Derivation ℤ E E) (Q:MvPolynomial Coord E) :
    (planeMotion d Q).differential d Q=0:=by
  have h:=Implicit.delta_Q d (after 2) Q 2
  rw [Implicit.delta,dr_apply] at h
  unfold planeMotion Motion.differential
  rw [dr_apply]
  simp only [Implicit.motion,mul_assoc]
  rw [←mul_sum,←mul_add,h,mul_zero]
theorem q210 (d:Derivation ℤ E E) (Q:MvPolynomial Coord E) :
    (planeMotion d Q).differential d (planeMotion d Q).D =
      (planeMotion d Q).D*(planeMotion d Q).R:=by
  have he (P:MvPolynomial Coord E) :
      (planeMotion d Q).differential d P =
        pderiv 2 Q*(Implicit.delta d (after 2) Q 2 P):=by
    unfold planeMotion Motion.differential Implicit.delta
    rw [dr_apply,dr_apply]
    simp only [Implicit.motion,mul_add,mul_sum,mul_assoc]
  rw [he]
  simp only [planeMotion,Implicit.motion,Derivation.leibniz,smul_eq_mul]
  ring
theorem q475 (d:Derivation ℤ E E) (R:MvPolynomial Coord E)
    (i:Coord) (hi:i< 2) :
    (planeMotion d R).v i=(planeMotion d R).D*MvPolynomial.X ⟨i.val+1,by omega⟩:=by
  simp only [planeMotion,Implicit.motion,Implicit.W,ite_eq_right hi.ne,sub_zero,after,
    dite_eq_left hi,mul_assoc]
theorem Orbit.q153 (h:Orbit φ (planeMotion d R) d δ₀) :
    ∀ i:Coord,i≤2→φ (MvPolynomial.X i)=δ₀^[i.val] (φ (MvPolynomial.X 0)):=by
  have he (i:Coord) (hi:i< 2) :
      φ (MvPolynomial.X ⟨i.val+1,by omega⟩)=δ₀ (φ (MvPolynomial.X i)):=by
    have hh:=h.coeff (MvPolynomial.X i)
    rw [Motion.differential,dr_X,q475 _ _ i hi,map_mul] at hh
    exact mul_left_cancel₀ h.denom hh
  intro i hi
  fin_cases i
  · rfl
  · exact he 0 (by decide)
  · exact (he 1 (by decide)).trans (congrArg δ₀ (he 0 (by decide)))
  · exact False.elim ((by decide: ¬(3:Fin 4)≤2) hi)
theorem q476 (hd: ∀ c,δ (ψ (C c))=ψ (C (d c)))
    (hv: ∀ i:Coord,i≠2→ψ (M.v i)=ψ M.D*δ (ψ (MvPolynomial.X i)))
    (R:MvPolynomial Coord E) :
    ψ (M.differential d R) - ψ M.D*δ (ψ R) =
      (ψ (M.v 2) - ψ M.D*δ (ψ (MvPolynomial.X 2)))*ψ (pderiv 2 R):=by
  induction R using MvPolynomial.induction_on with
  | C c=> rw [Motion.differential,dr_C,map_mul,hd,pderiv_C,map_zero,mul_zero,sub_self]
  | add p q hp hq =>
    simp only [map_add]
    linear_combination hp+hq
  | mul_X p i hp =>
    have hi:ψ (M.differential d (MvPolynomial.X i)) - ψ M.D*δ (ψ (MvPolynomial.X i)) =
        (ψ (M.v 2) - ψ M.D*δ (ψ (MvPolynomial.X 2)))*ψ (pderiv 2 (MvPolynomial.X i)):=by
      rw [Motion.differential,dr_X]
      by_cases he:i=2
      · subst i; rw [pderiv_X_self,map_one,mul_one]
      rw [pderiv_X_of_ne he,map_zero,mul_zero,hv i (by omega),sub_self]
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul]
    linear_combination ψ p*hi+ψ (MvPolynomial.X i)*hp
theorem q967 (hd: ∀ c,δ (ψ (C c))=ψ (C (d c)))
    (hv: ∀ i:Coord,i≠2→ψ (M.v i)=ψ M.D*δ (ψ (MvPolynomial.X i)))
    (hq:ψ R=0) (hp:ψ (pderiv 2 R)≠0) (hM:M.differential d R=0)
    (hD:ψ M.D≠0) (hr:M.differential d M.D=M.D*M.R):Orbit ψ M d δ:=by
  have hh:=q476 hd hv R
  rw [hq,hM,map_zero,map_zero,mul_zero,sub_zero] at hh
  have he:=(mul_eq_zero.mp hh.symm).resolve_right hp
  have h (p:MvPolynomial Coord E):=q476 hd hv p
  have ha (p:MvPolynomial Coord E):ψ (M.differential d p)=ψ M.D*δ (ψ p):=by
    apply sub_eq_zero.mp
    rw [h,he,zero_mul]
  refine ⟨ha,hD,mul_left_cancel₀ hD ?_⟩
  rw [←ha,hr,map_mul]
end Aster71
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F:Type} [Field E] [Field F]
   {n m i j:ℕ} {x y:F}
variable {k H:Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d:Derivation ℤ E E} {δ:Derivation ℤ H H} {v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q:Polynomial F} {δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g:ℕ} {φ:MvPolynomial Coord E →+*F} {ψ:MvPolynomial Coord E →+*H}
  {M:Motion E Coord} {f:Family} {b:f.Basis} {ι:K →+*E} {u:E} {s:ℕ}
variable {R:MvPolynomial Coord E}
variable [Algebra k F] [Algebra E H]
theorem PlaneOld.orbit (h:PlaneOld k φ δ₀ P Q)
    (hf:Fresh k F E H) (he:NaturalDeriv k d) (hd:NaturalDeriv F δ)
    (hR:planePoint E H P Q R=0) (hs:φ (pderiv 2 R)≠0) :
    Orbit (planePoint E H P Q).toRingHom (planeMotion d R) d δ:=by
  let g:=planePoint E H P Q
  have hp:g (pderiv 2 R)≠0:=fun h'=> hs (h.specialize hf h')
  have hD:g (planeMotion d R).D≠0:=by
    change g (pderiv 2 R*pderiv 2 R)≠0
    rw [map_mul]
    exact mul_ne_zero hp hp
  refine q967 ?_ ?_ hR hp (q474 ..) hD (q210 ..)
  · intro c
    change δ (g (C c))=g (C (d c))
    have hc (a:E):g (C a)=algebraMap E H a:=g.commutes a
    rw [hc,hc,hf.deriv he hd]
  · intro i hi
    by_cases hi₃:i=3
    · subst i
      change g ((planeMotion d R).v 3)=g (planeMotion d R).D*δ (g (MvPolynomial.X 3))
      have hz:(planeMotion d R).v 3=0:=by
        simp [planeMotion,Implicit.motion,Implicit.W,after]
      unfold g
      rw [hz,map_zero,q114,ite_eq_left rfl,map_zero,mul_zero]
    have hil:i< 2:=by omega
    have his:(⟨i.val+1,by omega⟩:Coord)≠3:=by intro hh; have hf:=congrArg Fin.val hh; change i.val+1=3 at hf; omega
    change g ((planeMotion d R).v i)=g (planeMotion d R).D*δ (g (MvPolynomial.X i))
    rw [q475 _ _ i hil,map_mul]
    congr 1
    unfold g
    rw [q114,q114,ite_eq_right his,ite_eq_right hi₃,h.old.new_value hd,h.old.new_value hd]
    exact Function.iterate_succ_apply' _ _ _
theorem Reconstruction.q966 (h:Reconstruction φ b ι (ν Polynomial.X)
    (planeMotion d R) d n s) (he:NaturalDeriv k d)
    (hc: ∀ c:k,baseMap φ (lifted E c)=algebraMap k F c)
    (hc': ∀ a,d (ι a)=0) (hf: ∀ i,nodeAt ι (ν Polynomial.X) i≠0)
    (hn:0< n) (hs:s≤37236)
    (hx:φ (MvPolynomial.X 3)=0) :
    PlaneOld k φ h.deriv h.num h.den:=by
  refine ⟨h.physical hc' he.var hf hn hs,hc,?_,?_⟩
  · intro c
    have hd:h.deriv (baseMap φ (lifted E c)) =
        baseMap φ (d (lifted E c)):=h.orbit.base _
    rw [←hc,hd,he.constant,map_zero]
  intro i
  split
  · subst i
    exact hx
  exact h.orbit.q153 i (by omega)
end Aster71
end
end
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F:Type} [Field E] [Field F]
   {n m i j:ℕ}
variable {k H:Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d:Derivation ℤ E E} {δ:Derivation ℤ H H} {v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q:Polynomial F} {δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g:ℕ} {φ:MvPolynomial Coord E →+*F} {ψ:MvPolynomial Coord E →+*H}
  {M:Motion E Coord} {f:Family} {b:f.Basis} {ι:K →+*E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+*H} {z w:H}
variable {r:Rate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
  {κ₀:K →+*k} {a e:ℚ}
variable [Algebra k F] [Infinite E]
theorem Reconstruction.q209
    (g:Reconstruction φ b ι (ν Polynomial.X) (planeMotion d R) d n r.x)
    (hc: ∀ c:k,baseMap φ (lifted E c)=algebraMap k F c)
    (hi:ι=(lifted E).comp κ₀) (hd:NaturalDeriv k d)
    (hf: ∀ i,nodeAt ι (ν Polynomial.X) i≠0)
    (hchar: ∀ i:ℕ,i+1< 2130706433→(i+1:E)≠0)
    (hr:r.Valid b.d) (hn:2*r.x+1000000≤n) (hn':n≤2130706433)
    (hW:(planeMotion d R).Small W s) (hw: ∀ j,j≠0→1≤W j) (hs:0< s)
    (hz:φ (MvPolynomial.X 3)=0)
    (hR:R∈RingHom.ker φ) (hR':ShortEq k R)
    (hcut:ChartBound k (RingHom.ker φ)
      ((planeMotion d R).check d b ι (ν Polynomial.X) n r.x) m)
    (hm:dim (RingHom.ker φ)=m+1)
    (he:(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff< e)
    (ha:e*2^(m+1)*((51000*s:ℕ):ℚ)^m≤((m+1:ℕ):ℚ)*a) :
    Cap (coeffRank k g.A g.B) (m+1) a:=by
  let H:=FractionRing (Polynomial F)
  letI:=(freshMap k E F H).toAlgebra
  have h:Fresh k F E H:=fun p=> q140 p
  obtain ⟨δ,hδ⟩:=q100 F H
  let θ:=planePoint E H g.num g.den
  have hp:0< n:=by omega
  have hι (a:K):d (ι a)=0:=by rw [hi,RingHom.comp_apply,hd.constant]
  have ho:=g.q966 hd hc hι hf hp hr.bounds.2.2.1 hz
  have hker:=ho.specialize h
  have hgen: ∀ S∈RingHom.ker φ,ShortEq k S→S∈RingHom.ker θ.toRingHom:=
    fun _=> ho.extend h hchar
  have hsep:φ (MvPolynomial.pderiv 2 R)≠0:=by
    have h0:φ (MvPolynomial.pderiv 2 R*MvPolynomial.pderiv 2 R)≠0:=g.orbit.denom
    rw [map_mul] at h0
    exact left_ne_zero_of_mul h0
  have hor:=ho.orbit h hd hδ (hgen _ hR hR') hsep
  have hθ:θ (MvPolynomial.X (planeMotion d R).value) =
      algebraMap (Polynomial F) H g.num / algebraMap (Polynomial F) H g.den:=by
    change planePoint E H _ _ (MvPolynomial.X 0)=_
    rw [q114,ite_eq_right (by decide:(0:Fin 4)≠3)]
    change newJet H g.num g.den 0=_
    rw [newJet,rawJet,pow_one]
  have hQ:algebraMap (Polynomial F) H g.den≠0:=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h' =>
      g.unit hf hp (by rw [h',eval_zero])
  have hg:=g.continued h hc hi hd hδ hf hp
    (fun i hi'=> hchar i (by omega)) hor hker hθ
  refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
  apply q144 (RingHom.ker_isPrime _) hker (by omega)
  rw [hm]
  exact hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
end Aster71
end
end
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {d:Derivation ℤ E E}
  {n b s v l w p:ℕ} {Q:MvPolynomial Coord E} {x:Coord→E} {i:Coord}
  {f:Family} {ι:K →+*E} {u:E} {j:K→Coord→E}
  {T S:Finset K} {B:Box Coord} {r:Rate} {basis:f.Basis}
  {P:Ideal (MvPolynomial Coord E)}
variable {F:Type} [Field F] {φ:MvPolynomial Coord E →+*F} {c:ℚ} {m:ℕ}
structure PlaneStable (P:Ideal (MvPolynomial Coord E)) (S:Finset K)
    (basis:f.Basis) (ι:K →+*E) (u:E) (d:Derivation ℤ E E)
    (j:K→Coord→E) (n:ℕ) (r:Rate) (B:Box Coord) (l s v:ℕ)
    (Q:MvPolynomial Coord E) (p₀:ℕ):Prop where
  heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) p₀
  jets:JetData f ι u d j S 2 n
  top:MvPolynomial.X 3∈P
  law:Q∈P
  sep:pderiv 2 Q ∉ P
  regular: ∀ z∈S,(planeMotion d Q).Regular d (j z)
  speed₁:(planeMotion d Q).Small B.S s
  speed₂:(planeMotion d Q).Small B.T v
  tangent:Tangent ((planeMotion d Q).differential d) P
  singular:(planeMotion d Q).check d basis ι u n r.x∈P
variable {p₀:ℕ}
theorem PlaneStable.reconstruct (h:PlaneStable P T basis ι u d j n r B l s v Q p₀)
    (hr:r.Valid basis.d) (hn:2*r.x≤n) (hl:l≤r.c) (ht:l≤p₀) :
    ∃ (F:Type) (_:Field F) (φ:MvPolynomial Coord E →+*F),P=RingHom.ker φ ∧
      Nonempty (Reconstruction φ basis ι u (planeMotion d Q) d n r.x):=by
  obtain ⟨F,inst,φ,rfl,hh⟩:=q47 P h.heavy.prime
  have hD:φ (planeMotion d Q).D≠0:=by
    have h₀:φ (pderiv 2 Q)≠0:=h.sep
    simpa only [planeMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩:=Orbit.q48 hh h.tangent hD (by rw [q210,map_mul])
  have hl':=h.heavy.scale
  have h₁:1≤(r.c+1:ℚ)/l:=by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show l≤r.c+1 by omega)
  have h₂:1≤(p₀:ℚ)/l:=by rw [le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
  have hm:=h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
  obtain ⟨hd,hx,_⟩:=hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=basis) h.jets.constant h.jets.unit
    h.jets.char h.jets.fresh hm (by omega:basis.d< r.x) hn (RingHom.mem_ker.mp h.singular)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end Aster71
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F:Type} [Field E] [Field F]
   {n m i j:ℕ}
variable {k H:Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d:Derivation ℤ E E} {δ:Derivation ℤ H H} {v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q:Polynomial F} {δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g:ℕ} {φ:MvPolynomial Coord E →+*F} {ψ:MvPolynomial Coord E →+*H}
  {M:Motion E Coord} {f:Family} {b:f.Basis} {ι:K →+*E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+*H} {z w:H}
variable {r:Rate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
  {κ₀:K →+*k} {a e:ℚ}
variable {T:Finset K} {j₀:K→Coord→E} {B₀:Box Coord} {v₀:ℕ}
  [Infinite E]
variable {p₀:ℕ}
end Aster71
end
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P:Ideal (MvPolynomial Coord E)}
  {F Q:MvPolynomial Coord E} {i:Coord} {d:Derivation ℤ E E}
theorem divisible [Infinite E] (hp:P.IsPrime) (hd:dim P=2)
    (hx:MvPolynomial.X 3∈P) (hq:Prime Q) (hQ:Q∈P) (ha:active Q 2)
    (hf:F∈P) (h:active F 2):F∈Ideal.span {Q}:=by
  have hdim:=Projection.base_dim hp hd hx (by rw [pderiv_X_self];exact hp.one_notMem)
  have hp':(Projection.base P).IsPrime:=Ideal.comap_isPrime _ _
  obtain ⟨g,_,hg⟩:=Projection.prime_surface hp' hdim
  have hmem:Projection.lower E g∈P:=by
    change g∈Projection.base P
    rw [hg]
    exact Ideal.mem_span_singleton_self _
  have hdvd (R:MvPolynomial Coord E) (hR:R∈P) (hr:active R 2) :
      Projection.lower E g∣R:=by
    have h':Projection.sectionAt 0 R∈Projection.base P:=by
      change Projection.lower E (Projection.sectionAt 0 R)∈P
      rwa [Projection.back hr]
    rw [hg,Ideal.mem_span_singleton] at h'
    simpa only [Projection.back hr] using map_dvd (Projection.lower E) h'
  obtain ⟨r,he⟩:=hdvd Q hQ ha
  have hr:=(hq.irreducible.isUnit_or_isUnit he).resolve_left
    (fun hu=> hp.ne_top (P.eq_top_of_isUnit_mem hmem hu))
  apply Ideal.mem_span_singleton.mpr
  refine dvd_trans ?_ (hdvd F hf h)
  rw [he]
  obtain ⟨v,hv⟩:=(show r∣1 from hr.dvd)
  exact ⟨v,by rw [mul_assoc,←hv,mul_one]⟩
theorem tangent [Infinite E] (hp:P.IsPrime) (hd:dim P=2)
    (hx:MvPolynomial.X 3∈P) (hq:Prime Q) (hQ:Q∈P) (ha:active Q 2) :
    Tangent ((planeMotion d Q).differential d) P:=by
  intro G hG
  obtain ⟨n,q,hq₂,he⟩:=Trace.q196 (A:=1) (Z₀:=0) (by simp [active]) (by simp [active]) G
  have ht (I:Ideal (MvPolynomial Coord E)) (hI:MvPolynomial.X 3∈I):q-G∈I:=by
    apply Ideal.Quotient.eq.mp
    simpa using he I (by simpa using hI)
  have hm:=divisible hp hd hx hq hQ ha (show q∈P from by
    simpa using P.add_mem (ht P hx) hG) hq₂
  let D:=(planeMotion d Q).differential d
  have hf:D Q∈Ideal.span {Q}:=by unfold D;rw [q474];exact Ideal.zero_mem _
  have hx':D (MvPolynomial.X 3)∈Ideal.span {MvPolynomial.X 3}:=by
    simp [D,planeMotion,Motion.differential,dr_X,Implicit.motion,Implicit.W,after]
  have h₁:D q∈P:=
    (Ideal.span_singleton_le_iff_mem _).mpr hQ (Tangent.principal hf _ hm)
  have h₂:D (q-G)∈P:=(Ideal.span_singleton_le_iff_mem _).mpr hx
    (Tangent.principal hx' _ (ht _ (Ideal.mem_span_singleton_self _)))
  rw [map_sub] at h₂
  simpa using P.sub_mem h₁ h₂
theorem short_top (k:Type) [Field k] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E]:ShortEq k (MvPolynomial.X 3:MvPolynomial Coord E):=by
  have h:PolyBox k 0 (1:MvPolynomial Coord E):=by
    intro i
    rw [coeff_one]
    split
    · exact ⟨1,by simp,by simp⟩
    · exact ⟨0,by simp,by simp⟩
  have hx:=h.var 3
  rw [mul_one] at hx
  exact hx.short (by decide) (by simp)
end Aster71.Plane
end
end
section
set_option autoImplicit false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E:Type} [Field E] {P I:Ideal (MvPolynomial Coord E)}
  {R H:MvPolynomial Coord E} {s v l r:ℕ}
  {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B:Box Coord} {j:K→Coord→E} {T:Finset K}
theorem debit_window {a b:ℚ} {m:ℕ}
    (ha:0< a) (ha':a≤251) (hm:a≤1*m) (hb:40000≤b)
    (hv:25≤v) (hr:75000≤r) (hx:b≤120000*a) :
    ∃ n c k j:ℕ,2*n≤k*v∧k+j≤r∧j≤37000∧c≤m∧c≤n/4 ∧
      (n:ℚ)*a< j*b∧((n:ℚ)*b+1< c*(n:ℚ)^2/3 ∨
        c≤n/100∧(n:ℚ)*b+1< 99*c*(n:ℚ)^2/200):=by
  refine ⟨400000,min m 4000,32000,2600,by omega,by omega,by decide,
    min_le_left _ _,by omega,?_,?_⟩
  · push_cast; linarith
  right
  refine ⟨by omega,?_⟩
  rcases le_total m 4000 with h|h
  · rw [min_eq_left h]; push_cast; linarith
  rw [min_eq_right h]; push_cast; linarith
end Aster71.Trace
end
section PlaneCurve
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F:Type} [Field E] [Field F]
   {n m i j:ℕ}
variable {k H:Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d:Derivation ℤ E E} {δ:Derivation ℤ H H} {v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q:Polynomial F} {δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g:ℕ} {φ:MvPolynomial Coord E →+*F} {ψ:MvPolynomial Coord E →+*H}
  {M:Motion E Coord} {f:Family} {b:f.Basis} {ι:K →+*E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+*H} {z w:H}
variable {r:Rate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
  {κ₀:K →+*k} {a e:ℚ}
variable {T:Finset K} {j₀:K→Coord→E} {B₀:Box Coord} {v₀:ℕ}
  [Infinite E]
end Aster71
end
end PlaneCurve
section PlaneTrace
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F:Type} [Field E] [Field F]
   {n m i j:ℕ}
variable {k H:Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d:Derivation ℤ E E} {δ:Derivation ℤ H H} {v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q:Polynomial F} {δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g:ℕ} {φ:MvPolynomial Coord E →+*F} {ψ:MvPolynomial Coord E →+*H}
  {M:Motion E Coord} {f:Family} {b:f.Basis} {ι:K →+*E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+*H} {z w:H}
variable {r:Rate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
  {κ₀:K →+*k} {a e:ℚ}
variable {T:Finset K} {j₀:K→Coord→E} {B₀:Box Coord} {v₀:ℕ}
  [Infinite E]
variable {U V:MvPolynomial Coord E}
variable {L:MvPolynomial Coord E}
end Aster71
end
end PlaneTrace
section PlaneCap
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F:Type} [Field E] [Field F]
   {n m i j:ℕ}
variable {k H:Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d:Derivation ℤ E E} {δ:Derivation ℤ H H} {v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q:Polynomial F} {δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g:ℕ} {φ:MvPolynomial Coord E →+*F} {ψ:MvPolynomial Coord E →+*H}
  {M:Motion E Coord} {f:Family} {b:f.Basis} {ι:K →+*E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+*H} {z w:H}
variable {r:Rate} {W:Coord→ℕ} {l:ℕ}
variable {D:Ideal (MvPolynomial Coord E)} {G:Graph E} {R S:MvPolynomial Coord E}
  {κ₀:K →+*k} {a e:ℚ}
variable {T:Finset K} {j₀:K→Coord→E} {B₀:Box Coord} {v₀:ℕ}
  {i₀:Coord} [Infinite E]
namespace Census
open MvPolynomial
variable {b₀ u₀:ℕ} {w₀:K→ℕ} {a₀:ℚ}
  [CharP E 2130706433]
def planeFee (s v:ℕ):ℕ:=
  if v≤s∧25≤v∧s≤438 then 5862914000 else 7695000000
end Census
end Aster71
end
end
end PlaneCap
end
section
set_option autoImplicit false
noncomputable section
namespace Aster71.Trace
end Aster71.Trace
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F:Type} [Field E] [Field F]
   {n m i j:ℕ}
variable {k H:Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d:Derivation ℤ E E} {δ:Derivation ℤ H H} {v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q:Polynomial F} {δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g:ℕ} {φ:MvPolynomial Coord E →+*F} {ψ:MvPolynomial Coord E →+*H}
  {M:Motion E Coord} {f:Family} {b:f.Basis} {ι:K →+*E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+*H} {z w:H}
variable {r:Rate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
  {κ₀:K →+*k} {a e:ℚ}
variable {T:Finset K} {j₀:K→Coord→E} {B₀:Box Coord} {v₀:ℕ}
  [Infinite E]
variable {U V:MvPolynomial Coord E}
variable {L:MvPolynomial Coord E}
variable {b₀ w₀ w₁:ℕ}
end Aster71
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F:Type} [Field E] [Field F]
   {n m i j:ℕ}
variable {k H:Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d:Derivation ℤ E E} {δ:Derivation ℤ H H} {v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q:Polynomial F} {δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable {N g:ℕ} {φ:MvPolynomial Coord E →+*F} {ψ:MvPolynomial Coord E →+*H}
  {M:Motion E Coord} {f:Family} {b:f.Basis} {ι:K →+*E} {u:E} {s y t:ℕ}
variable {A B:Polynomial H} {χ:K →+*H} {z w:H}
variable {r:Rate} {W:Coord→ℕ} {l:ℕ}
variable {D G:Ideal (MvPolynomial Coord E)} {R S:MvPolynomial Coord E}
  {κ₀:K →+*k} {a e:ℚ}
variable {T:Finset K} {j₀:K→Coord→E} {B₀:Box Coord} {v₀:ℕ}
  [Infinite E]
variable {U V:MvPolynomial Coord E}
variable {L:MvPolynomial Coord E}
variable {b₀ w₀ w₁:ℕ}
end Aster71
end
end
