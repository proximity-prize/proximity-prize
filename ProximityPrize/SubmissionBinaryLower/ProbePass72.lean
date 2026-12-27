import ProximityPrize.SubmissionBinaryLower.ProbeHasse72
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72
open Polynomial B6444Field B6430Wall1Hasse2
def Cases (z y m d:ℤ):Prop:=
 y≤7000 ∨ 13568≤y ∨ 11*m≤20480+3*y ∨
 (4*z+8192≤y ∧ 4096≤d) ∨ (4*z+4096≤y ∧ y≤8448) ∨
 (4*z+4096≤y ∧ y≤8960 ∧ 15*m≤61439+y ∧ 1024≤d) ∨
 (4*z+4096≤y ∧ 9216≤y ∧ 15*m≤61439+y ∧ 1024≤d) ∨
 (4*z+4096≤y ∧ 9472≤y ∧ 15*m≤61439+y) ∨
 (4*z+4096≤y ∧ 10240≤y ∧ 13*m≤53247+y)
theorem gain72 (f:ℕ→ℤ) (y z:ℤ) (nn:0≤y-4*z)
 (cap:∀i,f i≤8*z+(y-4*z)):
 ∃d:ℤ,0≤d ∧ 0≤y-4*z-d ∧ (∀i,f i≤8*z+(y-4*z-d)) ∧
 (∀k:ℤ,k=1024∨k=4096→4*z+k≤y→(∀i,f i≤8*z+(y-4*z-k))→k≤d):=by
 by_cases a:4*z+4096≤y ∧ ∀i,f i≤8*z+(y-4*z-4096)
 ·exact ⟨4096,by decide,by omega,a.2,by intros;omega⟩
 by_cases b:4*z+1024≤y ∧ ∀i,f i≤8*z+(y-4*z-1024)
 ·refine ⟨1024,by decide,by omega,b.2,?_⟩
  rintro k (rfl|rfl) low ok
  ·exact le_rfl
  ·exact False.elim (a ⟨low,ok⟩)
 refine ⟨0,by decide,by omega,by simpa using cap,?_⟩
 rintro k (rfl|rfl) low ok
 ·exact False.elim (b ⟨low,ok⟩)
 ·exact False.elim (a ⟨low,ok⟩)
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
theorem pass72 (η:BF64 →+* F) (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (ye:y=S.U.natDegree)
 (bound:∀M:ℕ,Cut S M→m≤(M:ℤ))
 (reb:∀k:ℤ,k=1024∨k=4096→4*z+k≤y→
   (∀i,256*((hasseD i S.J S.e).natDegree:ℤ)≤8*z+(y-4*z-k))→k≤d):
 Cases z y m d:=by
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η high6).natDegree=8192:=linear_degree η high6 13 degreeCheck67high6.1 degreeCheck67high6.2
 have ld:(linear η low6).natDegree=128:=linear_degree η low6 7 degreeCheck67low6.1 degreeCheck67low6.2
 have sp:=sparse_linear η high6
 have hz:(linear η high6).coeff 0=0:=by
  by_contra ne
  obtain ⟨j,hj⟩:=linear_shape η high6 0 ne
  exact (pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 unfold Cases
 by_cases yu:y≤7000
 ·left;assumption
 right
 by_cases yl:13568≤y
 ·left;assumption
 right
 have narrow (ht:Cut S ((20480+3*S.U.natDegree)/11)):11*m≤20480+3*y:=by
  have:=bound _ ht
  omega
 rcases le_or_gt p.natDegree S.e.natDegree with le|lt
 ·left
  exact narrow (smallLayer f hd le (rank72 η) 1166 11 (by omega) (by decide) (by decide) (by omega) (by omega))
 obtain ⟨s,pd⟩:=Nat.exists_eq_add_of_le lt.le
 by_cases ne:¬16∣s
 ·exact Or.inl (narrow (normal72 f hd s pd (by omega) (by omega) ne (by omega)))
 by_cases eq:s=32
 ·subst s
  obtain ⟨a,tail⟩:=trim72 f.en pd (by decide)
  rcases le_or_gt (p+C a*(Polynomial.X^32*S.e)).natDegree (S.e.natDegree+16) with lo|hi
  ·refine Or.inr (Or.inl ⟨by omega,reb 4096 (Or.inr rfl) (by omega) ?_⟩)
   intro i
   have hh:=budget72 f sp hz (Or.inr rfl) (by decide) lo i
   omega
  exact .inl (narrow (large32 f hd sp ld pd (by omega) tail hi))
 have cases: s=16∨s=48:=by omega
 by_cases far:40≤p.natDegree
 ·have hh:=bound _ (base48 f hd s pd cases (by omega))
  exact .inr (.inr (.inr (.inr (.inr (.inr ⟨by omega,by omega,by omega⟩)))))
 have t:=bound _ (base16 f hd s pd cases (by omega))
 have e:s=16:=by omega
 subst s
 by_cases high:37≤p.natDegree
 ·exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,by omega,by omega⟩)))))
 by_cases early:p.natDegree≤33
 ·exact .inr (.inr (.inl ⟨by omega,by omega⟩))
 obtain ⟨a,tail⟩:=trim72 f.en pd (by decide)
 rcases le_or_gt (p+C a*(Polynomial.X^16*S.e)).natDegree (S.e.natDegree+12) with lo|hi
 ·have drop:1024≤d:=by
   refine reb 1024 (Or.inl rfl) (by omega) ?_
   intro i
   have hh:=budget72 f sp hz (Or.inl rfl) (by decide) lo i
   omega
  right;right;right
  rcases le_or_gt p.natDegree 35 with small|big
  ·exact .inl ⟨by omega,by omega,by omega,drop⟩
  exact .inr (.inl ⟨by omega,by omega,by omega,drop⟩)
 exact .inl (narrow (large16 f hd sp ld pd (by omega) tail hi))
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72
