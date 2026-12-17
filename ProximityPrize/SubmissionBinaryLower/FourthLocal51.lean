import ProximityPrize.SubmissionBinaryLower.PackOfFourthHasse47

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47

open Polynomial B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option Elab.async false

namespace Site
variable {d h e n l u a r A B y s : ℤ}

theorem step4 (p : Site d h e n l u a r A B y s)
    (tri : min (4*A) (n+4*B) ≤ a+e)
    (flat : B=0 → A%4=0) (w : ℤ) (wn : 0≤ w) (lo : A+B-4≤ w) : 2*(d+2*u)-A-4*e≤ w := by
  obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩ := p
  by_cases dd : 0< d
  · have c := co dd
    specialize pole dd
    specialize odd dd
    specialize ev dd
    have rr : 0< u → r=0 := fun h => off h dd
    clear co off out
    by_cases bh : B=0
    · specialize flat bh
      subst B
      rcases (show n=0 ∨ n=1 by omega) with rfl | rfl <;>
        rcases (show r=0 ∨ r=1 by omega) with rfl | rfl <;> omega
    clear flat
    rcases (show n=0 ∨ n=1 by omega) with rfl | rfl <;>
      rcases (show r=0 ∨ r=1 by omega) with rfl | rfl <;> omega
  · have de : d=0 := by omega
    by_cases uu : u=1
    · have h := out uu de
      omega
    · omega

theorem step8 (p : Site d h e n l u a r A B y s)
    (tri : min (4*A) (n+4*B) ≤ a+e)
    (flat : B=0 → A%8=0) (w : ℤ) (wn : 0≤ w) (lo : A+B-8≤ w) : 120*(d+2*u)-90*A-64*e≤11*w := by
  obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩ := p
  by_cases dd : 0< d
  · have c := co dd
    specialize pole dd
    specialize odd dd
    specialize ev dd
    have rr : 0< u → r=0 := fun h => off h dd
    clear co off out
    by_cases bh : B=0
    · specialize flat bh
      subst B
      rcases (show n=0 ∨ n=1 by omega) with rfl | rfl <;>
        rcases (show r=0 ∨ r=1 by omega) with rfl | rfl <;> omega
    clear flat
    rcases (show n=0 ∨ n=1 by omega) with rfl | rfl <;>
      rcases (show r=0 ∨ r=1 by omega) with rfl | rfl <;> omega
  · have de : d=0 := by omega
    by_cases uu : u=1
    · have h := out uu de
      omega
    · omega

theorem step16 (p : Site d h e n l u a r A B y s)
    (tri : min (4*A) (n+4*B) ≤ a+e)
    (flat : B=0 → A%16=0) : 16*(d+2*u)≤13*A+12*B := by
  obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩ := p
  by_cases dd : 0< d
  · have c := co dd
    specialize pole dd
    specialize odd dd
    specialize ev dd
    have rr : 0< u → r=0 := fun h => off h dd
    clear co off out
    by_cases bh : B=0
    · specialize flat bh
      subst B
      rcases (show n=0 ∨ n=1 by omega) with rfl | rfl <;>
        rcases (show r=0 ∨ r=1 by omega) with rfl | rfl <;> omega
    clear flat
    rcases (show n=0 ∨ n=1 by omega) with rfl | rfl <;>
      rcases (show r=0 ∨ r=1 by omega) with rfl | rfl <;> omega
  · have de : d=0 := by omega
    by_cases uu : u=1
    · have h := out uu de
      omega
    · omega

end Site
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47

