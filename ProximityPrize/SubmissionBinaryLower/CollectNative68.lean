import ProximityPrize.SubmissionBinaryLower.Projection68
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6432
import ProximityPrize.SubmissionBinaryLower.BlockCrossExtraMoments501
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
import ProximityPrize.SubmissionBinaryLower.OuterNative72
import ProximityPrize.SubmissionBinaryLower.P6NewSharp77
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower
set_option maxHeartbeats 5500000
set_option maxRecDepth 34000
open scoped Classical BigOperators
namespace ubQ.Cp60.Collect77
open Wall77
open ujG.Wall77 (Point Route)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
def tag:Route->Tag
 | .uDfw => .eight
 | .uDgi => .hb
 | .uDgj => .tilt
 | .uDfz => .ea
 | .uDf0 => .eb
 | .uDgW => .pa
 | .uDgX => .pa
 | .uDgY => .pa
 | .uDgZ => .pb
 | .uDga => .pb
 | .uDgb => .qa
 | .uDgc => .qa
 | .uDgd => .qa
 | .uDge => .qa
 | .uDgf => .qb
 | .uDf4 => .lg
 | .uDf5 => .np
 | .uDf7 => .nq
 | .uDf8 => .nq
 | .uDf9 => .nq
 | .uDgA => .nq
 | .uDgB => .nq
 | .uDgG => .nq
 | .uDgI => .nq
 | .uDgK => .nr
 | .uDgN => .nr
 | .uDgO => .nr
 | .uDgU => .nr
 | .uDgV => .ns
 | .uDf3 => .four
 | .uDgM => .nr
 | .uDgL => .nr
 | .uDf1 => .four
 | .uDf2 => .four
 | .uDfx => .eight
 | .uDfy => .eight
 | .uDgg => .ha
 | .uDf6 => .nq
 | .uDgC => .nq
 | .uDgD => .nq
 | .uDgE => .nq
 | .uDgF => .nq
 | .uDgH => .nq
 | .uDgJ => .nq
 | .uDgP => .nr
 | .uDgQ => .nr
 | .uDgR => .nr
 | .uDgS => .nr
 | .uDgT => .nr
 | .uDgh => .ha
def At (c:Tag) (s:Site) (p:ℤ):=
 Cell c s.j s.g s.a s.h s.yVal s.m (2*s.K-4*s.H) (s.d+2*s.G)
  s.L s.R s.T (s.j+2*s.g) s.G s.f s.d s.S
  (max (s.a+3*s.i) (max (4*s.m+4*s.i-s.e) (2*s.m+s.a+2*s.i-s.h)))
  s.bb s.i s.e s.b s.H s.aa p s.v s.w
structure Place (c : Tag) (s : Site) : Prop where
 cell : ∃ p,At c s p/\(c.zero=false->p=s.d+2*s.C)
 ly:2*s.ly=s.j+2*s.g-s.L-2*s.a-4*s.R
 pole:s.S=max 0 (-s.U)
structure Locator (s : Site) : Prop where
 nonneg:0<=s.E
 slots:s.i+s.H+s.E<=s.e
 triple:s.H=1->s.a=1/\s.h>=2
 exceptional:s.E=1->1<=s.a
 grid:s.e=1/\s.i=0/\s.H=0/\s.E=0->s.a=0
private theorem Place.secondLower {c:Tag} {s:Site} (t:Place c s) :
 -s.i<=s.d+2*s.bb:=by
 obtain ⟨_,w,_⟩:=t.cell
 have d:=w.data
 have:=d.site
 have:=d.leading
 have:=d.middle
 have:=d.factor
 have:=d.source
 have:=d.second_factor
 have:=d.second_source
 have:=d.denominator
 omega
def Lowest (a b c:ℤ):=(a=b/\a<=c)\/(b=c/\b<=a)\/(a=c/\a<=b)
structure Relations (c : Tag) (s : Site) : Prop where
 pol:uoO s.a s.e s.i s.m s.j s.d s.G s.aa s.bb
 first:Lowest s.e (s.yVal-4*s.aa) (4*(s.g-s.aa))
 second:Lowest s.e (s.f-4*s.bb) (4*(s.G-s.bb))
 cop:s.G=0\/s.bb=0
 pole:c.zero=false->Lowest (s.bb+s.R) (s.G+s.T) s.U
 cross:c.zero=false->Lowest s.C (s.g+s.bb) (s.G+s.aa)
 source:c.zero=false->Lowest (s.yVal-4*s.aa) (s.f-4*s.bb) (4*s.C-4*s.aa-4*s.bb)
 left:c.zero=false->Lowest (-s.L-s.j+2*s.bb-2*s.aa) (2*s.T+2*s.C-2*s.aa) (2*s.U)
 right:c.zero=false->Lowest (-s.L-s.j+2*s.G-2*s.g) (2*s.R+2*s.C-2*s.g) (2*s.U)
private theorem iteMax (j:ℤ):(if j<=0 then 0 else j)=max 0 j:=by split <;> omega
def HalfStep (s:Site):=
 umA .ha false (2*s.K-4*s.H+4*s.H) s.j s.L s.a s.g s.aa s.R s.T s.v s.fee
structure HalfRows (s : Site) : Prop where
 h39:(((((((((((((((21*((2*s.K)-(4*s.H)))-(13*s.L))-(6*s.S))+(11*s.a))+(24*s.d))-(13*s.j))-(7*(s.a%2)))+(70*s.i))+(36*s.aa))-(2*s.R))+(4*s.H))+(2*s.T))+(18*s.v))+(4*s.w))>=0)
 h40:((((((((((((((46*((2*s.K)-(4*s.H)))-(28*s.L))-(20*s.S))+(20*s.a))+(40*s.d))-(20*s.j))-(8*(s.a%2)))+(148*s.i))+(74*s.aa))-(8*s.R))+(16*s.H))+(37*s.v))+(16*s.w))>=0)
 h74:(((((((((((((10*((2*s.K)-(4*s.H)))-(2*s.L))-(10*s.S))+(3*s.a))+(6*s.d))-(2*s.j))-(s.a%2))+(34*s.i))-(2*s.b))+(4*s.bb))+(2*s.v))+s.H)>=0)
 h75:((((((((((((10*((2*s.K)-(4*s.H)))-(7*s.L))-s.S)+(4*s.a))+(9*s.d))-(7*s.j))-(2*(s.a%2)))+(39*s.i))-(6*s.b))+(10*s.bb))+(5*s.v))>=0)
 h76:(((((((((((3*((2*s.K)-(4*s.H)))-s.L)-(3*s.S))+(2*s.a))+(2*s.d))-(3*(s.a%2)))+(13*s.i))-s.b)+(6*s.bb))+(3*s.v))>=0)
 h77:((((((((((13*((2*s.K)-(4*s.H)))-(20*s.S))+(6*s.a))+(12*s.d))-(4*(s.a%2)))+(52*s.i))-(8*s.b))+(16*s.bb))+(8*s.v))>=0)
 low:0<=11*(2*s.K-4*s.H)-16*s.S+4*s.a+8*s.d-2*(s.a%2)+40*s.i-4*s.b+8*s.aa+4*s.v
 last:0<=12*(2*s.K-4*s.H)-17*s.S+6*s.a-s.d+7*s.j-11*(s.a%2)+49*s.i-2*s.b+
  22*s.aa-s.R+2*s.H+2*s.T+11*s.v+2*s.w
 h41:HalfStep s->(((((((((((2*s.K)-(4*s.H))-s.L)+s.a)+(2*s.d))-s.j)-(s.a%2))+(4*s.i))+(4*s.aa))+(2*s.v))>=0)
 h42:HalfStep s->(((((((((2*((2*s.K)-(4*s.H)))-(1*s.L))+(1*(s.a%2)))+(8*s.i))-(1*s.b))+(4*s.aa))+(1*s.T))+(2*s.v))>=0)
 h43:HalfStep s->(((((((((3*((2*s.K)-(4*s.H)))-(1*s.L))-(3*s.S))+(1*s.a))+(2*s.d))+(10*s.i))+(4*s.aa))+(2*s.v))>=0)
 h44:HalfStep s->((((((((((((((3*((2*s.K)-(4*s.H)))-(5*s.S))+(3*s.a))+(6*s.d))-(1*s.j))-(4*(s.a%2)))+(15*s.i))-(3*s.b))+(5*s.aa))-(1*s.R))+(7*s.H))+(2*s.v))+(2*s.w))>=0)
 h46:HalfStep s->((((((((((25*((2*s.K)-(4*s.H)))-(50*s.S))+(23*s.a))+(42*s.d))+(4*s.j))-(23*(s.a%2)))+(100*s.i))+(74*s.aa))+(37*s.v))>=0)
 h72:HalfStep s->(((((((((1*((2*s.K)-(4*s.H)))-(1*s.L))+(1*s.a))+(6*s.d))-(2*s.j))+(7*s.i))+(2*s.aa))+(1*s.v))>=0)
 h73:HalfStep s->(((((((((3*((2*s.K)-(4*s.H)))-(5*s.S))+(1*s.a))+(3*s.d))+(1*s.j))+(12*s.i))+(2*s.aa))+(1*s.v))>=0)
structure Previous (c : Tag) (s : Site) : Prop where
 rel:Relations c s
 z:c.zero=true->(((((((((15*((2*s.K)-(4*s.H)))-(20*s.S))+(3*s.a))+(6*s.d))+(2*s.j))-(s.a%2))+(50*s.i))-(2*s.b))>=0)
 n:c.zero=false->(((((((((((6*((2*s.K)-(4*s.H)))-(4*s.L))-(2*s.S))+s.a)+(11*s.d))-(4*s.j))-(s.a%2))+(28*s.i))-(6*s.b))+(3*(s.d+(2*s.C))))>=0)
 half:c=.ha->HalfRows s
structure Q21Extra (s : Site) : Prop where
 h64:(((s.R-s.T)%4)=0)
 h81:(((s.g-s.aa)%4)=0)
 h82:((((s.K-s.a)-(2*s.R))%4)=0)
 h83:((s.ly%4)=0)
 h84:((((((s.j+(2*s.g))+s.T)-s.a)-(2*s.R))%4)=0)
 h85:((((((s.j+s.g)+s.aa)-s.a)-s.R)%4)=0)
 h86:(((((((((1*((2*s.K)-(4*s.H)))-(1*s.S))+(1*s.a))-(2*(s.a%2)))+(5*s.i))-(4*s.b))+(1*s.R))+(1*s.H))>=0)
 h87:((((((((((9*((2*s.K)-(4*s.H)))-s.L)-(10*s.S))+(2*s.a))+(4*s.d))-s.j)-(3*(s.a%2)))+(31*s.i))+(3*s.H))>=0)
 h88:((((((((9*((2*s.K)-(4*s.H)))-(12*s.S))+(2*s.a))+(4*s.d))-(2*(s.a%2)))+(30*s.i))+(2*s.H))>=0)
private theorem local21 {s:Site} (t:Place .four s) (l:Locator s) (pr:Previous .four s) (b:Q21Extra s):Q21.Facts s:=by
 obtain ⟨p,c,eq⟩:=t.cell
 have d:=c.data
 have ze:=c.ze rfl
 obtain ⟨x,y,u,z,ex,ey,eu,ez,tr,ts,q⟩:=c.raw.atPlace
 have ax:x=s.K-s.a-2*s.R:=by omega
 have ay:y=s.ly:=by have:=t.ly;omega
 subst x;subst y;subst u;subst z
 exact ⟨by have:=d.site;omega,
  c.bs.1,
  c.bs.2,
  c.h0,
  l.nonneg,
  l.slots,
  by have:=d.site;omega,
  d.leading,
  d.middle,
  c.g0,
  c.yr,
  by have:=d.source;omega,
  by have:=d.source;omega,
  d.factor,
  d.second_factor,
  d.plane,
  d.plane_upper,
  by have:=d.determinant;have:=c.h0;omega,
  by have:=d.companion;split_ifs <;> omega,
  d.polar,
  d.polar_lower,
  c.red,
  c.node,
  l.triple,
  l.grid,
  pr.rel.first,
  pr.rel.second,
  fun h => d.parity37 h.1 h.2,
  d.determinant,
  by have:=d.fourth;omega,
  c.ro,
  by rw [t.pole];split_ifs <;> omega,
  by simpa only [sub_eq_add_neg,neg_add] using d.second_companion,
  by have:=d.leading_odd;split_ifs <;> omega,
  by have:=c.sharp;split_ifs <;> omega,
  c.par,
  c.tp,
  t.secondLower,
  by intro a;rw [iteMax];exact pr.rel.pol.2.2 a,
  t.ly,
  by unfold Tri at tr;omega,
  by unfold Tri at ts;omega,
  ze.1,
  ze.2.1,
  ze.2.2.1,
  ze.2.2.2.2.1,
  ze.2.2.2.2.2,
  pr.z rfl,
  b.h64,
  b.h81,
  b.h82,
  b.h83,
  b.h84,
  b.h85,
  b.h86,
  b.h87,
  b.h88⟩
structure Q22Extra (s : Site) : Prop where
 h83:((s.ly%4)=0)
 h84:((((((s.j+(2*s.g))+s.T)-s.a)-(2*s.R))%4)=0)
 h90:(((((s.K-s.a)-(2*s.R))+((((s.j+(2*s.g))+s.T)-s.a)-(2*s.R)))%8)=0)
 h91:((((((((((((8*((2*s.K)-(4*s.H)))-(1*s.L))-(8*s.S))+(3*s.a))+(9*s.d))-(4*s.j))-(5*(s.a%2)))+(31*s.i))-(17*s.b))+(2*s.R))+(24*s.H))>=0)
 h92:((((((((((((4*((2*s.K)-(4*s.H)))-(2*s.L))-s.S)+s.a)+s.d)-s.j)-(4*(s.a%2)))+(17*s.i))-(8*s.b))+s.R)+(4*s.H))>=0)
 h93:(((((((((((4*((2*s.K)-(4*s.H)))-(2*s.L))-(1*s.S))+(2*s.a))-(3*s.d))-(5*(s.a%2)))+(17*s.i))-(8*s.b))+(1*s.R))+(1*s.H))>=0)
 h94:((((((((((((7*((2*s.K)-(4*s.H)))-(5*s.L))+(1*s.S))+(2*s.a))+(3*s.d))-(5*s.j))-(4*(s.a%2)))+(26*s.i))-(8*s.b))+(1*s.R))+(4*s.H))>=0)
 h95:(((((((((((10*((2*s.K)-(4*s.H)))-(6*s.L))+(3*s.a))+(4*s.d))-(6*s.j))-(11*(s.a%2)))+(49*s.i))-(21*s.b))+(2*s.R))+(9*s.H))>=0)
 h96:(((((((((((((15*((2*s.K)-(4*s.H)))-(3*s.L))-(13*s.S))+(5*s.a))+(13*s.d))-(7*s.j))-(3*(s.a%2)))+(50*s.i))-(24*s.b))+(13*s.aa))+(3*s.R))+(23*s.H))>=0)
 h97:((((((((((((17*((2*s.K)-(4*s.H)))-(3*s.L))-(16*s.S))+(5*s.a))+(10*s.d))-(5*s.j))-(6*(s.a%2)))+(59*s.i))-(16*s.b))+(2*s.R))+(7*s.H))>=0)
 h98:(((((((((((((17*((2*s.K)-(4*s.H)))-s.L)-(20*s.S))+(5*s.a))+(10*s.d))-(3*s.j))-(3*(s.a%2)))+(56*s.i))-(8*s.b))+s.bb)+(2*s.R))+(4*s.H))>=0)
private theorem local22 {s:Site} (t:Place .eight s) (l:Locator s) (pr:Previous .eight s) (b:Q22Extra s):Q22.Facts s:=by
 obtain ⟨p,c,eq⟩:=t.cell
 have d:=c.data
 have ze:=c.ze rfl
 obtain ⟨x,y,u,z,ex,ey,eu,ez,tr,ts,q⟩:=c.raw.atPlace
 have ax:x=s.K-s.a-2*s.R:=by omega
 have ay:y=s.ly:=by have:=t.ly;omega
 subst x;subst y;subst u;subst z
 exact ⟨by have:=d.site;omega,
  c.bs.1,
  c.bs.2,
  c.h0,
  l.nonneg,
  l.slots,
  by have:=d.site;omega,
  d.leading,
  d.middle,
  c.g0,
  c.g1,
  c.yr,
  by have:=d.source;omega,
  by have:=d.source;omega,
  d.factor,
  d.second_factor,
  d.plane,
  d.plane_upper,
  by have:=d.determinant;have:=c.h0;omega,
  by have:=d.companion;split_ifs <;> omega,
  d.polar,
  d.polar_lower,
  c.red,
  c.node,
  l.triple,
  fun h => d.parity37 h.1 h.2,
  d.determinant,
  by have:=d.fourth;omega,
  c.ro,
  by rw [t.pole];split_ifs <;> omega,
  by simpa only [sub_eq_add_neg,neg_add] using d.second_companion,
  by have:=d.leading_odd;split_ifs <;> omega,
  c.sharper,
  fun h => c.boost h.1 h.2,
  c.tp,
  fun h => c.one h.1 h.2.1 h.2.2,
  t.ly,
  by unfold Tri at tr;omega,
  by unfold Tri at ts;omega,
  ze.1,
  ze.2.1,
  ze.2.2.1,
  ze.2.2.2.2.1,
  ze.2.2.2.2.2,
  b.h83,
  b.h84,
  b.h90,
  b.h91,
  b.h92,
  b.h93,
  b.h94,
  b.h95,
  b.h96,
  b.h97,
  b.h98⟩
structure Q23Extra (s : Site) : Prop where
 h64:(((s.R-s.T)%4)=0)
 h82:((((s.K-s.a)-(2*s.R))%4)=0)
 h83:((s.ly%4)=0)
 h99:(((s.R-s.T)%8)=0)
 h92:((((((((((((4*((2*s.K)-(4*s.H)))-(2*s.L))-s.S)+s.a)+s.d)-s.j)-(4*(s.a%2)))+(17*s.i))-(8*s.b))+s.R)+(4*s.H))>=0)
 h93:(((((((((((4*((2*s.K)-(4*s.H)))-(2*s.L))-(1*s.S))+(2*s.a))-(3*s.d))-(5*(s.a%2)))+(17*s.i))-(8*s.b))+(1*s.R))+(1*s.H))>=0)
 h97:((((((((((((17*((2*s.K)-(4*s.H)))-(3*s.L))-(16*s.S))+(5*s.a))+(10*s.d))-(5*s.j))-(6*(s.a%2)))+(59*s.i))-(16*s.b))+(2*s.R))+(7*s.H))>=0)
 h87:((((((((((9*((2*s.K)-(4*s.H)))-s.L)-(10*s.S))+(2*s.a))+(4*s.d))-s.j)-(3*(s.a%2)))+(31*s.i))+(3*s.H))>=0)
private theorem local23 {s:Site} (t:Place .eight s) (l:Locator s) (pr:Previous .eight s) (b:Q23Extra s):Q23.Facts s:=by
 obtain ⟨p,c,eq⟩:=t.cell
 have d:=c.data
 have ze:=c.ze rfl
 obtain ⟨x,y,u,z,ex,ey,eu,ez,tr,ts,q⟩:=c.raw.atPlace
 have ax:x=s.K-s.a-2*s.R:=by omega
 have ay:y=s.ly:=by have:=t.ly;omega
 subst x;subst y;subst u;subst z
 exact ⟨by have:=d.site;omega,
  c.bs.1,
  c.bs.2,
  c.h0,
  l.nonneg,
  l.slots,
  by have:=d.site;omega,
  d.leading,
  d.middle,
  c.g0,
  c.yr,
  by have:=d.source;omega,
  by have:=d.source;omega,
  d.factor,
  d.second_factor,
  d.plane,
  by have:=d.determinant;have:=c.h0;omega,
  by have:=d.companion;split_ifs <;> omega,
  d.polar,
  d.polar_lower,
  c.red,
  c.node,
  l.triple,
  pr.rel.first,
  d.determinant,
  by have:=d.fourth;omega,
  c.ro,
  by rw [t.pole];split_ifs <;> omega,
  by simpa only [sub_eq_add_neg,neg_add] using d.second_companion,
  by have:=d.leading_odd;split_ifs <;> omega,
  c.tp,
  t.secondLower,
  t.ly,
  by unfold Tri at tr;omega,
  by unfold Tri at ts;omega,
  ze.1,
  ze.2.1,
  ze.2.2.1,
  ze.2.2.2.2.1,
  ze.2.2.2.2.2,
  b.h64,
  b.h82,
  b.h83,
  b.h99,
  b.h92,
  b.h93,
  b.h97,
  b.h87⟩
structure Q24Extra (s : Site) : Prop where
 h82:((((s.K-s.a)-(2*s.R))%4)=0)
 h83:((s.ly%4)=0)
 h84:((((((s.j+(2*s.g))+s.T)-s.a)-(2*s.R))%4)=0)
 h99:(((s.R-s.T)%8)=0)
 h91:((((((((((((8*((2*s.K)-(4*s.H)))-(1*s.L))-(8*s.S))+(3*s.a))+(9*s.d))-(4*s.j))-(5*(s.a%2)))+(31*s.i))-(17*s.b))+(2*s.R))+(24*s.H))>=0)
 h92:((((((((((((4*((2*s.K)-(4*s.H)))-(2*s.L))-s.S)+s.a)+s.d)-s.j)-(4*(s.a%2)))+(17*s.i))-(8*s.b))+s.R)+(4*s.H))>=0)
 h93:(((((((((((4*((2*s.K)-(4*s.H)))-(2*s.L))-(1*s.S))+(2*s.a))-(3*s.d))-(5*(s.a%2)))+(17*s.i))-(8*s.b))+(1*s.R))+(1*s.H))>=0)
 h94:((((((((((((7*((2*s.K)-(4*s.H)))-(5*s.L))+(1*s.S))+(2*s.a))+(3*s.d))-(5*s.j))-(4*(s.a%2)))+(26*s.i))-(8*s.b))+(1*s.R))+(4*s.H))>=0)
 h101:(((((1*((2*s.K)-(4*s.H)))+(2*s.d))+(3*s.i))+(1*s.T))>=0)
 h95:(((((((((((10*((2*s.K)-(4*s.H)))-(6*s.L))+(3*s.a))+(4*s.d))-(6*s.j))-(11*(s.a%2)))+(49*s.i))-(21*s.b))+(2*s.R))+(9*s.H))>=0)
 h96:(((((((((((((15*((2*s.K)-(4*s.H)))-(3*s.L))-(13*s.S))+(5*s.a))+(13*s.d))-(7*s.j))-(3*(s.a%2)))+(50*s.i))-(24*s.b))+(13*s.aa))+(3*s.R))+(23*s.H))>=0)
 h97:((((((((((((17*((2*s.K)-(4*s.H)))-(3*s.L))-(16*s.S))+(5*s.a))+(10*s.d))-(5*s.j))-(6*(s.a%2)))+(59*s.i))-(16*s.b))+(2*s.R))+(7*s.H))>=0)
 h98:(((((((((((((17*((2*s.K)-(4*s.H)))-s.L)-(20*s.S))+(5*s.a))+(10*s.d))-(3*s.j))-(3*(s.a%2)))+(56*s.i))-(8*s.b))+s.bb)+(2*s.R))+(4*s.H))>=0)
private theorem local24 {s:Site} (t:Place .eight s) (l:Locator s) (pr:Previous .eight s) (b:Q24Extra s):Q24.Facts s:=by
 obtain ⟨p,c,eq⟩:=t.cell
 have d:=c.data
 have ze:=c.ze rfl
 obtain ⟨x,y,u,z,ex,ey,eu,ez,tr,ts,q⟩:=c.raw.atPlace
 have ax:x=s.K-s.a-2*s.R:=by omega
 have ay:y=s.ly:=by have:=t.ly;omega
 subst x;subst y;subst u;subst z
 exact ⟨by have:=d.site;omega,
  c.bs.1,
  c.bs.2,
  c.h0,
  l.nonneg,
  l.slots,
  by have:=d.site;omega,
  d.leading,
  d.middle,
  c.g0,
  c.g1,
  c.yr,
  by have:=d.source;omega,
  by have:=d.source;omega,
  by have:=d.second_source;omega,
  d.factor,
  d.second_factor,
  d.plane,
  d.plane_upper,
  by have:=d.determinant;have:=c.h0;omega,
  by have:=d.companion;split_ifs <;> omega,
  d.polar,
  d.polar_lower,
  c.red,
  c.node,
  l.triple,
  pr.rel.first,
  pr.rel.second,
  fun h => d.parity37 h.1 h.2,
  d.determinant,
  by have:=d.fourth;omega,
  c.ro,
  by rw [t.pole];split_ifs <;> omega,
  by simpa only [sub_eq_add_neg,neg_add] using d.second_companion,
  by have:=d.leading_odd;split_ifs <;> omega,
  fun h => c.boost h.1 h.2,
  c.tp,
  fun h => c.one h.1 h.2.1 h.2.2,
  t.secondLower,
  t.ly,
  by unfold Tri at tr;omega,
  by unfold Tri at ts;omega,
  ze.1,
  ze.2.1,
  ze.2.2.1,
  ze.2.2.2.2.1,
  ze.2.2.2.2.2,
  b.h82,
  b.h83,
  b.h84,
  b.h99,
  b.h91,
  b.h92,
  b.h93,
  b.h94,
  b.h101,
  b.h95,
  b.h96,
  b.h97,
  b.h98⟩
private theorem local25 {s:Site} (t:Place .ha s) (l:Locator s) (pr:Previous .ha s):Q25.Facts s:=by
 obtain ⟨p,c,eq⟩:=t.cell
 have d:=c.data
 have ze:=c.ze rfl
 obtain ⟨x,y,u,z,ex,ey,eu,ez,tr,ts,q⟩:=c.raw.atPlace
 have ax:x=s.K-s.a-2*s.R:=by omega
 have ay:y=s.ly:=by have:=t.ly;omega
 subst x;subst y;subst u;subst z
 have old:=q.old rfl
 have alt:=q.new
 change Half _ _ _ _ _ _/\MixOrd _ _ _ _ _ _ _/\_ at alt
 have mix:=alt.2.1
 exact ⟨by have:=d.site;omega,
  c.bs.1,
  c.bs.2,
  c.h0,
  l.nonneg,
  l.slots,
  by have:=d.site;omega,
  d.leading,
  d.middle,
  c.g0,
  c.yr,
  by have:=d.source;omega,
  by have:=d.source;omega,
  d.factor,
  d.second_factor,
  d.plane,
  d.plane_upper,
  by have:=d.determinant;have:=c.h0;omega,
  by have:=d.companion;split_ifs <;> omega,
  d.polar,
  d.polar_lower,
  c.red,
  c.node,
  l.triple,
  pr.rel.first,
  fun h => d.parity37 h.1 h.2,
  d.determinant,
  by have:=d.fourth;omega,
  c.ro,
  by rw [t.pole];split_ifs <;> omega,
  by simpa only [sub_eq_add_neg,neg_add] using d.second_companion,
  by have:=d.leading_odd;split_ifs <;> omega,
  by have:=c.sharp;split_ifs <;> omega,
  c.sharper,
  fun h => c.boost h.1 h.2,
  c.tp,
  fun h => c.one h.1 h.2.1 h.2.2,
  t.secondLower,
  by intro a;rw [iteMax];exact pr.rel.pol.2.2 a,
  t.ly,
  by unfold Tri at tr;omega,
  by unfold Tri at ts;omega,
  ze.1,
  ze.2.1,
  ze.2.2.1,
  ze.2.2.2.2.1,
  ze.2.2.2.2.2,
  pr.z rfl,
  old.2.1,
  alt.1.a,
  alt.1.c,
  alt.1.d,
  alt.1.e,
  alt.1.f,
  ⟨mix.u₀,mix.x₀,mix.y₀,mix.u₁,mix.g₀⟩,
  alt.2.2⟩
structure Q26Extra (s : Site) : Prop where
 h113:(((s.R-s.T)-((s.R-s.T)%4))<=s.Pay)
 h114:(((((((((((7*((2*s.K)-(4*s.H)))-(3*s.L))-(6*s.S))-s.d)+(2*s.j))+(24*s.i))+(3*(s.d+(2*s.C))))-(2*s.R))+(2*s.H))+(2*s.w))>=0)
 h115:((((((((((((((4*((2*s.K)-(4*s.H)))-(1*s.L))+(2*s.a))+(2*s.j))-(2*(s.a%2)))+(22*s.i))-(6*s.b))+(4*(s.d+(2*s.C))))-(1*s.R))+(8*s.H))+(6*s.T))+(1*s.w))+(3*s.Pay))>=0)
 h116:(((((((((((5*((2*s.K)-(4*s.H)))-(2*s.L))-(4*s.S))+s.a)+s.j)-(s.a%2))+(18*s.i))-(4*s.b))+(2*(s.d+(2*s.C))))+(2*s.w))>=0)
 h117:(((((((((((((8*((2*s.K)-(4*s.H)))-(3*s.L))-(8*s.S))+(2*s.a))+(2*s.d))+(1*s.j))-(2*(s.a%2)))+(28*s.i))+(4*(s.d+(2*s.C))))-(2*s.R))+(2*s.w))+(2*s.E))>=0)
 h118:(((((((((((((((16*((2*s.K)-(4*s.H)))-(6*s.L))-(16*s.S))+(4*s.a))+(6*s.d))+(1*s.j))-(4*(s.a%2)))+(57*s.i))-(1*s.b))+(8*(s.d+(2*s.C))))-(4*s.R))+(1*s.H))+(4*s.w))+(1*s.E))>=0)
 h119:(((((((((((((12*((2*s.K)-(4*s.H)))-(4*s.L))-(10*s.S))+s.a)+(4*s.d))-(s.a%2))+(49*s.i))-(8*s.b))+(4*(s.d+(2*s.C))))-(2*s.R))+s.T)+(2*s.w))>=0)
 h120:(((((((((((((5*((2*s.K)-(4*s.H)))-(3*s.L))-(6*s.S))+(4*s.a))+(3*s.j))-(4*(s.a%2)))+(20*s.i))-(1*s.b))+(6*(s.d+(2*s.C))))-(4*s.R))+(2*s.H))+(4*s.w))>=0)
private theorem local26 {s:Site} (t:Place .nq s) (l:Locator s) (pr:Previous .nq s) (b:Q26Extra s):Q26.Facts s:=by
 obtain ⟨p,c,eq⟩:=t.cell
 have pe:=eq rfl
 subst p
 have d:=c.data
 have nz:=c.nz rfl
 obtain ⟨x,y,u,z,ex,ey,eu,ez,tr,ts,q⟩:=c.raw.atPlace
 have ax:x=s.K-s.a-2*s.R:=by omega
 have ay:y=s.ly:=by have:=t.ly;omega
 subst x;subst y;subst u;subst z
 have alt:=q.new
 change _/\_/\MixOrd _ _ _ _ _ _ _ at alt
 exact ⟨by have:=d.site;omega,
  c.bs.1,
  c.bs.2,
  c.h0,
  l.nonneg,
  l.slots,
  by have:=d.site;omega,
  d.leading,
  d.middle,
  c.g0,
  c.g1,
  c.yr,
  d.denominator,
  by have:=d.source;omega,
  by have:=d.source;omega,
  by have:=d.second_source;omega,
  by have:=d.second_source;omega,
  d.factor,
  d.second_factor,
  d.plane,
  d.plane_upper,
  by have:=d.determinant;have:=c.h0;omega,
  by have:=d.companion;split_ifs <;> omega,
  d.polar,
  d.polar_lower,
  c.red,
  pr.rel.cop,
  c.node,
  l.triple,
  pr.rel.first,
  pr.rel.second,
  by have:=nz.1;omega,
  pr.rel.cross rfl,
  pr.rel.source rfl,
  by have:=nz.2.2.2;split_ifs <;> omega,
  d.determinant,
  by have:=d.fourth;omega,
  c.ro,
  by rw [t.pole];split_ifs <;> omega,
  by simpa only [sub_eq_add_neg,neg_add] using d.second_companion,
  by have:=d.leading_odd;split_ifs <;> omega,
  by have:=c.sharp;split_ifs <;> omega,
  c.sharper,
  fun h => c.boost h.1 h.2,
  c.tp,
  fun h => c.one h.1 h.2.1 h.2.2,
  t.secondLower,
  by intro a;rw [iteMax];exact pr.rel.pol.2.2 a,
  t.ly,
  by unfold Tri at tr;omega,
  by unfold Tri at ts;omega,
  nz.2.1,
  pr.rel.pole rfl,
  pr.rel.left rfl,
  pr.rel.right rfl,
  pr.n rfl,
  alt.1,
  alt.2.1,
  b.h113,
  b.h114,
  b.h115,
  b.h116,
  b.h117,
  b.h118,
  b.h119,
  b.h120⟩
structure Q27Extra (s : Site) : Prop where
 h114:(((((((((((7*((2*s.K)-(4*s.H)))-(3*s.L))-(6*s.S))-s.d)+(2*s.j))+(24*s.i))+(3*(s.d+(2*s.C))))-(2*s.R))+(2*s.H))+(2*s.w))>=0)
 h123:((((((((((((((38*((2*s.K)-(4*s.H)))-(21*s.L))-(43*s.S))+(17*s.a))-(10*s.d))+(24*s.j))-(17*(s.a%2)))+(130*s.i))-(8*s.b))+(38*(s.d+(2*s.C))))-(31*s.R))+(21*s.H))+(32*s.w))>=0)
 h116:(((((((((((5*((2*s.K)-(4*s.H)))-(2*s.L))-(4*s.S))+s.a)+s.j)-(s.a%2))+(18*s.i))-(4*s.b))+(2*(s.d+(2*s.C))))+(2*s.w))>=0)
 h124:((((((((((((7*((2*s.K)-(4*s.H)))-(3*s.L))-(6*s.S))+(1*s.a))+(3*s.d))-(1*(s.a%2)))+(25*s.i))-(1*s.b))+(3*(s.d+(2*s.C))))-(2*s.R))+(2*s.w))>=0)
 h125:(((((((((((4*((2*s.K)-(4*s.H)))+((-1)*s.L))+((-5)*s.S))+(1*s.a))+(2*s.d))+((-1)*(s.a%2)))+(14*s.i))+(2*(s.d+(2*s.C))))+((-1)*s.R))+(1*s.w))>=0)
 h126:((((((((((-2)*s.S)+(1*s.a))+(3*s.d))-(1*(s.a%2)))+(4*s.i))+(3*(s.d+(2*s.C))))+(2*s.H))+(2*s.E))>=0)
 h120:(((((((((((((5*((2*s.K)-(4*s.H)))-(3*s.L))-(6*s.S))+(4*s.a))+(3*s.j))-(4*(s.a%2)))+(20*s.i))-(1*s.b))+(6*(s.d+(2*s.C))))-(4*s.R))+(2*s.H))+(4*s.w))>=0)
 h127:(((((((((((((21*((2*s.K)-(4*s.H)))-(8*s.L))-(22*s.S))+(8*s.a))+(5*s.j))-(8*(s.a%2)))+(70*s.i))-(13*s.b))+(10*(s.d+(2*s.C))))-(12*s.R))+(33*s.H))+(13*s.w))>=0)
private theorem local27 {s:Site} (t:Place .nq s) (l:Locator s) (pr:Previous .nq s) (b:Q27Extra s):Q27.Facts s:=by
 obtain ⟨p,c,eq⟩:=t.cell
 have pe:=eq rfl
 subst p
 have d:=c.data
 have nz:=c.nz rfl
 obtain ⟨x,y,u,z,ex,ey,eu,ez,tr,ts,q⟩:=c.raw.atPlace
 have ax:x=s.K-s.a-2*s.R:=by omega
 have ay:y=s.ly:=by have:=t.ly;omega
 subst x;subst y;subst u;subst z
 have alt:=q.new
 change _/\_/\MixOrd _ _ _ _ _ _ _ at alt
 exact ⟨by have:=d.site;omega,
  c.bs.1,
  c.bs.2,
  c.h0,
  l.nonneg,
  l.slots,
  by have:=d.site;omega,
  d.leading,
  d.middle,
  c.g0,
  c.g1,
  c.yr,
  d.denominator,
  by have:=d.source;omega,
  by have:=d.source;omega,
  by have:=d.second_source;omega,
  by have:=d.second_source;omega,
  d.factor,
  d.second_factor,
  d.plane,
  d.plane_upper,
  by have:=d.determinant;have:=c.h0;omega,
  by have:=d.companion;split_ifs <;> omega,
  d.polar,
  c.red,
  pr.rel.cop,
  c.node,
  l.triple,
  l.exceptional,
  pr.rel.first,
  pr.rel.second,
  by have:=nz.1;omega,
  pr.rel.cross rfl,
  pr.rel.source rfl,
  by have:=nz.2.2.2;split_ifs <;> omega,
  d.determinant,
  by have:=d.fourth;omega,
  c.ro,
  by rw [t.pole];split_ifs <;> omega,
  by have:=d.leading_odd;split_ifs <;> omega,
  c.sharper,
  c.par,
  c.tp,
  t.secondLower,
  pr.rel.pol.2.1,
  by intro a;rw [iteMax];exact pr.rel.pol.2.2 a,
  t.ly,
  by unfold Tri at tr;omega,
  by unfold Tri at ts;omega,
  nz.2.1,
  pr.rel.pole rfl,
  pr.rel.left rfl,
  pr.rel.right rfl,
  pr.n rfl,
  alt.1,
  alt.2.1,
  ⟨alt.2.2.u₀,alt.2.2.x₀,alt.2.2.y₀,alt.2.2.u₁,alt.2.2.g₀⟩,
  b.h114,
  b.h123,
  b.h116,
  b.h124,
  b.h125,
  b.h126,
  b.h120,
  b.h127⟩
private theorem local28 {s:Site} (t:Place .nq s) (l:Locator s) (pr:Previous .nq s):Q28.Facts s:=by
 obtain ⟨p,c,eq⟩:=t.cell
 have pe:=eq rfl
 subst p
 have d:=c.data
 have nz:=c.nz rfl
 obtain ⟨x,y,u,z,ex,ey,eu,ez,tr,ts,q⟩:=c.raw.atPlace
 have ax:x=s.K-s.a-2*s.R:=by omega
 have ay:y=s.ly:=by have:=t.ly;omega
 subst x;subst y;subst u;subst z
 have alt:=q.new
 change _/\_/\MixOrd _ _ _ _ _ _ _ at alt
 exact ⟨by have:=d.site;omega,
  c.h0,
  l.nonneg,
  l.slots,
  by have:=d.site;omega,
  d.leading,
  d.middle,
  c.g0,
  c.g1,
  c.yr,
  d.denominator,
  by have:=d.source;omega,
  by have:=d.source;omega,
  by have:=d.second_source;omega,
  by have:=d.second_source;omega,
  d.factor,
  d.second_factor,
  d.plane,
  d.plane_upper,
  by have:=d.determinant;have:=c.h0;omega,
  by have:=d.companion;split_ifs <;> omega,
  d.polar,
  d.polar_lower,
  c.red,
  pr.rel.cop,
  c.node,
  l.grid,
  pr.rel.first,
  pr.rel.second,
  by have:=nz.1;omega,
  pr.rel.cross rfl,
  pr.rel.source rfl,
  by have:=nz.2.2.2;split_ifs <;> omega,
  d.determinant,
  by have:=d.fourth;omega,
  c.ro,
  by rw [t.pole];split_ifs <;> omega,
  by simpa only [sub_eq_add_neg,neg_add] using d.second_companion,
  by have:=d.leading_odd;split_ifs <;> omega,
  by have:=c.sharp;split_ifs <;> omega,
  c.sharper,
  t.secondLower,
  pr.rel.pol.2.1,
  by intro a;rw [iteMax];exact pr.rel.pol.2.2 a,
  t.ly,
  by unfold Tri at tr;omega,
  by unfold Tri at ts;omega,
  nz.2.1,
  pr.rel.pole rfl,
  pr.rel.left rfl,
  pr.rel.right rfl⟩
structure Q29Extra (s : Site) : Prop where
 h99:(((s.R-s.T)%8)=0)
 h128:((s.G-(s.G%2))<=s.sec)
 h129:(((((s.U-s.T)-s.bb)-(((s.U-s.T)-s.bb)%2))+(2*s.bb))<=s.sec)
 h123:((((((((((((((38*((2*s.K)-(4*s.H)))-(21*s.L))-(43*s.S))+(17*s.a))-(10*s.d))+(24*s.j))-(17*(s.a%2)))+(130*s.i))-(8*s.b))+(38*(s.d+(2*s.C))))-(31*s.R))+(21*s.H))+(32*s.w))>=0)
 h116:(((((((((((5*((2*s.K)-(4*s.H)))-(2*s.L))-(4*s.S))+s.a)+s.j)-(s.a%2))+(18*s.i))-(4*s.b))+(2*(s.d+(2*s.C))))+(2*s.w))>=0)
 h130:(((((((0+(1*((2*s.K)-(4*s.H))))+((-1)*s.L))+(3*s.i))+((-1)*s.R))+(1*s.w))+(2*s.sec))>=0)
 h120:(((((((((((((5*((2*s.K)-(4*s.H)))-(3*s.L))-(6*s.S))+(4*s.a))+(3*s.j))-(4*(s.a%2)))+(20*s.i))-(1*s.b))+(6*(s.d+(2*s.C))))-(4*s.R))+(2*s.H))+(4*s.w))>=0)
private theorem local29 {s:Site} (t:Place .nq s) (l:Locator s) (pr:Previous .nq s) (b:Q29Extra s):Q29.Facts s:=by
 obtain ⟨p,c,eq⟩:=t.cell
 have pe:=eq rfl
 subst p
 have d:=c.data
 have nz:=c.nz rfl
 obtain ⟨x,y,u,z,ex,ey,eu,ez,tr,ts,q⟩:=c.raw.atPlace
 have ax:x=s.K-s.a-2*s.R:=by omega
 have ay:y=s.ly:=by have:=t.ly;omega
 subst x;subst y;subst u;subst z
 have alt:=q.new
 change _/\_/\MixOrd _ _ _ _ _ _ _ at alt
 exact ⟨by have:=d.site;omega,
  c.bs.1,
  c.h0,
  l.nonneg,
  l.slots,
  by have:=d.site;omega,
  d.leading,
  d.middle,
  c.g0,
  c.g1,
  c.yr,
  d.denominator,
  by have:=d.source;omega,
  by have:=d.source;omega,
  by have:=d.second_source;omega,
  by have:=d.second_source;omega,
  d.factor,
  d.second_factor,
  d.plane,
  d.plane_upper,
  by have:=d.determinant;have:=c.h0;omega,
  d.polar,
  d.polar_lower,
  c.red,
  c.node,
  l.triple,
  pr.rel.first,
  pr.rel.second,
  pr.rel.cross rfl,
  pr.rel.source rfl,
  by have:=nz.2.2.2;split_ifs <;> omega,
  d.determinant,
  by have:=d.fourth;omega,
  c.ro,
  by rw [t.pole];split_ifs <;> omega,
  by have:=d.leading_odd;split_ifs <;> omega,
  by have:=c.sharp;split_ifs <;> omega,
  c.sharper,
  c.tp,
  t.secondLower,
  pr.rel.pol.2.1,
  by intro a;rw [iteMax];exact pr.rel.pol.2.2 a,
  t.ly,
  by unfold Tri at tr;omega,
  by unfold Tri at ts;omega,
  pr.rel.pole rfl,
  pr.n rfl,
  alt.2.1,
  ⟨alt.2.2.u₀,alt.2.2.x₀,alt.2.2.y₀,alt.2.2.u₁,alt.2.2.g₀⟩,
  b.h99,
  b.h128,
  b.h129,
  b.h123,
  b.h116,
  b.h130,
  b.h120⟩
structure Q30Extra (s : Site) : Prop where
 h99:(((s.R-s.T)%8)=0)
 h131:(((s.R-s.T)-((s.R-s.T)%16))<=s.Pay)
 h132:((s.G%8)=0)
 h133:((((((((((0+(2*((2*s.K)-(4*s.H))))+((-1)*s.S))+(1*s.a))+(1*s.d))+((-1)*(s.a%2)))+(7*s.i))+(1*(s.d+(2*s.C))))+(2*s.T))+(1*s.Pay))>=0)
private theorem local30 {s:Site} (t:Place .nq s) (l:Locator s) (pr:Previous .nq s) (b:Q30Extra s):Q30.Facts s:=by
 obtain ⟨p,c,eq⟩:=t.cell
 have pe:=eq rfl
 subst p
 have d:=c.data
 have nz:=c.nz rfl
 obtain ⟨x,y,u,z,ex,ey,eu,ez,tr,ts,q⟩:=c.raw.atPlace
 have ax:x=s.K-s.a-2*s.R:=by omega
 have ay:y=s.ly:=by have:=t.ly;omega
 subst x;subst y;subst u;subst z
 have alt:=q.new
 change _/\_/\MixOrd _ _ _ _ _ _ _ at alt
 exact ⟨by have:=d.site;omega,
  c.bs.1,
  c.bs.2,
  c.h0,
  l.nonneg,
  l.slots,
  by have:=d.site;omega,
  d.leading,
  d.middle,
  c.g0,
  c.g1,
  c.yr,
  d.denominator,
  by have:=d.source;omega,
  by have:=d.source;omega,
  by have:=d.second_source;omega,
  by have:=d.second_source;omega,
  d.factor,
  d.second_factor,
  d.plane,
  d.plane_upper,
  by have:=d.determinant;have:=c.h0;omega,
  by have:=d.companion;split_ifs <;> omega,
  d.polar,
  d.polar_lower,
  c.red,
  pr.rel.cop,
  c.node,
  l.triple,
  pr.rel.first,
  pr.rel.second,
  by have:=nz.1;omega,
  pr.rel.cross rfl,
  pr.rel.source rfl,
  by have:=nz.2.2.2;split_ifs <;> omega,
  d.determinant,
  by have:=d.fourth;omega,
  c.ro,
  by rw [t.pole];split_ifs <;> omega,
  by simpa only [sub_eq_add_neg,neg_add] using d.second_companion,
  by have:=d.leading_odd;split_ifs <;> omega,
  by have:=c.sharp;split_ifs <;> omega,
  c.sharper,
  c.par,
  c.tp,
  t.secondLower,
  by intro a;rw [iteMax];exact pr.rel.pol.2.2 a,
  t.ly,
  by unfold Tri at tr;omega,
  by unfold Tri at ts;omega,
  nz.2.1,
  pr.rel.pole rfl,
  pr.rel.left rfl,
  pr.rel.right rfl,
  pr.n rfl,
  alt.1,
  b.h99,
  b.h131,
  b.h132,
  b.h133⟩
structure Q31Extra (s : Site) : Prop where
 h134:(((s.G-s.bb)%4)=0)
 h114:(((((((((((7*((2*s.K)-(4*s.H)))-(3*s.L))-(6*s.S))-s.d)+(2*s.j))+(24*s.i))+(3*(s.d+(2*s.C))))-(2*s.R))+(2*s.H))+(2*s.w))>=0)
 h123:((((((((((((((38*((2*s.K)-(4*s.H)))-(21*s.L))-(43*s.S))+(17*s.a))-(10*s.d))+(24*s.j))-(17*(s.a%2)))+(130*s.i))-(8*s.b))+(38*(s.d+(2*s.C))))-(31*s.R))+(21*s.H))+(32*s.w))>=0)
 h117:(((((((((((((8*((2*s.K)-(4*s.H)))-(3*s.L))-(8*s.S))+(2*s.a))+(2*s.d))+(1*s.j))-(2*(s.a%2)))+(28*s.i))+(4*(s.d+(2*s.C))))-(2*s.R))+(2*s.w))+(2*s.E))>=0)
 h124:((((((((((((7*((2*s.K)-(4*s.H)))-(3*s.L))-(6*s.S))+(1*s.a))+(3*s.d))-(1*(s.a%2)))+(25*s.i))-(1*s.b))+(3*(s.d+(2*s.C))))-(2*s.R))+(2*s.w))>=0)
 h118:(((((((((((((((16*((2*s.K)-(4*s.H)))-(6*s.L))-(16*s.S))+(4*s.a))+(6*s.d))+(1*s.j))-(4*(s.a%2)))+(57*s.i))-(1*s.b))+(8*(s.d+(2*s.C))))-(4*s.R))+(1*s.H))+(4*s.w))+(1*s.E))>=0)
 h119:(((((((((((((12*((2*s.K)-(4*s.H)))-(4*s.L))-(10*s.S))+s.a)+(4*s.d))-(s.a%2))+(49*s.i))-(8*s.b))+(4*(s.d+(2*s.C))))-(2*s.R))+s.T)+(2*s.w))>=0)
 h135:(((((((((((4*((2*s.K)-(4*s.H)))-s.L)-(4*s.S))+s.a)+s.d)-(s.a%2))+(14*s.i))-(4*s.b))+(s.d+(2*s.C)))+s.w)>=0)
 h136:((((((((0+(2*((2*s.K)-(4*s.H))))+((-1)*s.L))+((-1)*s.S))+(6*s.i))+((-1)*s.R))+(1*s.H))+(1*s.w))>=0)
 h120:(((((((((((((5*((2*s.K)-(4*s.H)))-(3*s.L))-(6*s.S))+(4*s.a))+(3*s.j))-(4*(s.a%2)))+(20*s.i))-(1*s.b))+(6*(s.d+(2*s.C))))-(4*s.R))+(2*s.H))+(4*s.w))>=0)
 h137:(((((((((((((16*((2*s.K)-(4*s.H)))-(5*s.L))-(18*s.S))+(5*s.a))+(6*s.d))+(1*s.j))-(5*(s.a%2)))+(55*s.i))+(8*(s.d+(2*s.C))))-(6*s.R))+(11*s.H))+(6*s.w))>=0)
private theorem local31 {s:Site} (t:Place .nq s) (l:Locator s) (pr:Previous .nq s) (b:Q31Extra s):Q31.Facts s:=by
 obtain ⟨p,c,eq⟩:=t.cell
 have pe:=eq rfl
 subst p
 have d:=c.data
 have nz:=c.nz rfl
 obtain ⟨x,y,u,z,ex,ey,eu,ez,tr,ts,q⟩:=c.raw.atPlace
 have ax:x=s.K-s.a-2*s.R:=by omega
 have ay:y=s.ly:=by have:=t.ly;omega
 subst x;subst y;subst u;subst z
 have alt:=q.new
 change _/\_/\MixOrd _ _ _ _ _ _ _ at alt
 exact ⟨by have:=d.site;omega,
  c.bs.1,
  c.h0,
  l.nonneg,
  l.slots,
  by have:=d.site;omega,
  d.leading,
  d.middle,
  c.g0,
  c.g1,
  c.yr,
  d.denominator,
  by have:=d.source;omega,
  by have:=d.source;omega,
  by have:=d.second_source;omega,
  by have:=d.second_source;omega,
  d.factor,
  d.second_factor,
  d.plane,
  d.plane_upper,
  by have:=d.determinant;have:=c.h0;omega,
  by have:=d.companion;split_ifs <;> omega,
  d.polar,
  d.polar_lower,
  c.red,
  pr.rel.cop,
  c.node,
  l.triple,
  pr.rel.first,
  pr.rel.second,
  by have:=nz.1;omega,
  pr.rel.cross rfl,
  pr.rel.source rfl,
  by have:=nz.2.2.2;split_ifs <;> omega,
  d.determinant,
  by have:=d.fourth;omega,
  c.ro,
  by rw [t.pole];split_ifs <;> omega,
  by simpa only [sub_eq_add_neg,neg_add] using d.second_companion,
  by have:=d.leading_odd;split_ifs <;> omega,
  by have:=c.sharp;split_ifs <;> omega,
  c.sharper,
  c.tp,
  t.secondLower,
  by intro a;rw [iteMax];exact pr.rel.pol.2.2 a,
  t.ly,
  by unfold Tri at tr;omega,
  by unfold Tri at ts;omega,
  nz.2.1,
  pr.rel.pole rfl,
  pr.rel.left rfl,
  pr.rel.right rfl,
  pr.n rfl,
  alt.1,
  alt.2.1,
  ⟨alt.2.2.u₀,alt.2.2.x₀,alt.2.2.y₀,alt.2.2.u₁,alt.2.2.g₀⟩,
  b.h134,
  b.h114,
  b.h123,
  b.h117,
  b.h124,
  b.h118,
  b.h119,
  b.h135,
  b.h136,
  b.h120,
  b.h137⟩
structure Q32Extra (s : Site) : Prop where
 h64:(((s.R-s.T)%4)=0)
private theorem local32 {s:Site} (t:Place .nq s) (l:Locator s) (pr:Previous .nq s) (b:Q32Extra s):Q32.Facts s:=by
 obtain ⟨p,c,eq⟩:=t.cell
 have pe:=eq rfl
 subst p
 have d:=c.data
 have nz:=c.nz rfl
 obtain ⟨x,y,u,z,ex,ey,eu,ez,tr,ts,q⟩:=c.raw.atPlace
 have ax:x=s.K-s.a-2*s.R:=by omega
 have ay:y=s.ly:=by have:=t.ly;omega
 subst x;subst y;subst u;subst z
 have alt:=q.new
 change _/\_/\MixOrd _ _ _ _ _ _ _ at alt
 exact ⟨by have:=d.site;omega,
  c.bs.1,
  c.bs.2,
  c.h0,
  l.nonneg,
  l.slots,
  by have:=d.site;omega,
  d.leading,
  d.middle,
  c.g0,
  c.g1,
  c.yr,
  d.denominator,
  by have:=d.source;omega,
  by have:=d.source;omega,
  by have:=d.second_source;omega,
  by have:=d.second_source;omega,
  d.factor,
  d.second_factor,
  d.plane,
  d.plane_upper,
  by have:=d.determinant;have:=c.h0;omega,
  by have:=d.companion;split_ifs <;> omega,
  d.polar,
  d.polar_lower,
  c.red,
  pr.rel.cop,
  c.node,
  l.triple,
  pr.rel.first,
  pr.rel.second,
  by have:=nz.1;omega,
  pr.rel.cross rfl,
  pr.rel.source rfl,
  by have:=nz.2.2.2;split_ifs <;> omega,
  d.determinant,
  by have:=d.fourth;omega,
  c.ro,
  by rw [t.pole];split_ifs <;> omega,
  by simpa only [sub_eq_add_neg,neg_add] using d.second_companion,
  by have:=d.leading_odd;split_ifs <;> omega,
  by have:=c.sharp;split_ifs <;> omega,
  c.sharper,
  fun h => c.boost h.1 h.2,
  c.tp,
  t.secondLower,
  pr.rel.pol.2.1,
  by intro a;rw [iteMax];exact pr.rel.pol.2.2 a,
  t.ly,
  by unfold Tri at tr;omega,
  by unfold Tri at ts;omega,
  nz.2.1,
  pr.rel.pole rfl,
  pr.rel.left rfl,
  pr.rel.right rfl,
  pr.n rfl,
  b.h64⟩
structure Q33Extra (s : Site) : Prop where
 h138:(((s.R-s.T)%64)=0)
 h139:((s.G%2)=0)
 h140:((((((((((((35*((2*s.K)-(4*s.H)))+((-67)*s.S))+(17*s.a))+(34*s.d))+((-1)*s.j))+((-17)*(s.a%2)))+(138*s.i))+((-21)*s.b))+(32*(s.d+(2*s.C))))+(1*s.R))+(1*s.H))>=0)
private theorem local33 {s:Site} (t:Place .nr s) (l:Locator s) (pr:Previous .nr s) (b:Q33Extra s):Q33.Facts s:=by
 obtain ⟨p,c,eq⟩:=t.cell
 have pe:=eq rfl
 subst p
 have d:=c.data
 have nz:=c.nz rfl
 obtain ⟨x,y,u,z,ex,ey,eu,ez,tr,ts,q⟩:=c.raw.atPlace
 have ax:x=s.K-s.a-2*s.R:=by omega
 have ay:y=s.ly:=by have:=t.ly;omega
 subst x;subst y;subst u;subst z
 have alt:=q.new
 change _/\_/\GPay _ _ _ _ _ at alt
 exact ⟨by have:=d.site;omega,
  c.bs.1,
  c.bs.2,
  c.h0,
  l.nonneg,
  l.slots,
  by have:=d.site;omega,
  d.leading,
  d.middle,
  c.g0,
  c.g1,
  c.yr,
  d.denominator,
  by have:=d.source;omega,
  by have:=d.source;omega,
  by have:=d.second_source;omega,
  by have:=d.second_source;omega,
  d.factor,
  d.second_factor,
  d.plane,
  d.plane_upper,
  by have:=d.determinant;have:=c.h0;omega,
  by have:=d.companion;split_ifs <;> omega,
  d.polar,
  d.polar_lower,
  c.red,
  pr.rel.cop,
  c.node,
  l.triple,
  pr.rel.first,
  pr.rel.second,
  by have:=nz.1;omega,
  pr.rel.cross rfl,
  pr.rel.source rfl,
  by have:=nz.2.2.2;split_ifs <;> omega,
  d.determinant,
  by have:=d.fourth;omega,
  c.ro,
  by rw [t.pole];split_ifs <;> omega,
  by simpa only [sub_eq_add_neg,neg_add] using d.second_companion,
  by have:=d.leading_odd;split_ifs <;> omega,
  by have:=c.sharp;split_ifs <;> omega,
  c.sharper,
  fun h => c.boost h.1 h.2,
  c.tp,
  t.secondLower,
  by intro a;rw [iteMax];exact pr.rel.pol.2.2 a,
  t.ly,
  by unfold Tri at tr;omega,
  by unfold Tri at ts;omega,
  nz.2.1,
  pr.rel.pole rfl,
  pr.rel.left rfl,
  pr.rel.right rfl,
  pr.n rfl,
  alt.1,
  b.h138,
  b.h139,
  b.h140⟩
structure Q34Extra (s : Site) : Prop where
 h99:(((s.R-s.T)%8)=0)
 h131:(((s.R-s.T)-((s.R-s.T)%16))<=s.Pay)
 h145:((s.G%4)=0)
 h146:(((((((((((((4*((2*s.K)-(4*s.H)))-s.L)-(5*s.S))+s.a)+s.d)+(2*s.j))-(s.a%2))+(16*s.i))-(3*s.b))+(s.d+(2*s.C)))-s.R)+(2*(s.v+(2*s.aa))))>=0)
 h147:(((((((((((((4*((2*s.K)-(4*s.H)))-s.L)-(5*s.S))+s.a)+s.d)+(2*s.j))-(s.a%2))+(16*s.i))-(4*s.b))+(s.d+(2*s.C)))-s.R)+(2*(s.v+(2*s.aa))))>=0)
 h148:(((((((((((((21*((2*s.K)-(4*s.H)))-(4*s.L))-(24*s.S))+(4*s.a))+(11*s.d))-(4*(s.a%2)))+(74*s.i))-(8*s.b))+(8*s.aa))+(3*(s.d+(2*s.C))))-(2*s.R))+(4*s.v))>=0)
 h149:((((((((((((((17*((2*s.K)-(4*s.H)))-(3*s.L))-(19*s.S))+(4*s.a))+(7*s.d))+(1*s.j))-(4*(s.a%2)))+(60*s.i))-(8*s.b))+(8*s.aa))+(1*(s.d+(2*s.C))))-(1*s.R))+(4*s.v))>=0)
 h150:(((((((((((((74*((2*s.K)-(4*s.H)))-(8*s.L))-(92*s.S))+(24*s.a))+(38*s.d))+(6*s.j))-(24*(s.a%2)))+(265*s.i))-(56*s.b))+(50*s.aa))-(3*s.R))+(25*s.v))>=0)
 h151:(((((((((((((161*((2*s.K)-(4*s.H)))-(26*s.L))-(188*s.S))+(42*s.a))+(86*s.d))-(42*(s.a%2)))+(568*s.i))-(68*s.b))+(68*s.aa))+(18*(s.d+(2*s.C))))-(6*s.R))+(34*s.v))>=0)
 h152:((((((((((2*((2*s.K)-(4*s.H)))+((-2)*s.S))+(1*s.a))+(1*s.j))+((-1)*(s.a%2)))+(11*s.i))+(2*(s.d+(2*s.C))))+(2*s.T))+(1*s.Pay))>=0)
 h153:(((((((((((0+(2*((2*s.K)-(4*s.H))))+((-1)*s.S))+(1*s.a))+((-1)*s.d))+(1*s.j))+((-1)*(s.a%2)))+(8*s.i))+(1*(s.d+(2*s.C))))+(2*s.T))+(1*s.Pay))>=0)
 h154:((((((((((((((25*((2*s.K)-(4*s.H)))-(5*s.L))-(28*s.S))+(6*s.a))+(12*s.d))-(6*(s.a%2)))+(87*s.i))-(9*s.b))+(8*s.aa))+(4*(s.d+(2*s.C))))-(2*s.R))+(21*s.H))+(4*s.v))>=0)
 h155:((((((((((((((38*((2*s.K)-(4*s.H)))-(6*s.L))-(44*s.S))+(10*s.a))+(22*s.d))-(4*s.j))-(10*(s.a%2)))+(131*s.i))-(15*s.b))+(8*s.aa))+(6*(s.d+(2*s.C))))-(1*s.R))+(4*s.v))>=0)
 h156:(((((((((((((((((17*((2*s.K)-(4*s.H)))-(4*s.L))-(13*s.S))+(4*s.a))+(8*s.d))+(1*s.j))-(4*(s.a%2)))+(80*s.i))-(25*s.b))+(6*s.aa))+(4*(s.d+(2*s.C))))-(2*s.R))+(32*s.H))+(6*s.T))+(3*s.v))+(3*s.Pay))>=0)
private theorem local34 {s:Site} (t:Place .nr s) (l:Locator s) (pr:Previous .nr s) (b:Q34Extra s):Q34.Facts s:=by
 obtain ⟨p,c,eq⟩:=t.cell
 have pe:=eq rfl
 subst p
 have d:=c.data
 have nz:=c.nz rfl
 obtain ⟨x,y,u,z,ex,ey,eu,ez,tr,ts,q⟩:=c.raw.atPlace
 have ax:x=s.K-s.a-2*s.R:=by omega
 have ay:y=s.ly:=by have:=t.ly;omega
 subst x;subst y;subst u;subst z
 have alt:=q.new
 change _/\_/\GPay _ _ _ _ _ at alt
 exact ⟨by have:=d.site;omega,
  c.bs.1,
  c.bs.2,
  c.h0,
  l.nonneg,
  l.slots,
  by have:=d.site;omega,
  d.leading,
  d.middle,
  c.g0,
  c.g1,
  c.yr,
  d.denominator,
  by have:=d.source;omega,
  by have:=d.source;omega,
  by have:=d.second_source;omega,
  by have:=d.second_source;omega,
  d.factor,
  d.second_factor,
  d.plane,
  d.plane_upper,
  by have:=d.determinant;have:=c.h0;omega,
  by have:=d.companion;split_ifs <;> omega,
  d.polar,
  d.polar_lower,
  c.red,
  pr.rel.cop,
  c.node,
  l.triple,
  pr.rel.first,
  pr.rel.second,
  by have:=nz.1;omega,
  pr.rel.cross rfl,
  pr.rel.source rfl,
  by have:=nz.2.2.2;split_ifs <;> omega,
  d.determinant,
  by have:=d.fourth;omega,
  c.ro,
  by rw [t.pole];split_ifs <;> omega,
  by simpa only [sub_eq_add_neg,neg_add] using d.second_companion,
  by have:=d.leading_odd;split_ifs <;> omega,
  by have:=c.sharp;split_ifs <;> omega,
  c.sharper,
  c.par,
  fun h => c.boost h.1 h.2,
  c.tp,
  fun h => c.one h.1 h.2.1 h.2.2,
  t.secondLower,
  by intro a;rw [iteMax];exact pr.rel.pol.2.2 a,
  t.ly,
  by unfold Tri at tr;omega,
  by unfold Tri at ts;omega,
  nz.2.1,
  pr.rel.pole rfl,
  pr.rel.left rfl,
  pr.rel.right rfl,
  pr.n rfl,
  alt.1,
  alt.2.1,
  alt.2.2.a,
  alt.2.2.b,
  q.quo rfl,
  b.h99,
  b.h131,
  b.h145,
  b.h146,
  b.h147,
  b.h148,
  b.h149,
  b.h150,
  b.h151,
  b.h152,
  b.h153,
  b.h154,
  b.h155,
  b.h156⟩
private theorem local35 {s:Site} (t:Place .nr s) (l:Locator s) (pr:Previous .nr s):Q35.Facts s:=by
 obtain ⟨p,c,eq⟩:=t.cell
 have pe:=eq rfl
 subst p
 have d:=c.data
 have nz:=c.nz rfl
 exact ⟨by have:=d.site;omega,
  d.leading,
  d.middle,
  by have:=d.source;omega,
  d.factor⟩
structure Q36Extra (s : Site) : Prop where
 h99:(((s.R-s.T)%8)=0)
 h128:((s.G-(s.G%2))<=s.sec)
 h157:((s.G-((s.G-s.bb)%2))<=s.sec)
 h158:((((s.G-s.bb)-((s.G-s.bb)%2))+(2*s.bb))<=s.sec)
 h129:(((((s.U-s.T)-s.bb)-(((s.U-s.T)-s.bb)%2))+(2*s.bb))<=s.sec)
 h159:((((((-s.S)-s.T)-s.bb)-((((-s.S)-s.T)-s.bb)%2))+(2*s.bb))<=s.sec)
private theorem local36 {s:Site} (t:Place .nr s) (l:Locator s) (pr:Previous .nr s) (b:Q36Extra s):Q36.Facts s:=by
 obtain ⟨p,c,eq⟩:=t.cell
 have pe:=eq rfl
 subst p
 have d:=c.data
 have nz:=c.nz rfl
 obtain ⟨x,y,u,z,ex,ey,eu,ez,tr,ts,q⟩:=c.raw.atPlace
 have ax:x=s.K-s.a-2*s.R:=by omega
 have ay:y=s.ly:=by have:=t.ly;omega
 subst x;subst y;subst u;subst z
 have alt:=q.new
 change _/\_/\GPay _ _ _ _ _ at alt
 exact ⟨by have:=d.site;omega,
  c.bs.1,
  c.h0,
  l.nonneg,
  l.slots,
  by have:=d.site;omega,
  d.leading,
  d.middle,
  c.g0,
  c.g1,
  c.yr,
  d.denominator,
  by have:=d.source;omega,
  by have:=d.source;omega,
  by have:=d.second_source;omega,
  by have:=d.second_source;omega,
  d.factor,
  d.second_factor,
  d.plane,
  d.plane_upper,
  by have:=d.determinant;have:=c.h0;omega,
  by have:=d.companion;split_ifs <;> omega,
  d.polar,
  d.polar_lower,
  c.red,
  pr.rel.cop,
  c.node,
  l.triple,
  l.grid,
  pr.rel.first,
  pr.rel.second,
  pr.rel.cross rfl,
  d.determinant,
  by have:=d.fourth;omega,
  c.ro,
  by rw [t.pole];split_ifs <;> omega,
  by have:=d.leading_odd;split_ifs <;> omega,
  by have:=c.sharp;split_ifs <;> omega,
  c.sharper,
  c.tp,
  t.secondLower,
  t.ly,
  by unfold Tri at tr;omega,
  by unfold Tri at ts;omega,
  nz.2.1,
  pr.rel.pole rfl,
  pr.rel.left rfl,
  pr.rel.right rfl,
  pr.n rfl,
  b.h99,
  b.h128,
  b.h157,
  b.h158,
  b.h129,
  b.h159⟩
private theorem local37 {s:Site} (t:Place .nr s) (l:Locator s) (pr:Previous .nr s):Q37.Facts s:=by
 obtain ⟨p,c,eq⟩:=t.cell
 have pe:=eq rfl
 subst p
 have d:=c.data
 have nz:=c.nz rfl
 obtain ⟨x,y,u,z,ex,ey,eu,ez,tr,ts,q⟩:=c.raw.atPlace
 have ax:x=s.K-s.a-2*s.R:=by omega
 have ay:y=s.ly:=by have:=t.ly;omega
 subst x;subst y;subst u;subst z
 have alt:=q.new
 change _/\_/\GPay _ _ _ _ _ at alt
 exact ⟨by have:=d.site;omega,
  c.bs.1,
  c.bs.2,
  c.h0,
  l.nonneg,
  l.slots,
  by have:=d.site;omega,
  d.leading,
  d.middle,
  c.g0,
  c.g1,
  c.yr,
  d.denominator,
  by have:=d.source;omega,
  by have:=d.source;omega,
  by have:=d.second_source;omega,
  by have:=d.second_source;omega,
  d.factor,
  d.second_factor,
  d.plane,
  d.plane_upper,
  by have:=d.determinant;have:=c.h0;omega,
  by have:=d.companion;split_ifs <;> omega,
  d.polar,
  d.polar_lower,
  c.red,
  pr.rel.cop,
  c.node,
  l.triple,
  l.grid,
  pr.rel.first,
  pr.rel.second,
  by have:=nz.1;omega,
  pr.rel.cross rfl,
  pr.rel.source rfl,
  by have:=nz.2.2.2;split_ifs <;> omega,
  d.determinant,
  by have:=d.fourth;omega,
  c.ro,
  by rw [t.pole];split_ifs <;> omega,
  by simpa only [sub_eq_add_neg,neg_add] using d.second_companion,
  by have:=d.leading_odd;split_ifs <;> omega,
  by have:=c.sharp;split_ifs <;> omega,
  c.sharper,
  c.par,
  c.tp,
  t.secondLower,
  by intro a;rw [iteMax];exact pr.rel.pol.2.2 a,
  t.ly,
  by unfold Tri at tr;omega,
  by unfold Tri at ts;omega,
  nz.2.1,
  pr.rel.pole rfl,
  pr.rel.left rfl,
  pr.rel.right rfl,
  pr.n rfl⟩
private theorem local38 {s:Site} (t:Place .nr s) (l:Locator s) (pr:Previous .nr s):Q38.Facts s:=by
 obtain ⟨p,c,eq⟩:=t.cell
 have pe:=eq rfl
 subst p
 have d:=c.data
 have nz:=c.nz rfl
 obtain ⟨x,y,u,z,ex,ey,eu,ez,tr,ts,q⟩:=c.raw.atPlace
 have ax:x=s.K-s.a-2*s.R:=by omega
 have ay:y=s.ly:=by have:=t.ly;omega
 subst x;subst y;subst u;subst z
 have alt:=q.new
 change _/\_/\GPay _ _ _ _ _ at alt
 exact ⟨by have:=d.site;omega,
  c.bs.1,
  c.h0,
  l.nonneg,
  l.slots,
  by have:=d.site;omega,
  d.leading,
  d.middle,
  c.g0,
  c.g1,
  c.yr,
  d.denominator,
  by have:=d.source;omega,
  by have:=d.second_source;omega,
  by have:=d.second_source;omega,
  d.factor,
  d.second_factor,
  d.plane,
  d.plane_upper,
  by have:=d.determinant;have:=c.h0;omega,
  by have:=d.companion;split_ifs <;> omega,
  d.polar,
  c.red,
  pr.rel.cop,
  c.node,
  l.triple,
  pr.rel.first,
  pr.rel.second,
  by have:=nz.1;omega,
  pr.rel.cross rfl,
  by have:=nz.2.2.2;split_ifs <;> omega,
  d.determinant,
  by have:=d.fourth;omega,
  c.ro,
  by rw [t.pole];split_ifs <;> omega,
  by simpa only [sub_eq_add_neg,neg_add] using d.second_companion,
  by have:=d.leading_odd;split_ifs <;> omega,
  by have:=c.sharp;split_ifs <;> omega,
  c.sharper,
  c.tp,
  t.secondLower,
  by intro a;rw [iteMax];exact pr.rel.pol.2.2 a,
  t.ly,
  by unfold Tri at tr;omega,
  by unfold Tri at ts;omega,
  nz.2.1,
  pr.rel.pole rfl,
  pr.rel.left rfl,
  pr.rel.right rfl,
  pr.n rfl⟩
structure Q39Extra (s : Site) : Prop where
 h64:(((s.R-s.T)%4)=0)
 h160:(((s.R-s.T)-((s.R-s.T)%8))<=s.Pay)
 h146:(((((((((((((4*((2*s.K)-(4*s.H)))-s.L)-(5*s.S))+s.a)+s.d)+(2*s.j))-(s.a%2))+(16*s.i))-(3*s.b))+(s.d+(2*s.C)))-s.R)+(2*(s.v+(2*s.aa))))>=0)
 h147:(((((((((((((4*((2*s.K)-(4*s.H)))-s.L)-(5*s.S))+s.a)+s.d)+(2*s.j))-(s.a%2))+(16*s.i))-(4*s.b))+(s.d+(2*s.C)))-s.R)+(2*(s.v+(2*s.aa))))>=0)
 h148:(((((((((((((21*((2*s.K)-(4*s.H)))-(4*s.L))-(24*s.S))+(4*s.a))+(11*s.d))-(4*(s.a%2)))+(74*s.i))-(8*s.b))+(8*s.aa))+(3*(s.d+(2*s.C))))-(2*s.R))+(4*s.v))>=0)
 h149:((((((((((((((17*((2*s.K)-(4*s.H)))-(3*s.L))-(19*s.S))+(4*s.a))+(7*s.d))+(1*s.j))-(4*(s.a%2)))+(60*s.i))-(8*s.b))+(8*s.aa))+(1*(s.d+(2*s.C))))-(1*s.R))+(4*s.v))>=0)
 h150:(((((((((((((74*((2*s.K)-(4*s.H)))-(8*s.L))-(92*s.S))+(24*s.a))+(38*s.d))+(6*s.j))-(24*(s.a%2)))+(265*s.i))-(56*s.b))+(50*s.aa))-(3*s.R))+(25*s.v))>=0)
 h151:(((((((((((((161*((2*s.K)-(4*s.H)))-(26*s.L))-(188*s.S))+(42*s.a))+(86*s.d))-(42*(s.a%2)))+(568*s.i))-(68*s.b))+(68*s.aa))+(18*(s.d+(2*s.C))))-(6*s.R))+(34*s.v))>=0)
 h161:(((1*s.j)+(1*s.i))>=0)
 h154:((((((((((((((25*((2*s.K)-(4*s.H)))-(5*s.L))-(28*s.S))+(6*s.a))+(12*s.d))-(6*(s.a%2)))+(87*s.i))-(9*s.b))+(8*s.aa))+(4*(s.d+(2*s.C))))-(2*s.R))+(21*s.H))+(4*s.v))>=0)
 h162:(((((((((((((((((9*((2*s.K)-(4*s.H)))-(1*s.L))-(10*s.S))+(2*s.a))+(3*s.d))+(5*s.j))-(2*(s.a%2)))+(36*s.i))+(3*s.b))+(10*s.aa))+(2*(s.d+(2*s.C))))-(4*s.R))+(12*s.H))+(4*s.T))+(5*s.v))+(2*s.Pay))>=0)
 h163:(((((((((((((((((16*((2*s.K)-(4*s.H)))-(2*s.L))-(17*s.S))+(6*s.a))+(10*s.d))+(1*s.j))-(6*(s.a%2)))+(60*s.i))-(9*s.b))+(6*s.aa))+(7*(s.d+(2*s.C))))-(1*s.R))+(16*s.H))+(6*s.T))+(3*s.v))+(3*s.Pay))>=0)
private theorem local39 {s:Site} (t:Place .nr s) (l:Locator s) (pr:Previous .nr s) (b:Q39Extra s):Q39.Facts s:=by
 obtain ⟨p,c,eq⟩:=t.cell
 have pe:=eq rfl
 subst p
 have d:=c.data
 have nz:=c.nz rfl
 obtain ⟨x,y,u,z,ex,ey,eu,ez,tr,ts,q⟩:=c.raw.atPlace
 have ax:x=s.K-s.a-2*s.R:=by omega
 have ay:y=s.ly:=by have:=t.ly;omega
 subst x;subst y;subst u;subst z
 have alt:=q.new
 change _/\_/\GPay _ _ _ _ _ at alt
 exact ⟨by have:=d.site;omega,
  c.bs.1,
  c.bs.2,
  c.h0,
  l.nonneg,
  l.slots,
  by have:=d.site;omega,
  d.leading,
  d.middle,
  c.g0,
  c.g1,
  c.yr,
  d.denominator,
  by have:=d.source;omega,
  by have:=d.source;omega,
  by have:=d.second_source;omega,
  by have:=d.second_source;omega,
  d.factor,
  d.second_factor,
  d.plane,
  d.plane_upper,
  by have:=d.determinant;have:=c.h0;omega,
  by have:=d.companion;split_ifs <;> omega,
  d.polar,
  c.red,
  pr.rel.cop,
  c.node,
  l.triple,
  pr.rel.first,
  pr.rel.second,
  by have:=nz.1;omega,
  pr.rel.cross rfl,
  pr.rel.source rfl,
  by have:=nz.2.2.2;split_ifs <;> omega,
  d.determinant,
  by have:=d.fourth;omega,
  by rw [t.pole];split_ifs <;> omega,
  by simpa only [sub_eq_add_neg,neg_add] using d.second_companion,
  by have:=d.leading_odd;split_ifs <;> omega,
  by have:=c.sharp;split_ifs <;> omega,
  c.sharper,
  c.tp,
  t.secondLower,
  pr.rel.pol.2.1,
  by intro a;rw [iteMax];exact pr.rel.pol.2.2 a,
  t.ly,
  by unfold Tri at tr;omega,
  by unfold Tri at ts;omega,
  nz.2.1,
  pr.rel.pole rfl,
  pr.rel.left rfl,
  pr.rel.right rfl,
  pr.n rfl,
  alt.1,
  alt.2.2.a,
  alt.2.2.b,
  q.quo rfl,
  b.h64,
  b.h160,
  b.h146,
  b.h147,
  b.h148,
  b.h149,
  b.h150,
  b.h151,
  b.h161,
  b.h154,
  b.h162,
  b.h163⟩
private theorem halfExtras {s:Site} (t:Place .ha s) (l:Locator s) (pr:Previous .ha s) (step:HalfStep s) :
 HaExtras s:=by
 obtain ⟨_,w,_⟩:=t.cell
 have d:=w.data
 have ha:=pr.half rfl
 have det:=step
 obtain ⟨x,y,u,z,ex,ey,eu,ez,cut⟩:=det
 have ax:x=s.K-s.a-2*s.R:=by clear * - ex;omega
 have ay:y=s.ly:=by have ly:=t.ly;clear * - ly ey;omega
 subst x;subst y;subst u;subst z
 change _/\_/\_/\_ at cut
 exact ⟨l.nonneg,
  l.slots,
  by have:=d.site;omega,
  l.triple,
  l.exceptional,
  l.grid,
  pr.rel.first,
  by rw [t.pole];split_ifs <;> omega,
  t.secondLower,
  by intro a;rw [iteMax];exact pr.rel.pol.2.2 a,
  t.ly,
  pr.z rfl,
  cut.2.1,
  cut.2.2.1,
  cut.2.2.2,
  ha.h39,
  ha.h40,
  ha.h41 step,
  ha.h42 step,
  ha.h43 step,
  ha.h72 step,
  ha.h73 step,
  ha.h44 step,
  by have h:=Q25.cut (local25 t l pr);clear * - h;omega,
  ha.h46 step,
  ha.h74,
  ha.h75,
  ha.h76,
  ha.h77⟩
structure Frame (x : Point) : Prop where
 n0:0<=x.n0
 n1:0<=x.n1
 v:0<=x.v
 z:0<=x.z
 E:0<=x.E
 parts:x.p=x.n0+x.n1
 wt:x.t+5242874<=5669630
 charge:x.E+3*x.v<=285962
 tight:1000*x.t+1317*x.p<=322017000+1145*x.v
 thin:0<=x.x20/\x.x20<=x.E
 za:x.z<=x.a
 qa:2*x.o+1<=x.a+x.h
 y:0<=x.y
 a:x.a<=x.t
 h:x.h+2<=x.t
 c:0<=x.c
 k:x.k+x.c+5<=2*x.t
 phi:2*x.o+x.c+3<=2*x.t
 first:x.o=x.j+2*x.y
 pole:2097152-x.b-4*x.u<=4*x.Zz
 next:4*x.u+2*x.d<=x.j
 comp:x.e<=x.o+x.t-4\/x.e<=2*x.o+2*x.c-2
 pol:x.e<=x.k\/x.e<=2*x.a+4*x.r
 rev:2*x.a+4*x.r<=x.k\/2*x.a+4*x.r<=x.e
 det:x.k<=x.e\/x.k<=2*x.a+4*x.r
 quartic:x.b=max (x.t-x.a-4) (max (4*x.c-4) (x.h-x.a+2*x.c-2))
 plane:2*(x.a+x.r+x.fo-x.j-x.y)<=x.t-2\/
  4*(x.a+x.r+x.fo-x.j-x.y)<=2*(x.a+x.t-x.o)-x.c-7
 base:524288+4*x.v<=x.r+x.k+3*x.p
 den:x.d<=x.fo
 ru:4*x.r<=x.b
 firstCap:4*x.firstMax<=x.a+x.h-2*x.j
 split:2097152-x.b-2*(x.fo-x.d)<=4*x.Zz\/524288-x.r-x.u<=x.Zz
 cost:x.costV<=x.vc
 distance:2*x.e<=x.b+4*x.o\/x.e<=2*(x.o+x.r+(x.firstMax-x.y))
 finite:1048576+x.o-x.e+2*x.Zz+x.j-2*x.d<=3*x.k+10*x.p-12*x.v+x.a-x.z
structure Zero (x : Point) : Prop where
 sameHeight:x.firstMax=x.u
 factor:x.a+x.h=3*x.j-2*x.d
 odd:x.fo=x.d+2*x.y
 loss:2*(524288+x.j+x.y)-x.e<=2*x.Zz
 jd:x.z<=x.j-x.d+x.p
structure Cross (x : Point) : Prop where
 degree:2*x.P+x.j+1<=x.a+x.h
 first:2*(x.P+x.r)<=2*x.y+x.t-4\/
  4*(x.P+x.r)<=4*x.y+2*(x.h+x.t-x.o)-x.c-7
 total:0<=6*(x.k-4*x.v)-4*(1048576+x.o-x.e)-2*x.Zz+x.a+11*x.d-
  4*x.j-x.z+28*x.p-6*x.n1+3*x.P
 small:0<=4*(x.k-4*x.v)-(1048576+x.o-x.e)-4*x.Zz+x.a+3*x.d-x.j-x.z+14*x.p+x.P
/- Raw finite orders. The cost estimates and degree identities are kept
separate so an upper bound cannot replace a signed sum in a site lift. -/
variable {ι : Type*} {A : Finset ι} {v : ι → Site} {x : Point}
structure Orders (c : Tag) (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 atSite : ∀ i ∈ A,Place c (v i)
 det:(∑ i ∈ A,(2*(v i).K-4*(v i).H))=x.k-4*x.v
 triple:(∑ i ∈ A,(v i).H)=x.v
 slots:(∑ i ∈ A,(v i).i)=x.p
 one:(∑ i ∈ A,(v i).b)=x.n1
 leading:(∑ i ∈ A,(v i).a)=x.a
 middle:(∑ i ∈ A,(v i).h)=x.h
 parity:(∑ i ∈ A,(v i).a%2)=x.z
 first:(∑ i ∈ A,(v i).j)=x.j
 second:(∑ i ∈ A,(v i).d)=x.d
 den:(∑ i ∈ A,(v i).aa)=x.y
 odd:x.fo=x.d+2*(∑ i ∈ A,(v i).bb)
 cross:c.zero=false->(∑ i ∈ A,((v i).d+2*(v i).C))=x.P
 pole:(∑ i ∈ A,(v i).S)=x.Zz
 loss:(∑ i ∈ A,-(v i).L)=x.e-(1048576+x.o)
 R:(∑ i ∈ A,(v i).R)=x.r
 T:x.r=(∑ i ∈ A,(v i).T)+524288
 V:(∑ i ∈ A,(v i).v)=x.costV
 W:(∑ i ∈ A,(v i).w)<=x.limit
 fee:(∑ i ∈ A,(v i).fee)<=x.costF
 exc:(∑ i ∈ A,(v i).E)=x.E
namespace Orders
variable {c : Tag} (o : Orders c A v x)
include o
theorem sumK2:(∑ i ∈ A,2*(v i).K)=x.k:=by
 have b:=o.det
 rw [Finset.sum_sub_distrib,<- Finset.mul_sum _ _ 4,o.triple] at b
 omega
theorem sumL:(∑ i ∈ A,(v i).L)=1048576+x.o-x.e:=by
 have b:=o.loss
 rw [Finset.sum_neg_distrib] at b
 omega
theorem sumT:(∑ i ∈ A,(v i).T)=x.r-524288:=by have:=o.T;omega
theorem sumbb:2*(∑ i ∈ A,(v i).bb)=x.fo-x.d:=by have:=o.odd;omega
end Orders
private theorem haLocal {s:Site} (t:Place .ha s) (h:HaExtras s):Q03.Facts s:=by
 obtain ⟨p,c,_⟩:=t.cell
 exact haOfCell c h
theorem haThin (o:Orders .ha A v x) (q : ∀ i ∈ A,Q03.Facts (v i))
 (thin:(∑ i ∈ A,if (v i).E=1/\((v i).a≠1\/(v i).h≠0) then 1 else 0:ℤ)<=x.x20) :
 x.E<=x.x20:=by
 rw [<- o.exc]
 exact (Finset.sum_congr rfl (fun i hi => (haCounts (q i hi)).2.1)).le.trans thin
private theorem row84 (f:Frame x) :
 (-10)*x.p+(12*x.v+(x.z+((-1)*x.a+((-3)*x.k+((-1)*x.e+(x.o+(x.j+((-2)*x.d+(2*x.Zz)))))))))<=-1048576:=by
 have:=f.finite
 omega
private theorem row0 (f:Frame x) :
 (-1)*x.a+((-1)*x.h+(2*x.o))<=-1:=by
 have:=f.qa
 omega
private theorem row1 (f:Frame x) :
 (-1)*x.n0<=0:=by
 have:=f.n0
 omega
private theorem row2 (f:Frame x) :
 (-1)*x.v<=0:=by
 have:=f.v
 omega
private theorem row3 (f:Frame x) :
 x.p+((-1)*x.n0+((-1)*x.n1))<=0:=by
 have:=f.parts
 omega
private theorem row4 (f:Frame x) :
 (-1)*x.y<=0:=by
 have:=f.y
 omega
private theorem row5 (f:Frame x) :
 (-1)*x.t+(x.a)<=0:=by
 have:=f.a
 omega
private theorem row6 (f:Frame x) :
 (-1)*x.c<=0:=by
 have:=f.c
 omega
private theorem row7 (f:Frame x) :
 (-2)*x.t+(x.k+(x.c))<=-5:=by
 have:=f.k
 omega
private theorem row8 (f:Frame x) :
 x.o+((-1)*x.j+((-2)*x.y))<=0:=by
 have:=f.first
 omega
private theorem row9 (f:Frame x) :
 (-4)*x.u+((-1)*x.b+((-4)*x.Zz))<=-2097152:=by
 have:=f.pole
 omega
private theorem row10 (f:Frame x) :
 (-1)*x.j+(4*x.u+(2*x.d))<=0:=by
 have:=f.next
 omega
private theorem row11 (f:Frame x) :
 4*x.r+((-1)*x.b)<=0:=by
 have:=f.ru
 omega
private theorem row12 (f:Frame x) :
 (-1)*x.t+(x.a+((-4)*x.c+(x.b)))<=-4:=by
 have:=f.quartic
 have:=f.a
 have:=f.h
 have:=f.c
 omega
private theorem row13 (f:Frame x) :
 (-4)*x.t+(4*x.a+(x.c+(2*x.o+(4*x.r+((-4)*x.j+((-4)*x.y+(4*x.fo)))))))<=-7:=by
 have:=f.plane
 have:=f.phi
 have:=f.a
 omega
private theorem row19 (f:Frame x) :
 (-2)*x.t+(x.e+((-1)*x.c))<=-5:=by
 have:=f.comp
 have:=f.c
 have:=f.phi
 omega
private theorem row21 (f:Frame x) :
 (-1)*x.n1<=0:=by
 have:=f.n1
 omega
private theorem row22 (f:Frame x) :
 ((x.e+((-2)*x.c+((-2)*x.o))<=-2)\/((-1)*x.t+(x.e+((-1)*x.o))<=-4)):=by
 have:=f.comp
 omega
private theorem row23 (f:Frame x) :
 (((-1)*x.k+(x.e)<=0)\/((-2)*x.a+(x.e+((-4)*x.r))<=0)):=by
 have:=f.pol
 omega
private theorem row24 (f:Frame x) :
 ((2*x.a+((-1)*x.e+(4*x.r))<=0)\/(2*x.a+((-1)*x.k+(4*x.r))<=0)):=by
 have:=f.rev
 omega
private theorem row28 (f:Frame x) :
 (-1)*x.a+((-1)*x.h+(2*x.j+(4*x.firstMax)))<=0:=by
 have:=f.firstCap
 omega
private theorem row29 (f:Frame x) :
 x.d+((-1)*x.fo)<=0:=by
 have:=f.den
 omega
private theorem row35 (f:Frame x) :
 (-1)*x.E+(x.x20)<=0:=by
 have:=f.thin
 omega
private theorem row47 (f:Frame x) :
 (-1)*x.o+(x.j+(2*x.y))<=0:=by
 have:=f.first
 omega
private theorem row48 (f:Frame x) :
 (-3)*x.p+(4*x.v+((-1)*x.k+((-1)*x.r)))<=-524288:=by
 have:=f.base
 omega
private theorem row54 (f:Frame x) :
 (-1)*x.E<=0:=by
 have:=f.E
 omega
private theorem row55 (f:Frame x) :
 (-1)*x.z<=0:=by
 have:=f.z
 omega
private theorem row59 (f:Frame x) :
 (-1)*x.t+(x.h)<=-2:=by
 have:=f.h
 omega
private theorem row60 (f:Frame x) :
 4*x.c+((-1)*x.b)<=4:=by
 have:=f.quartic
 omega
private theorem row61 (f:Frame x) :
 (((-1)*x.t+(x.a+(x.b))<=-4/\x.t+((-1)*x.a+((-1)*x.b))<=4)\/((-4)*x.c+(x.b)<=-4/\4*x.c+((-1)*x.b)<=4)\/(x.a+((-1)*x.h+((-2)*x.c+(x.b)))<=-2/\(-1)*x.a+(x.h+(2*x.c+((-1)*x.b)))<=2)):=by
 have:=f.quartic
 omega
private theorem row71 (f:Frame x) :
 (-1)*x.x20<=0:=by
 have:=f.thin
 omega
private theorem row78 (f:Frame x) :
 (-1)*x.vc+(x.costV)<=0:=by
 have:=f.cost
 omega
private theorem row113 (f:Frame x) :
 (((-1)*x.t+(2*x.a+(2*x.r+((-2)*x.j+((-2)*x.y+(2*x.fo)))))<=-2)\/((-2)*x.t+(2*x.a+(x.c+(2*x.o+(4*x.r+((-4)*x.j+((-4)*x.y+(4*x.fo)))))))<=-7)):=by
 have:=f.plane
 omega
private theorem row118 (f:Frame x) :
 (((-1)*x.t+(x.e+((-1)*x.o))<=-4)\/(x.e+((-2)*x.c+((-2)*x.o))<=-2)):=by
 have:=f.comp
 omega
private theorem row128 (f:Frame x) :
 x.z+((-1)*x.a)<=0:=by
 have:=f.za
 omega
private theorem row132 (f:Frame x) :
 (-1)*x.t+(x.z)<=0:=by
 have:=f.za
 have:=f.a
 omega
private theorem row133 (f:Frame x) :
 (-1)*x.a+(x.h+(2*x.c+((-1)*x.b)))<=2:=by
 have:=f.quartic
 omega
private theorem row134 (f:Frame x) :
 1000*x.t+((-1145)*x.v+(1317*x.n0+(1317*x.n1)))<=323000000:=by
 have:=f.tight
 have:=f.parts
 omega
private theorem row144 (f:Frame x) :
 ((2*x.d+((-2)*x.fo+((-1)*x.b+((-4)*x.Zz)))<=-2097152)\/((-1)*x.r+((-1)*x.u+((-1)*x.Zz))<=-524288)):=by
 have:=f.split
 omega
private theorem row160 (f:Frame x) :
 (-2)*x.t+(x.c+(2*x.o))<=-3:=by
 have:=f.phi
 omega
private theorem row192 (f:Frame x) :
 ((2*x.a+((-1)*x.k+(4*x.r))<=0)\/(2*x.a+((-1)*x.e+(4*x.r))<=0)):=by
 have:=f.rev
 omega
private theorem row193 (f:Frame x) :
 ((x.a+((-1)*x.h+((-2)*x.c+(x.b)))<=-2/\(-1)*x.a+(x.h+(2*x.c+((-1)*x.b)))<=2)\/((-4)*x.c+(x.b)<=-4/\4*x.c+((-1)*x.b)<=4)\/((-1)*x.t+(x.a+(x.b))<=-4/\x.t+((-1)*x.a+((-1)*x.b))<=4)):=by
 have:=f.quartic
 omega
private theorem row195 (f:Frame x) :
 ((x.k+((-1)*x.e)<=0)\/((-2)*x.a+(x.k+((-4)*x.r))<=0)):=by
 have:=f.det
 omega
private theorem row196 (f:Frame x) :
 3*x.v+(x.E)<=286500:=by
 have:=f.charge
 omega
private theorem row205 (f:Frame x) :
 (((-1)*x.r+((-1)*x.u+((-1)*x.Zz))<=-524288)\/(2*x.d+((-2)*x.fo+((-1)*x.b+((-4)*x.Zz)))<=-2097152)):=by
 have:=f.split
 omega
private theorem row292 (f:Frame x) :
 x.t<=427000:=by
 have:=f.wt
 omega
private theorem row14 (f:Frame x) (g:Zero x) :
 x.a+(x.h+((-3)*x.j+(2*x.d)))<=0:=by
 have:=g.factor
 omega
private theorem row15 (f:Frame x) (g:Zero x) :
 2*x.y+(x.d+((-1)*x.fo))<=0:=by
 have:=g.odd
 omega
private theorem row16 (f:Frame x) (g:Zero x) :
 (-1)*x.e+(2*x.j+(2*x.y+((-2)*x.Zz)))<=-1048576:=by
 have:=g.loss
 omega
private theorem row25 (f:Frame x) (g:Zero x) :
 (-1)*x.p+(x.z+((-1)*x.j+(x.d)))<=0:=by
 have:=g.jd
 omega
private theorem row67 (f:Frame x) (g:Zero x) :
 (-1)*x.a+((-1)*x.h+(3*x.j+((-2)*x.d)))<=0:=by
 have:=g.factor
 omega
private theorem row137 (f:Frame x) (g:Cross x) :
 (-4)*x.t+(x.c+(2*x.o+(4*x.r+((-4)*x.y+(4*x.P)))))<=-11:=by
 have:=g.first
 have:=f.phi
 have:=f.h
 omega
private theorem row139 (f:Frame x) (g:Cross x) :
 (-1)*x.a+((-1)*x.h+(x.j+(2*x.P)))<=-1:=by
 have:=g.degree
 omega
private theorem row141 (f:Frame x) (g:Cross x) :
 (-28)*x.p+(24*x.v+(x.z+(6*x.n1+((-1)*x.a+((-6)*x.k+((-4)*x.e+(4*x.o+(4*x.j+((-11)*x.d+((-3)*x.P+(2*x.Zz)))))))))))<=-4194304:=by
 have:=g.total
 omega
private theorem row142 (f:Frame x) (g:Cross x) :
 (-14)*x.p+(16*x.v+(x.z+((-1)*x.a+((-4)*x.k+((-1)*x.e+(x.o+(x.j+((-3)*x.d+((-1)*x.P+(4*x.Zz))))))))))<=-1048576:=by
 have:=g.small
 omega
private theorem row204 (f:Frame x) (g:Cross x) :
 (((-1)*x.t+(2*x.r+((-2)*x.y+(2*x.P)))<=-4)\/((-2)*x.t+((-2)*x.h+(x.c+(2*x.o+(4*x.r+((-4)*x.y+(4*x.P))))))<=-7)):=by
 have:=g.first
 omega
def thin (s:Site):ℤ:=if s.E=1/\(s.a≠1\/s.h≠0) then 1 else 0
def exterior (s:Site):ℤ:=if s.e=0/\s.a=1/\s.h>0 then 1 else 0
structure Roots (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 loc : ∀ i ∈ A,Locator (v i)
 thinCount:(∑ i ∈ A,thin (v i))<=x.x20
 simple:(∑ i ∈ A,exterior (v i))=x.x25
 bound:x.x25<=x.degreeGate
 degree:x.degreeGate<=x.t
private theorem rootRows {c:Tag} {s:Site} (t:Place c s) (l:Locator s) :
 2*(s.H+s.E)<=s.a+s.a%2/\
 s.E+exterior s<=s.a%2+thin s/\
 3*(s.a%2)+4*s.j<=3*s.a+2*s.h+2*(s.H+s.i+thin s+exterior s):=by
 obtain ⟨p,h,_⟩:=t.cell
 have b:=h.data
 have:=b.factor
 have:=b.source
 have:=b.site
 have:=b.leading
 have:=b.middle
 have:=h.h0
 obtain ⟨_,_,_,_,_⟩:=l
 refine ⟨?_,?_,?_⟩
 ·omega
 ·unfold exterior thin;split_ifs <;> omega
 ·unfold exterior thin;split_ifs <;> omega
structure CountRows (x : Point) : Prop where
 simple:0<=x.x25
 bound:x.x25<=x.degreeGate
 degree:x.degreeGate<=x.t
 pairs:2*(x.v+x.E)<=x.a+x.z
 overlap:x.E+x.x25<=x.z+x.x20
 odd:3*x.z+4*x.j<=3*x.a+2*x.h+2*(x.v+x.p+x.x20+x.x25)
theorem countRows {c:Tag} (o:Orders c A v x) (t:Roots A v x):CountRows x:=by
 have b (i : ι) (hi:i ∈ A):=rootRows (o.atSite i hi) (t.loc i hi)
 have h:=Finset.sum_le_sum (s:=A) fun i hi => (b i hi).1
 have j:=Finset.sum_le_sum (s:=A) fun i hi => (b i hi).2.1
 have k:=Finset.sum_le_sum (s:=A) fun i hi => (b i hi).2.2
 simp only [Finset.sum_add_distrib,<- Finset.mul_sum,o.triple,o.exc,o.leading,o.parity,
  o.first,o.middle,o.slots,t.simple] at h j k
 have l:=t.thinCount
 refine ⟨?_,t.bound,t.degree,h,by omega,by omega⟩
 rw [<- t.simple]
 exact Finset.sum_nonneg fun i _ => by unfold exterior;split <;> omega
private theorem row27 (f:Frame x) (g:CountRows x) :
 2*x.v+((-1)*x.z+((-1)*x.a+(2*x.E)))<=0:=by
 have:=g.pairs
 have:=f.parts
 omega
private theorem row36 (f:Frame x) (g:CountRows x) :
 (-1)*x.x25<=0:=by
 have:=g.simple
 have:=f.parts
 omega
private theorem row37 (f:Frame x) (g:CountRows x) :
 x.x25+((-1)*x.degreeGate)<=0:=by
 have:=g.bound
 have:=f.parts
 omega
private theorem row38 (f:Frame x) (g:CountRows x) :
 (-1)*x.z+(x.E+((-1)*x.x20+(x.x25)))<=0:=by
 have:=g.overlap
 have:=f.parts
 omega
private theorem row72 (f:Frame x) (g:CountRows x) :
 (-2)*x.v+(3*x.z+((-2)*x.n0+((-2)*x.n1+((-3)*x.a+((-2)*x.h+(4*x.j+((-2)*x.x20+((-2)*x.x25))))))))<=0:=by
 have:=g.odd
 have:=f.parts
 omega
private theorem row295 (f:Frame x) (g:CountRows x) :
 (-1)*x.t+(x.degreeGate)<=0:=by
 have:=g.degree
 have:=f.parts
 omega
/- Signed grades in local order coordinates. Move each multiple of 524288
to R−T before summing. The two remaining allowances are the spare fourth
degree and the difference between the maximum and denominator degrees. -/
def g17 (s:Site):ℤ:=(-59)*s.i+16*s.b+61*s.H+(-17)*(2*s.K)+(-5)*s.a+5*s.j+(-10)*s.d+(-2)*s.R+16*s.S+6*(s.a%2)+3*s.L
private theorem row17 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g17 (v i))<=0) :
 (-59)*x.p+(61*x.v+(6*x.z+(16*x.n1+((-5)*x.a+((-17)*x.k+((-3)*x.e+(3*x.o+((-2)*x.r+(5*x.j+((-10)*x.d+(16*x.Zz)))))))))))<=-3145728:=by
 have l:=cut
 simp only [g17,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g18 (s:Site):ℤ:=(-40)*s.i+(-108)*s.H+(-9)*(2*s.K)+(-2)*s.a+(-8)*s.j+12*s.d+12*s.S+12*(s.a%2)
private theorem row18 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g18 (v i))<=0) :
 (-40)*x.p+((-108)*x.v+(12*x.z+((-2)*x.a+((-9)*x.k+((-8)*x.j+(12*x.d+(12*x.Zz)))))))<=0:=by
 have l:=cut
 simp only [g18,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.pole
 have:=o.parity
 omega
def g20 (s:Site):ℤ:=(-60)*s.i+32*s.b+56*s.H+(-16)*(2*s.K)+(-6)*s.a+2*s.j+(-4)*s.d+(-4)*s.R+16*s.S+10*(s.a%2)+2*s.L
private theorem row20 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g20 (v i))<=0) :
 (-59)*x.p+(56*x.v+(10*x.z+((-1)*x.n0+(31*x.n1+((-6)*x.a+((-16)*x.k+((-2)*x.e+(2*x.o+((-4)*x.r+(2*x.j+((-4)*x.d+(16*x.Zz))))))))))))<=-2097152:=by
 have l:=cut
 simp only [g20,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 have:=f.parts
 omega
def g26 (s:Site):ℤ:=(-31)*s.i+33*s.H+(-9)*(2*s.K)+(-2)*s.a+s.j+(-4)*s.d+10*s.S+3*(s.a%2)+s.L
private theorem row26 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g26 (v i))<=0) :
 (-31)*x.p+(33*x.v+(3*x.z+((-2)*x.a+((-9)*x.k+((-1)*x.e+(x.o+(x.j+((-4)*x.d+(10*x.Zz)))))))))<=-1048576:=by
 have l:=cut
 simp only [g26,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g30 (s:Site):ℤ:=(-31)*s.i+17*s.b+8*s.H+(-8)*(2*s.K)+(-3)*s.a+4*s.j+(-9)*s.d+(-2)*s.R+8*s.S+5*(s.a%2)+s.L
private theorem row30 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g30 (v i))<=0) :
 (-31)*x.p+(8*x.v+(5*x.z+(17*x.n1+((-3)*x.a+((-8)*x.k+((-1)*x.e+(x.o+((-2)*x.r+(4*x.j+((-9)*x.d+(8*x.Zz)))))))))))<=-1048576:=by
 have l:=cut
 simp only [g30,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g31 (s:Site):ℤ:=(-17)*s.i+8*s.b+12*s.H+(-4)*(2*s.K)+(-1)*s.a+s.j+(-1)*s.d+(-1)*s.R+s.S+4*(s.a%2)+2*s.L
private theorem row31 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g31 (v i))<=0) :
 (-17)*x.p+(12*x.v+(4*x.z+(8*x.n1+((-1)*x.a+((-4)*x.k+((-2)*x.e+(2*x.o+((-1)*x.r+(x.j+((-1)*x.d+(x.Zz)))))))))))<=-2097152:=by
 have l:=cut
 simp only [g31,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g32 (s:Site):ℤ:=(-3)*s.i+4*s.H+(-1)*(2*s.K)+(-2)*s.d+(-1)*s.T
private theorem row32 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g32 (v i))<=0) :
 (-3)*x.p+(4*x.v+((-1)*x.k+((-1)*x.r+((-2)*x.d))))<=-524288:=by
 have l:=cut
 simp only [g32,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.second
 have:=o.sumT
 omega
def g33 (s:Site):ℤ:=(-49)*s.i+21*s.b+31*s.H+(-10)*(2*s.K)+(-3)*s.a+6*s.j+(-4)*s.d+(-2)*s.R+11*(s.a%2)+6*s.L
private theorem row33 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g33 (v i))<=0) :
 (-49)*x.p+(31*x.v+(11*x.z+(21*x.n1+((-3)*x.a+((-10)*x.k+((-6)*x.e+(6*x.o+((-2)*x.r+(6*x.j+((-4)*x.d))))))))))<=-6291456:=by
 have l:=cut
 simp only [g33,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.R
 have:=o.parity
 have:=o.sumL
 omega
def g49 (s:Site):ℤ:=(-8)*s.i+3*s.b+7*s.H+(-2)*(2*s.K)+(-1)*s.a+s.j+(-2)*s.d+(-1)*s.aa+(-1)*s.bb+s.S+2*(s.a%2)+s.L
private theorem row49 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g49 (v i))<=3+(x.u-(x.fo-x.d)/2)) :
 (-8)*x.p+(7*x.v+(2*x.z+(3*x.n1+((-1)*x.a+((-2)*x.k+((-1)*x.e+(x.o+(x.j+((-1)*x.y+((-1)*x.u+((-2)*x.d+(x.Zz))))))))))))<=-1048573:=by
 have l:=cut
 simp only [g49,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.sumbb
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g50 (s:Site):ℤ:=(-12)*s.i+5*s.b+3*s.H+(-2)*(2*s.K)+s.a+(-2)*s.j+(-2)*s.d+(-4)*s.aa+(-3)*s.bb+2*s.R+2*s.S+s.L
private theorem row50 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g50 (v i))<=9+3*(x.u-(x.fo-x.d)/2)) :
 (-12)*x.p+(3*x.v+(5*x.n1+(x.a+((-2)*x.k+((-1)*x.e+(x.o+(2*x.r+((-2)*x.j+((-4)*x.y+((-3)*x.u+((-2)*x.d+(2*x.Zz))))))))))))<=-1048567:=by
 have l:=cut
 simp only [g50,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.sumbb
 have:=o.R
 have:=o.pole
 have:=o.sumL
 omega
def g51 (s:Site):ℤ:=(-7)*s.i+3*s.b+8*s.H+(-2)*(2*s.K)+(-1)*s.a+s.j+(-2)*s.d+(-1)*s.aa+(-1)*s.bb+s.S+(s.a%2)+s.L
private theorem row51 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g51 (v i))<=3+(x.u-(x.fo-x.d)/2)) :
 (-7)*x.p+(8*x.v+(x.z+(3*x.n1+((-1)*x.a+((-2)*x.k+((-1)*x.e+(x.o+(x.j+((-1)*x.y+((-1)*x.u+((-2)*x.d+(x.Zz))))))))))))<=-1048573:=by
 have l:=cut
 simp only [g51,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.sumbb
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g56 (s:Site):ℤ:=(-10)*s.i+2*s.b+12*s.H+(-3)*(2*s.K)+(-1)*s.a+3*s.j+(-6)*s.d+(-2)*s.aa+2*s.S+(-1)*(s.a%2)+s.L
private theorem row56 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g56 (v i))<=0) :
 (-10)*x.p+(12*x.v+((-1)*x.z+(2*x.n1+((-1)*x.a+((-3)*x.k+((-1)*x.e+(x.o+(3*x.j+((-2)*x.y+((-6)*x.d+(2*x.Zz)))))))))))<=-1048576:=by
 have l:=cut
 simp only [g56,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g57 (s:Site):ℤ:=(-10)*s.i+2*s.b+8*s.H+(-2)*(2*s.K)+(-1)*s.a+(s.a%2)+2*s.L
private theorem row57 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g57 (v i))<=0) :
 (-10)*x.p+(8*x.v+(x.z+(2*x.n1+((-1)*x.a+((-2)*x.k+((-2)*x.e+(2*x.o)))))))<=-2097152:=by
 have l:=cut
 simp only [g57,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.parity
 have:=o.sumL
 omega
def g58 (s:Site):ℤ:=(-12)*s.i+12*s.H+(-3)*(2*s.K)+(-4)*s.a+6*s.j+(-12)*s.d+6*(s.a%2)+2*s.L
private theorem row58 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g58 (v i))<=0) :
 (-12)*x.p+(12*x.v+(6*x.z+((-4)*x.a+((-3)*x.k+((-2)*x.e+(2*x.o+(6*x.j+((-12)*x.d))))))))<=-2097152:=by
 have l:=cut
 simp only [g58,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.parity
 have:=o.sumL
 omega
def g68 (s:Site):ℤ:=(-172)*s.i+216*s.H+(-54)*(2*s.K)+(-18)*s.a+6*s.j+(-12)*s.d+(-56)*s.T+12*s.S+10*(s.a%2)+2*s.L
private theorem row68 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g68 (v i))<=7*(x.b-4*x.r)) :
 (-172)*x.p+(216*x.v+(10*x.z+((-18)*x.a+((-54)*x.k+((-2)*x.e+(2*x.o+((-28)*x.r+(6*x.j+((-12)*x.d+((-7)*x.b+(12*x.Zz)))))))))))<=-31457280:=by
 have l:=cut
 simp only [g68,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g69 (s:Site):ℤ:=(-48)*s.i+48*s.H+(-16)*(2*s.K)+(-12)*s.j+16*s.d+(-8)*s.bb+8*s.R+(-16)*s.T+4*s.L
private theorem row69 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g69 (v i))<=3*(x.b-4*x.r)+8*(x.u-(x.fo-x.d)/2)) :
 (-48)*x.p+(48*x.v+((-16)*x.k+((-4)*x.e+(4*x.r+((-8)*x.j+(8*x.y+((-8)*x.u+(16*x.d+((-3)*x.b)))))))))<=-12582912:=by
 have l:=cut
 simp only [g69,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.first
 have:=o.second
 have:=o.sumbb
 have:=o.R
 have:=o.sumT
 have:=o.sumL
 have:=f.first
 omega
def g70 (s:Site):ℤ:=(-64)*s.i+16*s.b+40*s.H+(-16)*(2*s.K)+(-8)*s.a+4*s.j+(-16)*s.d+(-8)*s.bb+8*s.R+(-16)*s.T+8*(s.a%2)+4*s.L
private theorem row70 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g70 (v i))<=3*(x.b-4*x.r)+8*(x.u-(x.fo-x.d)/2)) :
 (-64)*x.p+(40*x.v+(8*x.z+(16*x.n1+((-8)*x.a+((-16)*x.k+((-4)*x.e+(4*x.r+(8*x.j+(8*x.y+((-8)*x.u+((-16)*x.d+((-3)*x.b))))))))))))<=-12582912:=by
 have l:=cut
 simp only [g70,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.sumbb
 have:=o.R
 have:=o.sumT
 have:=o.parity
 have:=o.sumL
 have:=f.first
 omega
def g75 (s:Site):ℤ:=(-28)*s.i+32*s.H+(-8)*(2*s.K)+(-4)*s.a+(-4)*s.d+(-4)*s.aa+(-8)*s.T+4*s.S+4*(s.a%2)
private theorem row75 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g75 (v i))<=(x.b-4*x.r)) :
 (-28)*x.p+(32*x.v+(4*x.z+((-4)*x.a+((-8)*x.k+((-4)*x.r+((-4)*x.y+((-4)*x.d+((-1)*x.b+(4*x.Zz)))))))))<=-4194304:=by
 have l:=cut
 simp only [g75,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.second
 have:=o.den
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 omega
def g76 (s:Site):ℤ:=(-24)*s.i+32*s.H+(-8)*(2*s.K)+(-4)*s.a+(-8)*s.T+4*s.S
private theorem row76 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g76 (v i))<=(x.b-4*x.r)) :
 (-24)*x.p+(32*x.v+((-4)*x.a+((-8)*x.k+((-4)*x.r+((-1)*x.b+(4*x.Zz))))))<=-4194304:=by
 have l:=cut
 simp only [g76,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.sumT
 have:=o.pole
 omega
def g79 (s:Site):ℤ:=(-24)*s.i+12*s.b+44*s.H+(-14)*(2*s.K)+(-10)*s.a+11*s.j+(-8)*s.d+(-12)*s.S+(-24)*(s.a%2)+(-12)*s.v+9*s.L
private theorem row79 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g79 (v i))<=0) :
 (-24)*x.p+(44*x.v+((-24)*x.z+(12*x.n1+((-10)*x.a+((-14)*x.k+((-9)*x.e+(9*x.o+(11*x.j+((-8)*x.d+((-12)*x.Zz+((-12)*x.costV)))))))))))<=-9437184:=by
 have l:=cut
 simp only [g79,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.pole
 have:=o.parity
 have:=o.V
 have:=o.sumL
 omega
def g82 (s:Site):ℤ:=(-40)*s.i+3*s.b+48*s.H+(-12)*(2*s.K)+(-4)*s.a+s.j+(-8)*s.T+6*s.S+(s.a%2)+s.L
private theorem row82 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g82 (v i))<=(x.b-4*x.r)) :
 (-40)*x.p+(48*x.v+(x.z+(3*x.n1+((-4)*x.a+((-12)*x.k+((-1)*x.e+(x.o+((-4)*x.r+(x.j+((-1)*x.b+(6*x.Zz)))))))))))<=-5242880:=by
 have l:=cut
 simp only [g82,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g83 (s:Site):ℤ:=(-92)*s.i+26*s.b+48*s.H+(-22)*(2*s.K)+(-12)*s.a+(-2)*s.j+(-40)*s.T+(-6)*s.S
private theorem row83 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g83 (v i))<=5*(x.b-4*x.r)) :
 (-92)*x.p+(48*x.v+(26*x.n1+((-12)*x.a+((-22)*x.k+((-20)*x.r+((-2)*x.j+((-5)*x.b+((-6)*x.Zz))))))))<=-20971520:=by
 have l:=cut
 simp only [g83,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.sumT
 have:=o.pole
 omega
def g85 (s:Site):ℤ:=(-28)*s.i+32*s.H+(-8)*(2*s.K)+(-4)*s.a+(-8)*s.T+4*s.S+4*(s.a%2)
private theorem row85 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g85 (v i))<=(x.b-4*x.r)) :
 (-28)*x.p+(32*x.v+(4*x.z+((-4)*x.a+((-8)*x.k+((-4)*x.r+((-1)*x.b+(4*x.Zz)))))))<=-4194304:=by
 have l:=cut
 simp only [g85,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 omega
def g90 (s:Site):ℤ:=(-22)*s.i+2*s.b+24*s.H+(-6)*(2*s.K)+(-4)*s.a+(-2)*s.d+(-8)*s.T+4*(s.a%2)
private theorem row90 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g90 (v i))<=(x.b-4*x.r)) :
 (-22)*x.p+(24*x.v+(4*x.z+(2*x.n1+((-4)*x.a+((-6)*x.k+((-4)*x.r+((-2)*x.d+((-1)*x.b))))))))<=-4194304:=by
 have l:=cut
 simp only [g90,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.second
 have:=o.sumT
 have:=o.parity
 omega
def g91 (s:Site):ℤ:=(-28)*s.i+4*s.b+18*s.H+(-8)*(2*s.K)+(-2)*s.a+(-2)*s.j+2*s.d+4*s.R+(-8)*s.T+2*(s.a%2)+2*s.L
private theorem row91 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g91 (v i))<=(x.b-4*x.r)) :
 (-28)*x.p+(18*x.v+(2*x.z+(4*x.n1+((-2)*x.a+((-8)*x.k+((-2)*x.e+(2*x.o+((-2)*x.j+(2*x.d+((-1)*x.b))))))))))<=-6291456:=by
 have l:=cut
 simp only [g91,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.R
 have:=o.sumT
 have:=o.parity
 have:=o.sumL
 omega
def g92 (s:Site):ℤ:=(-96)*s.i+16*s.b+96*s.H+(-24)*(2*s.K)+(-8)*s.a+(-12)*s.j+8*s.d+(-36)*s.T+4*(s.a%2)
private theorem row92 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g92 (v i))<=3*(x.b-4*x.r)) :
 (-96)*x.p+(96*x.v+(4*x.z+(16*x.n1+((-8)*x.a+((-24)*x.k+((-24)*x.r+((-12)*x.j+(8*x.d+((-3)*x.b)))))))))<=-18874368:=by
 have l:=cut
 simp only [g92,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.sumT
 have:=o.parity
 omega
def g94 (s:Site):ℤ:=(-20)*s.i+2*s.b+24*s.H+(-6)*(2*s.K)+(-3)*s.a+(-8)*s.T+(s.a%2)
private theorem row94 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g94 (v i))<=(x.b-4*x.r)) :
 (-20)*x.p+(24*x.v+(x.z+(2*x.n1+((-3)*x.a+((-6)*x.k+((-4)*x.r+((-1)*x.b)))))))<=-4194304:=by
 have l:=cut
 simp only [g94,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.sumT
 have:=o.parity
 omega
def g95 (s:Site):ℤ:=(-14)*s.i+2*s.b+9*s.H+(-4)*(2*s.K)+(-1)*s.a+(-2)*s.j+s.d+(-2)*s.aa+2*s.R+(-6)*s.T+(s.a%2)
private theorem row95 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g95 (v i))<=(x.b-4*x.r)) :
 (-14)*x.p+(9*x.v+(x.z+(2*x.n1+((-1)*x.a+((-4)*x.k+((-1)*x.o+((-1)*x.j+(x.d+((-1)*x.b)))))))))<=-3145728:=by
 have l:=cut
 simp only [g95,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.R
 have:=o.sumT
 have:=o.parity
 have:=f.first
 omega
def g97 (s:Site):ℤ:=(-20)*s.i+s.b+21*s.H+(-6)*(2*s.K)+(-2)*s.a+(-8)*s.T+(s.a%2)
private theorem row97 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g97 (v i))<=(x.b-4*x.r)) :
 (-20)*x.p+(21*x.v+(x.z+(x.n1+((-2)*x.a+((-6)*x.k+((-4)*x.r+((-1)*x.b)))))))<=-4194304:=by
 have l:=cut
 simp only [g97,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.sumT
 have:=o.parity
 omega
def g98 (s:Site):ℤ:=(-8)*s.i+8*s.H+(-2)*(2*s.K)+(-4)*s.j+(-4)*s.T
private theorem row98 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g98 (v i))<=(x.b-4*x.r)) :
 (-8)*x.p+(8*x.v+((-2)*x.k+((-4)*x.j+((-1)*x.b))))<=-2097152:=by
 have l:=cut
 simp only [g98,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.first
 have:=o.sumT
 omega
def g99 (s:Site):ℤ:=(-142)*s.i+2*s.b+77*s.H+(-28)*(2*s.K)+(-14)*s.a+(-56)*s.j+70*s.d+(-14)*s.aa+(-56)*s.T+42*(s.a%2)
private theorem row99 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g99 (v i))<=14*(x.b-4*x.r)) :
 (-142)*x.p+(77*x.v+(42*x.z+(2*x.n1+((-14)*x.a+((-28)*x.k+((-56)*x.j+((-14)*x.y+(70*x.d+((-14)*x.b)))))))))<=-29360128:=by
 have l:=cut
 simp only [g99,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.sumT
 have:=o.parity
 omega
def g100 (s:Site):ℤ:=(-2)*s.i+2*s.H+(-1)*(2*s.K)+2*s.aa+s.R+(-1)*s.T
private theorem row100 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g100 (v i))<=0) :
 (-2)*x.p+(2*x.v+((-1)*x.k+(x.o+((-1)*x.j))))<=-524288:=by
 have l:=cut
 simp only [g100,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.den
 have:=o.R
 have:=o.sumT
 have:=f.first
 omega
def g101 (s:Site):ℤ:=(-8)*s.i+8*s.H+(-2)*(2*s.K)+(-4)*s.j+2*s.d+(-2)*s.aa+(-4)*s.T
private theorem row101 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g101 (v i))<=(x.b-4*x.r)) :
 (-8)*x.p+(8*x.v+((-2)*x.k+((-4)*x.j+((-2)*x.y+(2*x.d+((-1)*x.b))))))<=-2097152:=by
 have l:=cut
 simp only [g101,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.sumT
 omega
def g104 (s:Site):ℤ:=(-51)*s.i+15*s.b+42*s.H+(-11)*(2*s.K)+(-3)*s.a+(-1)*s.j+(-2)*s.d+s.T+2*(s.a%2)+(-8)*s.v
private theorem row104 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g104 (v i))<=0) :
 (-51)*x.p+(42*x.v+(2*x.z+(15*x.n1+((-3)*x.a+((-11)*x.k+(x.r+((-1)*x.j+((-2)*x.d+((-8)*x.costV)))))))))<=524288:=by
 have l:=cut
 simp only [g104,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.sumT
 have:=o.parity
 have:=o.V
 omega
def g105 (s:Site):ℤ:=(-3)*s.i+4*s.H+(-1)*(2*s.K)+(-1)*s.a+(-2)*s.j+4*s.d+2*s.T+(-2)*s.v
private theorem row105 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g105 (v i))<=0) :
 (-3)*x.p+(4*x.v+((-1)*x.a+((-1)*x.k+(2*x.r+((-2)*x.j+(4*x.d+((-2)*x.costV)))))))<=1048576:=by
 have l:=cut
 simp only [g105,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.sumT
 have:=o.V
 omega
def g106 (s:Site):ℤ:=(-4)*s.i+4*s.H+(-1)*(2*s.K)+(-2)*s.j+s.d+(-1)*s.aa+2*s.T+(-2)*s.v
private theorem row106 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g106 (v i))<=0) :
 (-4)*x.p+(4*x.v+((-1)*x.k+(2*x.r+((-2)*x.j+((-1)*x.y+(x.d+((-2)*x.costV)))))))<=1048576:=by
 have l:=cut
 simp only [g106,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.sumT
 have:=o.V
 omega
def g107 (s:Site):ℤ:=(-74)*s.i+18*s.b+55*s.H+(-14)*(2*s.K)+(-6)*s.a+(-10)*s.j+12*s.d+10*s.T+8*s.S+12*(s.a%2)+(-12)*s.v
private theorem row107 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g107 (v i))<=0) :
 (-74)*x.p+(55*x.v+(12*x.z+(18*x.n1+((-6)*x.a+((-14)*x.k+(10*x.r+((-10)*x.j+(12*x.d+(8*x.Zz+((-12)*x.costV))))))))))<=5242880:=by
 have l:=cut
 simp only [g107,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 have:=o.V
 omega
def g108 (s:Site):ℤ:=(-142)*s.i+2*s.b+77*s.H+(-28)*(2*s.K)+(-14)*s.a+(-56)*s.j+70*s.d+(-14)*s.aa+56*s.T+42*(s.a%2)+(-56)*s.v
private theorem row108 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g108 (v i))<=0) :
 (-142)*x.p+(77*x.v+(42*x.z+(2*x.n1+((-14)*x.a+((-28)*x.k+(56*x.r+((-56)*x.j+((-14)*x.y+(70*x.d+((-56)*x.costV))))))))))<=29360128:=by
 have l:=cut
 simp only [g108,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.sumT
 have:=o.parity
 have:=o.V
 omega
def g110 (s:Site):ℤ:=(-51)*s.i+15*s.b+42*s.H+(-11)*(2*s.K)+(-3)*s.a+(-1)*s.j+(-2)*s.d+(-15)*s.T+2*(s.a%2)
private theorem row110 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g110 (v i))<=2*(x.b-4*x.r)) :
 (-51)*x.p+(42*x.v+(2*x.z+(15*x.n1+((-3)*x.a+((-11)*x.k+((-7)*x.r+((-1)*x.j+((-2)*x.d+((-2)*x.b)))))))))<=-7864320:=by
 have l:=cut
 simp only [g110,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.sumT
 have:=o.parity
 omega
def g111 (s:Site):ℤ:=(-74)*s.i+18*s.b+55*s.H+(-14)*(2*s.K)+(-6)*s.a+(-10)*s.j+12*s.d+12*s.aa+(-12)*s.bb+(-14)*s.T+8*s.S+12*(s.a%2)
private theorem row111 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g111 (v i))<=12*(x.u-(x.fo-x.d)/2)) :
 (-74)*x.p+(55*x.v+(12*x.z+(18*x.n1+((-6)*x.a+((-14)*x.k+((-14)*x.r+((-10)*x.j+(12*x.y+((-12)*x.u+(12*x.d+(8*x.Zz)))))))))))<=-7340032:=by
 have l:=cut
 simp only [g111,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.sumbb
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 omega
def g112 (s:Site):ℤ:=(-22)*s.i+6*s.b+15*s.H+(-5)*(2*s.K)+(-3)*s.a+(-13)*s.j+12*s.d+13*s.aa+(-14)*s.bb+(-15)*s.T+(-4)*s.S+(-2)*(s.a%2)
private theorem row112 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g112 (v i))<=14*(x.u-(x.fo-x.d)/2)) :
 (-22)*x.p+(15*x.v+((-2)*x.z+(6*x.n1+((-3)*x.a+((-5)*x.k+((-15)*x.r+((-13)*x.j+(13*x.y+((-14)*x.u+(12*x.d+((-4)*x.Zz)))))))))))<=-7864320:=by
 have l:=cut
 simp only [g112,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.sumbb
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 omega
def g115 (s:Site):ℤ:=(-6)*s.i+2*s.b+4*s.H+(-1)*(2*s.K)+(-1)*s.a+(-2)*s.d+(-2)*s.aa+(-2)*s.bb+2*s.S+(s.a%2)
private theorem row115 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g115 (v i))<=2*(x.u-(x.fo-x.d)/2)) :
 (-6)*x.p+(4*x.v+(x.z+(2*x.n1+((-1)*x.a+((-1)*x.k+((-2)*x.y+((-2)*x.u+((-2)*x.d+(2*x.Zz)))))))))<=0:=by
 have l:=cut
 simp only [g115,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.second
 have:=o.den
 have:=o.sumbb
 have:=o.pole
 have:=o.parity
 omega
def g116 (s:Site):ℤ:=(-13)*s.i+12*s.H+(-4)*(2*s.K)+s.a+2*s.R+3*s.L
private theorem row116 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g116 (v i))<=0) :
 (-13)*x.p+(12*x.v+(x.a+((-4)*x.k+((-3)*x.e+(3*x.o+(2*x.r))))))<=-3145728:=by
 have l:=cut
 simp only [g116,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.R
 have:=o.sumL
 omega
def g117 (s:Site):ℤ:=(-13)*s.i+12*s.H+(-3)*(2*s.K)+(-1)*s.a+(-2)*s.R+3*s.L
private theorem row117 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g117 (v i))<=1) :
 (-13)*x.p+(12*x.v+((-1)*x.a+((-3)*x.k+((-3)*x.e+(3*x.o+((-2)*x.r))))))<=-3145727:=by
 have l:=cut
 simp only [g117,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.R
 have:=o.sumL
 omega
def g119 (s:Site):ℤ:=(-6)*s.i+4*s.b+8*s.H+(-2)*(2*s.K)+(-1)*s.a+(-2)*s.T+(-3)*(s.a%2)
private theorem row119 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g119 (v i))<=0) :
 (-6)*x.p+(8*x.v+((-3)*x.z+(4*x.n1+((-1)*x.a+((-2)*x.k+((-2)*x.r))))))<=-1048576:=by
 have l:=cut
 simp only [g119,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.sumT
 have:=o.parity
 omega
def g122 (s:Site):ℤ:=(-13)*s.i+12*s.H+(-4)*(2*s.K)+s.a+(-1)*s.j+(-2)*s.bb+2*s.R+(-2)*s.T+2*s.L
private theorem row122 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g122 (v i))<=2*(x.u-(x.fo-x.d)/2)) :
 (-13)*x.p+(12*x.v+(x.a+((-4)*x.k+((-2)*x.e+(x.o+(2*x.y+((-2)*x.u)))))))<=-3145728:=by
 have l:=cut
 simp only [g122,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.sumbb
 have:=o.R
 have:=o.sumT
 have:=o.sumL
 have:=f.first
 omega
def g124 (s:Site):ℤ:=(-23)*s.i+15*s.b+10*s.H+(-3)*(2*s.K)+(-3)*s.j+(-2)*s.d+(-4)*s.aa+(-4)*s.bb+2*s.R+4*s.S+2*(s.a%2)+s.L
private theorem row124 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g124 (v i))<=4*(x.u-(x.fo-x.d)/2)) :
 (-23)*x.p+(10*x.v+(2*x.z+(15*x.n1+((-3)*x.k+((-1)*x.e+(x.o+(2*x.r+((-3)*x.j+((-4)*x.y+((-4)*x.u+((-2)*x.d+(4*x.Zz))))))))))))<=-1048576:=by
 have l:=cut
 simp only [g124,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.sumbb
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g126 (s:Site):ℤ:=(-5)*s.i+4*s.H+(-1)*(2*s.K)+(-1)*s.j+(-2)*s.aa+s.R+2*(s.a%2)+(-1)*s.v+s.L
private theorem row126 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g126 (v i))<=0) :
 (-5)*x.p+(4*x.v+(2*x.z+((-1)*x.k+((-1)*x.e+(x.o+(x.r+((-1)*x.j+((-2)*x.y+((-1)*x.costV)))))))))<=-1048576:=by
 have l:=cut
 simp only [g126,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.first
 have:=o.den
 have:=o.R
 have:=o.parity
 have:=o.V
 have:=o.sumL
 omega
def g129 (s:Site):ℤ:=(-5)*s.i+s.b+4*s.H+(-1)*(2*s.K)+(-1)*s.d+(-1)*s.aa+s.L
private theorem row129 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g129 (v i))<=0) :
 (-5)*x.p+(4*x.v+(x.n1+((-1)*x.k+((-1)*x.e+(x.o+((-1)*x.y+((-1)*x.d)))))))<=-1048576:=by
 have l:=cut
 simp only [g129,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.second
 have:=o.den
 have:=o.sumL
 omega
def g130 (s:Site):ℤ:=(-5)*s.i+4*s.H+(-1)*(2*s.K)+(-1)*s.j+2*s.d+(s.a%2)+s.L
private theorem row130 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g130 (v i))<=0) :
 (-5)*x.p+(4*x.v+(x.z+((-1)*x.k+((-1)*x.e+(x.o+((-1)*x.j+(2*x.d)))))))<=-1048576:=by
 have l:=cut
 simp only [g130,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.first
 have:=o.second
 have:=o.parity
 have:=o.sumL
 omega
def g131 (s:Site):ℤ:=(-5)*s.i+s.b+4*s.H+(-1)*(2*s.K)+s.L
private theorem row131 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g131 (v i))<=0) :
 (-5)*x.p+(4*x.v+(x.n1+((-1)*x.k+((-1)*x.e+(x.o)))))<=-1048576:=by
 have l:=cut
 simp only [g131,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.sumL
 omega
def g138 (s:Site):ℤ:=(-16)*s.i+16*s.H+(-4)*(2*s.K)+(-4)*s.d+(-4)*(s.d+2*s.C)+(-8)*s.T
private theorem row138 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g138 (v i))<=(x.b-4*x.r)) :
 (-16)*x.p+(16*x.v+((-4)*x.k+((-4)*x.r+((-4)*x.d+((-4)*x.P+((-1)*x.b))))))<=-4194304:=by
 have l:=cut
 simp only [g138,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.triple
 have:=o.second
 have:=o.sumT
 omega
def g143 (s:Site):ℤ:=(-24)*s.i+2*s.b+9*s.H+(-5)*(2*s.K)+(-6)*s.a+s.j+(-13)*s.d+(-4)*s.aa+(-46)*s.bb+(-7)*(s.d+2*s.C)+4*s.R+6*s.S+5*(s.a%2)+6*s.L
private theorem row143 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g143 (v i))<=46*(x.u-(x.fo-x.d)/2)) :
 (-24)*x.p+(9*x.v+(5*x.z+(2*x.n1+((-6)*x.a+((-5)*x.k+((-6)*x.e+(6*x.o+(4*x.r+(x.j+((-4)*x.y+((-46)*x.u+((-13)*x.d+((-7)*x.P+(6*x.Zz))))))))))))))<=-6291456:=by
 have l:=cut
 simp only [g143,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.sumbb
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g146 (s:Site):ℤ:=(-70)*s.i+13*s.b+51*s.H+(-21)*(2*s.K)+(-8)*s.a+(-5)*s.j+(-10)*(s.d+2*s.C)+12*s.R+22*s.S+8*(s.a%2)+(-13)*s.w+8*s.L
private theorem row146 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g146 (v i))<=0) :
 (-70)*x.p+(51*x.v+(8*x.z+(13*x.n1+((-8)*x.a+((-21)*x.k+((-8)*x.e+(8*x.o+(12*x.r+((-5)*x.j+((-10)*x.P+(22*x.Zz+((-13)*x.limit))))))))))))<=-8388608:=by
 have l:=cut
 simp only [g146,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.W
 have:=o.sumL
 omega
def g150 (s:Site):ℤ:=(-49)*s.i+50*s.H+(-14)*(2*s.K)+(-7)*s.a+(-3)*s.j+(-6)*s.d+(-12)*(s.d+2*s.C)+8*s.R+19*s.S+7*(s.a%2)+5*s.L
private theorem row150 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g150 (v i))<=0) :
 (-49)*x.p+(50*x.v+(7*x.z+((-7)*x.a+((-14)*x.k+((-5)*x.e+(5*x.o+(8*x.r+((-3)*x.j+((-6)*x.d+((-12)*x.P+(19*x.Zz)))))))))))<=-5242880:=by
 have l:=cut
 simp only [g150,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g151 (s:Site):ℤ:=(-18)*s.i+20*s.H+(-5)*(2*s.K)+(-1)*s.a+s.j+(-4)*s.d+(-2)*(s.d+2*s.C)+6*s.S+(s.a%2)+s.L
private theorem row151 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g151 (v i))<=0) :
 (-18)*x.p+(20*x.v+(x.z+((-1)*x.a+((-5)*x.k+((-1)*x.e+(x.o+(x.j+((-4)*x.d+((-2)*x.P+(6*x.Zz))))))))))<=-1048576:=by
 have l:=cut
 simp only [g151,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g152 (s:Site):ℤ:=(-12)*s.i+10*s.H+(-3)*(2*s.K)+(-1)*s.j+(-1)*s.d+(-3)*(s.d+2*s.C)+2*s.R+(-2)*s.T+2*s.S+s.L
private theorem row152 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g152 (v i))<=0) :
 (-12)*x.p+(10*x.v+((-3)*x.k+((-1)*x.e+(x.o+((-1)*x.j+((-1)*x.d+((-3)*x.P+(2*x.Zz))))))))<=-2097152:=by
 have l:=cut
 simp only [g152,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.triple
 have:=o.first
 have:=o.second
 have:=o.R
 have:=o.sumT
 have:=o.pole
 have:=o.sumL
 omega
def g155 (s:Site):ℤ:=(-12)*s.i+4*s.H+(-1)*(2*s.K)+(-2)*s.a+2*s.j+(-11)*s.d+(-48)*s.bb+(-6)*(s.d+2*s.C)+s.R+(-3)*s.T+2*(s.a%2)+4*s.L
private theorem row155 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g155 (v i))<=24*(x.u-(x.fo-x.d)/2)) :
 (-12)*x.p+(4*x.v+(2*x.z+((-2)*x.a+((-1)*x.k+((-4)*x.e+(4*x.o+((-2)*x.r+(2*x.j+((-24)*x.u+(x.d+((-6)*x.P+((-12)*x.fo))))))))))))<=-5767168:=by
 have l:=cut
 simp only [g155,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.sumbb
 have:=o.R
 have:=o.sumT
 have:=o.parity
 have:=o.sumL
 omega
def g158 (s:Site):ℤ:=(-152)*s.i+21*s.b+152*s.H+(-38)*(2*s.K)+(-19)*s.a+(-38)*s.d+(-38)*(s.d+2*s.C)+(-1)*s.R+75*s.S+19*(s.a%2)
private theorem row158 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g158 (v i))<=0) :
 (-152)*x.p+(152*x.v+(19*x.z+(21*x.n1+((-19)*x.a+((-38)*x.k+((-1)*x.r+((-38)*x.d+((-38)*x.P+(75*x.Zz)))))))))<=0:=by
 have l:=cut
 simp only [g158,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.second
 have:=o.R
 have:=o.pole
 have:=o.parity
 omega
def g159 (s:Site):ℤ:=(-53)*s.i+54*s.H+(-15)*(2*s.K)+(-7)*s.a+(-3)*s.j+(-7)*s.d+(-13)*(s.d+2*s.C)+8*s.R+21*s.S+7*(s.a%2)+5*s.L
private theorem row159 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g159 (v i))<=0) :
 (-53)*x.p+(54*x.v+(7*x.z+((-7)*x.a+((-15)*x.k+((-5)*x.e+(5*x.o+(8*x.r+((-3)*x.j+((-7)*x.d+((-13)*x.P+(21*x.Zz)))))))))))<=-5242880:=by
 have l:=cut
 simp only [g159,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g161 (s:Site):ℤ:=(-46)*s.i+2*s.b+(-18)*s.a+(-56)*s.d+(-76)*s.bb+(-48)*(s.d+2*s.C)+(-2)*s.R+42*s.S+18*(s.a%2)
private theorem row161 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g161 (v i))<=38*(x.u-(x.fo-x.d)/2)) :
 (-46)*x.p+(18*x.z+(2*x.n1+((-18)*x.a+((-2)*x.r+((-38)*x.u+((-37)*x.d+((-48)*x.P+((-19)*x.fo+(42*x.Zz)))))))))<=0:=by
 have l:=cut
 simp only [g161,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.leading
 have:=o.second
 have:=o.sumbb
 have:=o.R
 have:=o.pole
 have:=o.parity
 omega
def g162 (s:Site):ℤ:=(-25)*s.i+s.b+28*s.H+(-7)*(2*s.K)+(-1)*s.a+(-3)*s.d+(-3)*(s.d+2*s.C)+2*s.R+6*s.S+(s.a%2)+(-2)*s.w+3*s.L
private theorem row162 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g162 (v i))<=0) :
 (-25)*x.p+(28*x.v+(x.z+(x.n1+((-1)*x.a+((-7)*x.k+((-3)*x.e+(3*x.o+(2*x.r+((-3)*x.d+((-3)*x.P+(6*x.Zz+((-2)*x.limit))))))))))))<=-3145728:=by
 have l:=cut
 simp only [g162,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.second
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.W
 have:=o.sumL
 omega
def g163 (s:Site):ℤ:=(-168)*s.i+34*s.b+152*s.H+(-38)*(2*s.K)+(-16)*s.a+(-2)*s.j+(-26)*s.d+(-30)*(s.d+2*s.C)+6*s.R+(-8)*s.T+50*s.S+16*(s.a%2)+6*s.L
private theorem row163 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g163 (v i))<=(x.b-4*x.r)) :
 (-168)*x.p+(152*x.v+(16*x.z+(34*x.n1+((-16)*x.a+((-38)*x.k+((-6)*x.e+(6*x.o+(2*x.r+((-2)*x.j+((-26)*x.d+((-30)*x.P+((-1)*x.b+(50*x.Zz)))))))))))))<=-10485760:=by
 have l:=cut
 simp only [g163,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.R
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g164 (s:Site):ℤ:=(-9)*s.i+6*s.H+(-2)*(2*s.K)+(-1)*s.j+(-1)*s.d+(-3)*(s.d+2*s.C)+2*s.R+(-1)*s.T+2*s.S+(-1)*s.E+s.L
private theorem row164 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g164 (v i))<=0) :
 (-9)*x.p+(6*x.v+((-2)*x.k+((-1)*x.e+(x.o+(x.r+((-1)*x.j+((-1)*x.d+((-3)*x.P+(2*x.Zz+((-1)*x.E))))))))))<=-1572864:=by
 have l:=cut
 simp only [g164,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.triple
 have:=o.first
 have:=o.second
 have:=o.R
 have:=o.sumT
 have:=o.pole
 have:=o.exc
 have:=o.sumL
 omega
def g165 (s:Site):ℤ:=(-19)*s.i+18*s.H+(-5)*(2*s.K)+(-1)*s.a+(-1)*s.j+(-2)*s.d+(-4)*(s.d+2*s.C)+2*s.R+(-3)*s.T+4*s.S+(s.a%2)+s.L
private theorem row165 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g165 (v i))<=0) :
 (-19)*x.p+(18*x.v+(x.z+((-1)*x.a+((-5)*x.k+((-1)*x.e+(x.o+((-1)*x.r+((-1)*x.j+((-2)*x.d+((-4)*x.P+(4*x.Zz)))))))))))<=-2621440:=by
 have l:=cut
 simp only [g165,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.R
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g166 (s:Site):ℤ:=(-220)*s.i+240*s.H+(-60)*(2*s.K)+(-28)*s.a+4*s.j+(-56)*s.d+(-48)*(s.d+2*s.C)+16*s.R+(-8)*s.T+68*s.S+28*(s.a%2)+(-16)*s.w+20*s.L
private theorem row166 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g166 (v i))<=(x.b-4*x.r)) :
 (-220)*x.p+(240*x.v+(28*x.z+((-28)*x.a+((-60)*x.k+((-20)*x.e+(20*x.o+(12*x.r+(4*x.j+((-56)*x.d+((-48)*x.P+((-1)*x.b+(68*x.Zz+((-16)*x.limit)))))))))))))<=-25165824:=by
 have l:=cut
 simp only [g166,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.R
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 have:=o.W
 have:=o.sumL
 omega
def g167 (s:Site):ℤ:=(-55)*s.i+53*s.H+(-16)*(2*s.K)+(-5)*s.a+(-1)*s.j+(-6)*s.d+(-8)*(s.d+2*s.C)+6*s.R+18*s.S+5*(s.a%2)+(-6)*s.w+5*s.L
private theorem row167 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g167 (v i))<=0) :
 (-55)*x.p+(53*x.v+(5*x.z+((-5)*x.a+((-16)*x.k+((-5)*x.e+(5*x.o+(6*x.r+((-1)*x.j+((-6)*x.d+((-8)*x.P+(18*x.Zz+((-6)*x.limit))))))))))))<=-5242880:=by
 have l:=cut
 simp only [g167,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.W
 have:=o.sumL
 omega
def g168 (s:Site):ℤ:=(-132)*s.i+36*s.b+76*s.H+(-28)*(2*s.K)+(-8)*s.a+(-16)*s.j+4*s.d+(-28)*(s.d+2*s.C)+24*s.R+(-8)*s.T+24*s.S+8*(s.a%2)+16*s.L
private theorem row168 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g168 (v i))<=(x.b-4*x.r)) :
 (-132)*x.p+(76*x.v+(8*x.z+(36*x.n1+((-8)*x.a+((-28)*x.k+((-16)*x.e+(16*x.o+(20*x.r+((-16)*x.j+(4*x.d+((-28)*x.P+((-1)*x.b+(24*x.Zz)))))))))))))<=-20971520:=by
 have l:=cut
 simp only [g168,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.R
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g169 (s:Site):ℤ:=(-28)*s.i+32*s.H+(-8)*(2*s.K)+(-4)*s.a+(-4)*s.d+(-4)*(s.d+2*s.C)+(-8)*s.T+4*s.S+4*(s.a%2)
private theorem row169 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g169 (v i))<=(x.b-4*x.r)) :
 (-28)*x.p+(32*x.v+(4*x.z+((-4)*x.a+((-8)*x.k+((-4)*x.r+((-4)*x.d+((-4)*x.P+((-1)*x.b+(4*x.Zz)))))))))<=-4194304:=by
 have l:=cut
 simp only [g169,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.second
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 omega
def g171 (s:Site):ℤ:=(-20)*s.i+6*s.b+2*s.H+(-2)*(2*s.K)+(-3)*s.a+(-1)*s.h+2*s.j+(-10)*s.d+(-4)*s.aa+(-24)*s.bb+(-2)*(s.d+2*s.C)+2*s.R+(-4)*s.T+2*(s.a%2)+2*s.L
private theorem row171 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g171 (v i))<=24*(x.u-(x.fo-x.d)/2)) :
 (-20)*x.p+(2*x.v+(2*x.z+(6*x.n1+((-3)*x.a+((-1)*x.h+((-2)*x.k+((-2)*x.e+(2*x.o+((-2)*x.r+(2*x.j+((-4)*x.y+((-24)*x.u+((-10)*x.d+((-2)*x.P))))))))))))))<=-4194304:=by
 have l:=cut
 simp only [g171,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.middle
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.sumbb
 have:=o.R
 have:=o.sumT
 have:=o.parity
 have:=o.sumL
 omega
def g172 (s:Site):ℤ:=(-131)*s.i+15*s.b+152*s.H+(-38)*(2*s.K)+(-10)*s.a+4*s.j+(-22)*s.d+(-8)*s.aa+(-6)*(s.d+2*s.C)+s.R+44*s.S+10*(s.a%2)+(-4)*s.v+6*s.L
private theorem row172 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g172 (v i))<=0) :
 (-131)*x.p+(152*x.v+(10*x.z+(15*x.n1+((-10)*x.a+((-38)*x.k+((-6)*x.e+(6*x.o+(x.r+(4*x.j+((-8)*x.y+((-22)*x.d+((-6)*x.P+(44*x.Zz+((-4)*x.costV))))))))))))))<=-6291456:=by
 have l:=cut
 simp only [g172,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.V
 have:=o.sumL
 omega
def g173 (s:Site):ℤ:=(-234)*s.i+54*s.b+210*s.H+(-67)*(2*s.K)+(-18)*s.a+8*s.j+(-38)*s.d+(-10)*s.aa+(-12)*(s.d+2*s.C)+s.R+77*s.S+18*(s.a%2)+(-5)*s.v+11*s.L
private theorem row173 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g173 (v i))<=0) :
 (-234)*x.p+(210*x.v+(18*x.z+(54*x.n1+((-18)*x.a+((-67)*x.k+((-11)*x.e+(11*x.o+(x.r+(8*x.j+((-10)*x.y+((-38)*x.d+((-12)*x.P+(77*x.Zz+((-5)*x.costV))))))))))))))<=-11534336:=by
 have l:=cut
 simp only [g173,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.V
 have:=o.sumL
 omega
def g174 (s:Site):ℤ:=(-936)*s.i+216*s.b+840*s.H+(-268)*(2*s.K)+(-77)*s.a+(-5)*s.h+42*s.j+(-152)*s.d+(-20)*s.aa+(-48)*(s.d+2*s.C)+4*s.R+308*s.S+72*(s.a%2)+44*s.L
private theorem row174 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g174 (v i))<=0) :
 (-936)*x.p+(840*x.v+(72*x.z+(216*x.n1+((-77)*x.a+((-5)*x.h+((-268)*x.k+((-44)*x.e+(44*x.o+(4*x.r+(42*x.j+((-20)*x.y+((-152)*x.d+((-48)*x.P+(308*x.Zz))))))))))))))<=-46137344:=by
 have l:=cut
 simp only [g174,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.middle
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g175 (s:Site):ℤ:=(-15156)*s.i+1724*s.b+17412*s.H+(-4356)*(2*s.K)+(-1159)*s.a+(-83)*s.h+786*s.j+(-2472)*s.d+(-332)*s.aa+(-544)*s.bb+(-548)*(s.d+2*s.C)+284*s.R+4344*s.S+1076*(s.a%2)+1060*s.L
private theorem row175 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g175 (v i))<=544*(x.u-(x.fo-x.d)/2)) :
 (-15156)*x.p+(17412*x.v+(1076*x.z+(1724*x.n1+((-1159)*x.a+((-83)*x.h+((-4356)*x.k+((-1060)*x.e+(1060*x.o+(284*x.r+(786*x.j+((-332)*x.y+((-544)*x.u+((-2472)*x.d+((-548)*x.P+(4344*x.Zz)))))))))))))))<=-1111490560:=by
 have l:=cut
 simp only [g175,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.middle
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.sumbb
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g176 (s:Site):ℤ:=(-16)*s.i+12*s.H+(-4)*(2*s.K)+(-3)*s.a+(-1)*s.h+(-6)*s.d+(-4)*s.aa+(-8)*s.bb+(-2)*(s.d+2*s.C)+2*s.R+6*s.S+2*(s.a%2)+(-4)*s.E+2*s.L
private theorem row176 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g176 (v i))<=4*(x.u-(x.fo-x.d)/2)) :
 (-16)*x.p+(12*x.v+(2*x.z+((-3)*x.a+((-1)*x.h+((-4)*x.k+((-2)*x.e+(2*x.o+(2*x.r+((-4)*x.y+((-4)*x.u+((-4)*x.d+((-2)*x.P+((-2)*x.fo+(6*x.Zz+((-4)*x.E)))))))))))))))<=-2097152:=by
 have l:=cut
 simp only [g176,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.middle
 have:=o.second
 have:=o.den
 have:=o.sumbb
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.exc
 have:=o.sumL
 omega
def g177 (s:Site):ℤ:=(-52)*s.i+4*s.b+28*s.H+(-8)*(2*s.K)+(-7)*s.a+(-3)*s.h+6*s.j+(-36)*s.d+(-12)*s.aa+(-40)*s.bb+(-12)*(s.d+2*s.C)+8*s.R+20*s.S+4*(s.a%2)+4*s.L
private theorem row177 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g177 (v i))<=20*(x.u-(x.fo-x.d)/2)) :
 (-52)*x.p+(28*x.v+(4*x.z+(4*x.n1+((-7)*x.a+((-3)*x.h+((-8)*x.k+((-4)*x.e+(4*x.o+(8*x.r+(6*x.j+((-12)*x.y+((-20)*x.u+((-26)*x.d+((-12)*x.P+((-10)*x.fo+(20*x.Zz))))))))))))))))<=-4194304:=by
 have l:=cut
 simp only [g177,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.middle
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.sumbb
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g178 (s:Site):ℤ:=(-4)*s.i+4*s.H+(-1)*(2*s.K)+(-1)*s.a+(-1)*s.j+s.d+(-1)*(s.d+2*s.C)+2*s.S+(s.a%2)
private theorem row178 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g178 (v i))<=0) :
 (-4)*x.p+(4*x.v+(x.z+((-1)*x.a+((-1)*x.k+((-1)*x.j+(x.d+((-1)*x.P+(2*x.Zz))))))))<=0:=by
 have l:=cut
 simp only [g178,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.pole
 have:=o.parity
 omega
def g179 (s:Site):ℤ:=(-824)*s.i+100*s.b+832*s.H+(-208)*(2*s.K)+(-101)*s.a+(-1)*s.h+(-30)*s.j+(-140)*s.d+(-4)*s.aa+(-196)*(s.d+2*s.C)+(-128)*s.T+280*s.S+100*(s.a%2)
private theorem row179 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g179 (v i))<=16*(x.b-4*x.r)) :
 (-824)*x.p+(832*x.v+(100*x.z+(100*x.n1+((-101)*x.a+((-1)*x.h+((-208)*x.k+((-64)*x.r+((-30)*x.j+((-4)*x.y+((-140)*x.d+((-196)*x.P+((-16)*x.b+(280*x.Zz)))))))))))))<=-67108864:=by
 have l:=cut
 simp only [g179,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.middle
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 omega
def g180 (s:Site):ℤ:=(-32)*s.i+8*s.b+32*s.H+(-8)*(2*s.K)+(-3)*s.a+(-1)*s.h+(-2)*s.j+(-2)*s.d+(-4)*s.aa+(-2)*(s.d+2*s.C)+2*s.R+10*s.S+2*(s.a%2)+2*s.L
private theorem row180 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g180 (v i))<=0) :
 (-32)*x.p+(32*x.v+(2*x.z+(8*x.n1+((-3)*x.a+((-1)*x.h+((-8)*x.k+((-2)*x.e+(2*x.o+(2*x.r+((-2)*x.j+((-4)*x.y+((-2)*x.d+((-2)*x.P+(10*x.Zz))))))))))))))<=-2097152:=by
 have l:=cut
 simp only [g180,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.middle
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g181 (s:Site):ℤ:=(-72)*s.i+28*s.b+28*s.H+(-12)*(2*s.K)+(-5)*s.a+(-1)*s.h+(-2)*s.j+(-8)*s.d+(-4)*s.aa+(-8)*(s.d+2*s.C)+4*s.R+16*s.S+4*(s.a%2)+4*s.L
private theorem row181 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g181 (v i))<=0) :
 (-72)*x.p+(28*x.v+(4*x.z+(28*x.n1+((-5)*x.a+((-1)*x.h+((-12)*x.k+((-4)*x.e+(4*x.o+(4*x.r+((-2)*x.j+((-4)*x.y+((-8)*x.d+((-8)*x.P+(16*x.Zz))))))))))))))<=-4194304:=by
 have l:=cut
 simp only [g181,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.middle
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g182 (s:Site):ℤ:=(-40)*s.i+48*s.H+(-12)*(2*s.K)+(-4)*s.a+(-8)*s.T+8*s.S+4*(s.a%2)
private theorem row182 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g182 (v i))<=(x.b-4*x.r)) :
 (-40)*x.p+(48*x.v+(4*x.z+((-4)*x.a+((-12)*x.k+((-4)*x.r+((-1)*x.b+(8*x.Zz)))))))<=-4194304:=by
 have l:=cut
 simp only [g182,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 omega
def g183 (s:Site):ℤ:=(-568)*s.i+68*s.b+644*s.H+(-161)*(2*s.K)+(-42)*s.a+(-86)*s.d+(-68)*s.aa+(-18)*(s.d+2*s.C)+6*s.R+188*s.S+42*(s.a%2)+(-34)*s.v+26*s.L
private theorem row183 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g183 (v i))<=0) :
 (-568)*x.p+(644*x.v+(42*x.z+(68*x.n1+((-42)*x.a+((-161)*x.k+((-26)*x.e+(26*x.o+(6*x.r+((-68)*x.y+((-86)*x.d+((-18)*x.P+(188*x.Zz+((-34)*x.costV)))))))))))))<=-27262976:=by
 have l:=cut
 simp only [g183,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.second
 have:=o.den
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.V
 have:=o.sumL
 omega
def g184 (s:Site):ℤ:=(-22)*s.i+24*s.H+(-6)*(2*s.K)+(-1)*s.a+(-3)*s.d+(-3)*(s.d+2*s.C)+6*s.S+(s.a%2)+2*s.L
private theorem row184 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g184 (v i))<=0) :
 (-22)*x.p+(24*x.v+(x.z+((-1)*x.a+((-6)*x.k+((-2)*x.e+(2*x.o+((-3)*x.d+((-3)*x.P+(6*x.Zz)))))))))<=-2097152:=by
 have l:=cut
 simp only [g184,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.second
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g185 (s:Site):ℤ:=(-32)*s.i+20*s.H+(-5)*(2*s.K)+4*s.a+(-6)*s.j+(-2)*s.d+(-14)*(s.d+2*s.C)+4*s.S+2*(s.a%2)+6*s.L
private theorem row185 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g185 (v i))<=0) :
 (-32)*x.p+(20*x.v+(2*x.z+(4*x.a+((-5)*x.k+((-6)*x.e+(6*x.o+((-6)*x.j+((-2)*x.d+((-14)*x.P+(4*x.Zz))))))))))<=-6291456:=by
 have l:=cut
 simp only [g185,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g186 (s:Site):ℤ:=(-2)*s.i+4*s.H+(-1)*(2*s.K)+(-1)*s.j+2*s.d+(-1)*s.T+(-1)*(s.a%2)
private theorem row186 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g186 (v i))<=0) :
 (-2)*x.p+(4*x.v+((-1)*x.z+((-1)*x.k+((-1)*x.r+((-1)*x.j+(2*x.d))))))<=-524288:=by
 have l:=cut
 simp only [g186,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.first
 have:=o.second
 have:=o.sumT
 have:=o.parity
 omega
def g189 (s:Site):ℤ:=(-76)*s.i+8*s.b+88*s.H+(-24)*(2*s.K)+(-12)*s.a+8*s.j+(-24)*s.d+(-24)*s.T+12*s.S+(-4)*(s.a%2)
private theorem row189 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g189 (v i))<=84+3*(x.b-4*x.r)) :
 (-76)*x.p+(88*x.v+((-4)*x.z+(8*x.n1+((-12)*x.a+((-24)*x.k+((-12)*x.r+(8*x.j+((-24)*x.d+((-3)*x.b+(12*x.Zz))))))))))<=-12582828:=by
 have l:=cut
 simp only [g189,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 omega
def g190 (s:Site):ℤ:=(-28)*s.i+32*s.H+(-8)*(2*s.K)+(-4)*s.a+(-4)*s.d+(-8)*s.T+4*s.S+4*(s.a%2)
private theorem row190 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g190 (v i))<=28+(x.b-4*x.r)) :
 (-28)*x.p+(32*x.v+(4*x.z+((-4)*x.a+((-8)*x.k+((-4)*x.r+((-4)*x.d+((-1)*x.b+(4*x.Zz))))))))<=-4194276:=by
 have l:=cut
 simp only [g190,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.second
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 omega
def g191 (s:Site):ℤ:=(-6)*s.i+4*s.b+2*s.H+(-1)*(2*s.K)+(-1)*s.a+(-1)*s.R+s.S+3*(s.a%2)
private theorem row191 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g191 (v i))<=0) :
 (-6)*x.p+(2*x.v+(3*x.z+(4*x.n1+((-1)*x.a+((-1)*x.k+((-1)*x.r+(x.Zz)))))))<=0:=by
 have l:=cut
 simp only [g191,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.R
 have:=o.pole
 have:=o.parity
 omega
def g194 (s:Site):ℤ:=(-52)*s.i+16*s.b+64*s.H+(-16)*(2*s.K)+(-8)*s.a+6*s.j+(-8)*s.d+(-4)*s.aa+(-4)*s.R+(-8)*s.T+8*s.S+4*(s.a%2)+2*s.L
private theorem row194 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g194 (v i))<=28+(x.b-4*x.r)) :
 (-52)*x.p+(64*x.v+(4*x.z+(16*x.n1+((-8)*x.a+((-16)*x.k+((-2)*x.e+(2*x.o+((-8)*x.r+(6*x.j+((-4)*x.y+((-8)*x.d+((-1)*x.b+(8*x.Zz)))))))))))))<=-6291428:=by
 have l:=cut
 simp only [g194,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.R
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g203 (s:Site):ℤ:=(-4)*s.i+4*s.H+(-1)*(2*s.K)+(-1)*s.a+s.j+(-2)*s.d+(-6)*s.bb+(s.a%2)+s.L
private theorem row203 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g203 (v i))<=6*(x.u-(x.fo-x.d)/2)) :
 (-4)*x.p+(4*x.v+(x.z+((-1)*x.a+((-1)*x.k+((-1)*x.e+(x.o+(x.j+((-6)*x.u+((-2)*x.d)))))))))<=-1048576:=by
 have l:=cut
 simp only [g203,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.sumbb
 have:=o.parity
 have:=o.sumL
 omega
def g207 (s:Site):ℤ:=(-74)*s.i+8*s.b+84*s.H+(-21)*(2*s.K)+(-4)*s.a+(-11)*s.d+(-8)*s.aa+(-3)*(s.d+2*s.C)+2*s.R+24*s.S+4*(s.a%2)+(-4)*s.v+4*s.L
private theorem row207 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g207 (v i))<=0) :
 (-74)*x.p+(84*x.v+(4*x.z+(8*x.n1+((-4)*x.a+((-21)*x.k+((-4)*x.e+(4*x.o+(2*x.r+((-8)*x.y+((-11)*x.d+((-3)*x.P+(24*x.Zz+((-4)*x.costV)))))))))))))<=-4194304:=by
 have l:=cut
 simp only [g207,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.second
 have:=o.den
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.V
 have:=o.sumL
 omega
def g208 (s:Site):ℤ:=(-265)*s.i+56*s.b+296*s.H+(-74)*(2*s.K)+(-24)*s.a+(-6)*s.j+(-38)*s.d+(-50)*s.aa+3*s.R+92*s.S+24*(s.a%2)+(-25)*s.v+8*s.L
private theorem row208 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g208 (v i))<=0) :
 (-265)*x.p+(296*x.v+(24*x.z+(56*x.n1+((-24)*x.a+((-74)*x.k+((-8)*x.e+(8*x.o+(3*x.r+((-6)*x.j+((-50)*x.y+((-38)*x.d+(92*x.Zz+((-25)*x.costV)))))))))))))<=-8388608:=by
 have l:=cut
 simp only [g208,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.V
 have:=o.sumL
 omega
def g219 (s:Site):ℤ:=(-8304)*s.i+1160*s.b+9552*s.H+(-2388)*(2*s.K)+(-655)*s.a+(-19)*s.h+378*s.j+(-1228)*s.d+(-76)*s.aa+(-396)*(s.d+2*s.C)+4*s.R+(-180)*s.T+2428*s.S+636*(s.a%2)+428*s.L
private theorem row219 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g219 (v i))<=20*(x.b-4*x.r)) :
 (-8304)*x.p+(9552*x.v+(636*x.z+(1160*x.n1+((-655)*x.a+((-19)*x.h+((-2388)*x.k+((-428)*x.e+(428*x.o+((-96)*x.r+(378*x.j+((-76)*x.y+((-1228)*x.d+((-396)*x.P+((-20)*x.b+(2428*x.Zz)))))))))))))))<=-543162368:=by
 have l:=cut
 simp only [g219,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.middle
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.R
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g220 (s:Site):ℤ:=(-528)*s.i+136*s.b+480*s.H+(-120)*(2*s.K)+(-60)*s.a+(-12)*s.h+8*s.j+(-96)*s.d+(-48)*s.aa+(-32)*(s.d+2*s.C)+8*s.R+(-24)*s.T+176*s.S+48*(s.a%2)
private theorem row220 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g220 (v i))<=3*(x.b-4*x.r)) :
 (-528)*x.p+(480*x.v+(48*x.z+(136*x.n1+((-60)*x.a+((-12)*x.h+((-120)*x.k+((-4)*x.r+(8*x.j+((-48)*x.y+((-96)*x.d+((-32)*x.P+((-3)*x.b+(176*x.Zz)))))))))))))<=-12582912:=by
 have l:=cut
 simp only [g220,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.middle
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.R
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 omega
def g224 (s:Site):ℤ:=(-36)*s.i+48*s.H+(-12)*(2*s.K)+4*s.R+(-8)*s.T+4*s.L
private theorem row224 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g224 (v i))<=28+(x.b-4*x.r)) :
 (-36)*x.p+(48*x.v+((-12)*x.k+((-4)*x.e+(4*x.o+((-1)*x.b)))))<=-8388580:=by
 have l:=cut
 simp only [g224,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.R
 have:=o.sumT
 have:=o.sumL
 omega
def g225 (s:Site):ℤ:=(-156)*s.i+68*s.b+72*s.H+(-36)*(2*s.K)+(-4)*s.j+(-8)*s.d+12*s.R+(-24)*s.T+4*s.S+(-4)*(s.a%2)+12*s.L
private theorem row225 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g225 (v i))<=84+3*(x.b-4*x.r)) :
 (-156)*x.p+(72*x.v+((-4)*x.z+(68*x.n1+((-36)*x.k+((-12)*x.e+(12*x.o+((-4)*x.j+((-8)*x.d+((-3)*x.b+(4*x.Zz))))))))))<=-25165740:=by
 have l:=cut
 simp only [g225,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.first
 have:=o.second
 have:=o.R
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g226 (s:Site):ℤ:=(-5)*s.i+4*s.b+3*s.H+(-1)*(2*s.K)+(-1)*s.a+(-1)*s.R+s.S+2*(s.a%2)
private theorem row226 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g226 (v i))<=0) :
 (-5)*x.p+(3*x.v+(2*x.z+(4*x.n1+((-1)*x.a+((-1)*x.k+((-1)*x.r+(x.Zz)))))))<=0:=by
 have l:=cut
 simp only [g226,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.R
 have:=o.pole
 have:=o.parity
 omega
def g228 (s:Site):ℤ:=(-18)*s.i+24*s.H+(-6)*(2*s.K)+(-1)*s.j+(-2)*s.aa+2*s.R+(-6)*s.T+s.L
private theorem row228 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g228 (v i))<=28+(x.b-4*x.r)) :
 (-18)*x.p+(24*x.v+((-6)*x.k+((-1)*x.e+((-1)*x.b))))<=-4194276:=by
 have l:=cut
 simp only [g228,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.first
 have:=o.den
 have:=o.R
 have:=o.sumT
 have:=o.sumL
 have:=f.first
 omega
def g229 (s:Site):ℤ:=(-624)*s.i+272*s.b+288*s.H+(-144)*(2*s.K)+(-50)*s.j+(-32)*s.d+(-68)*s.aa+48*s.R+(-164)*s.T+16*s.S+(-16)*(s.a%2)+14*s.L
private theorem row229 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g229 (v i))<=812+29*(x.b-4*x.r)) :
 (-624)*x.p+(288*x.v+((-16)*x.z+(272*x.n1+((-144)*x.k+((-14)*x.e+((-20)*x.o+((-16)*x.j+((-32)*x.d+((-29)*x.b+(16*x.Zz))))))))))<=-100662484:=by
 have l:=cut
 simp only [g229,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.R
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 have:=f.first
 omega
def g230 (s:Site):ℤ:=(-4)*s.i+2*s.b+4*s.H+(-1)*(2*s.K)+(-2)*s.j+2*s.d+(-2)*s.aa+(-2)*s.bb+s.R+(s.a%2)+s.L
private theorem row230 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g230 (v i))<=14+2*(x.u-(x.fo-x.d)/2)) :
 (-4)*x.p+(4*x.v+(x.z+(2*x.n1+((-1)*x.k+((-1)*x.e+(x.o+(x.r+((-2)*x.j+((-2)*x.y+((-2)*x.u+(2*x.d)))))))))))<=-1048562:=by
 have l:=cut
 simp only [g230,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.sumbb
 have:=o.R
 have:=o.parity
 have:=o.sumL
 omega
def g231 (s:Site):ℤ:=(-8)*s.i+8*s.H+(-2)*(2*s.K)+s.a+(-1)*s.d+(-1)*s.aa+(-1)*s.bb+s.R+(-1)*s.S+(s.a%2)+2*s.L
private theorem row231 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g231 (v i))<=7+(x.u-(x.fo-x.d)/2)) :
 (-8)*x.p+(8*x.v+(x.z+(x.a+((-2)*x.k+((-2)*x.e+(2*x.o+(x.r+((-1)*x.y+((-1)*x.u+((-1)*x.d+((-1)*x.Zz)))))))))))<=-2097145:=by
 have l:=cut
 simp only [g231,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.second
 have:=o.den
 have:=o.sumbb
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g235 (s:Site):ℤ:=(-6)*s.i+8*s.H+(-2)*(2*s.K)+(-1)*s.d+(-2)*s.aa+s.R+s.S+(-1)*s.w+(-4)*s.fee+s.L
private theorem row235 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g235 (v i))<=0) :
 (-6)*x.p+(8*x.v+((-2)*x.k+((-1)*x.e+(x.o+(x.r+((-2)*x.y+((-1)*x.d+(x.Zz+((-1)*x.limit+((-4)*x.costF))))))))))<=-1048576:=by
 have l:=cut
 simp only [g235,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.second
 have:=o.den
 have:=o.R
 have:=o.pole
 have:=o.W
 have:=o.fee
 have:=o.sumL
 omega
def g237 (s:Site):ℤ:=(-10)*s.i+s.b+8*s.H+(-2)*(2*s.K)+(-1)*s.a+(s.a%2)+2*s.L
private theorem row237 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g237 (v i))<=0) :
 (-10)*x.p+(8*x.v+(x.z+(x.n1+((-1)*x.a+((-2)*x.k+((-2)*x.e+(2*x.o)))))))<=-2097152:=by
 have l:=cut
 simp only [g237,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.parity
 have:=o.sumL
 omega
def g238 (s:Site):ℤ:=(-5)*s.i+s.b+4*s.H+(-1)*(2*s.K)+(-1)*s.a+s.j+(-2)*s.d+(-1)*s.aa+(-1)*s.bb+(s.a%2)+s.L
private theorem row238 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g238 (v i))<=3+(x.u-(x.fo-x.d)/2)) :
 (-5)*x.p+(4*x.v+(x.z+(x.n1+((-1)*x.a+((-1)*x.k+((-1)*x.e+(x.o+(x.j+((-1)*x.y+((-1)*x.u+((-2)*x.d)))))))))))<=-1048573:=by
 have l:=cut
 simp only [g238,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.sumbb
 have:=o.parity
 have:=o.sumL
 omega
def g243 (s:Site):ℤ:=(-14)*s.i+16*s.H+(-4)*(2*s.K)+(-1)*s.a+(-2)*s.d+(-2)*(s.d+2*s.C)+s.R+5*s.S+(s.a%2)+s.L
private theorem row243 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g243 (v i))<=0) :
 (-14)*x.p+(16*x.v+(x.z+((-1)*x.a+((-4)*x.k+((-1)*x.e+(x.o+(x.r+((-2)*x.d+((-2)*x.P+(5*x.Zz))))))))))<=-1048576:=by
 have l:=cut
 simp only [g243,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.second
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g244 (s:Site):ℤ:=(-4)*s.i+(-2)*s.H+(-1)*s.a+(-3)*s.d+(-3)*(s.d+2*s.C)+2*s.S+(s.a%2)+(-2)*s.E
private theorem row244 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g244 (v i))<=0) :
 (-4)*x.p+((-2)*x.v+(x.z+((-1)*x.a+((-3)*x.d+((-3)*x.P+(2*x.Zz+((-2)*x.E)))))))<=0:=by
 have l:=cut
 simp only [g244,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.second
 have:=o.pole
 have:=o.parity
 have:=o.exc
 omega
def g247 (s:Site):ℤ:=(-4)*s.i+(-2)*s.a+(-4)*s.d+(-12)*s.bb+(-4)*(s.d+2*s.C)+2*(s.a%2)+2*s.L
private theorem row247 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g247 (v i))<=6*(x.u-(x.fo-x.d)/2)) :
 (-4)*x.p+(2*x.z+((-2)*x.a+((-2)*x.e+(2*x.o+((-6)*x.u+((-1)*x.d+((-4)*x.P+((-3)*x.fo))))))))<=-2097152:=by
 have l:=cut
 simp only [g247,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.leading
 have:=o.second
 have:=o.sumbb
 have:=o.parity
 have:=o.sumL
 omega
def g248 (s:Site):ℤ:=(-12)*s.i+16*s.H+(-4)*(2*s.K)+(-12)*s.bb+4*s.R+4*s.L
private theorem row248 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g248 (v i))<=6*(x.u-(x.fo-x.d)/2)) :
 (-12)*x.p+(16*x.v+((-4)*x.k+((-4)*x.e+(4*x.o+(4*x.r+((-6)*x.u+(3*x.d+((-3)*x.fo))))))))<=-4194304:=by
 have l:=cut
 simp only [g248,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.sumbb
 have:=o.R
 have:=o.sumL
 omega
def g249 (s:Site):ℤ:=(-49)*s.i+8*s.b+48*s.H+(-12)*(2*s.K)+(-1)*s.a+(-4)*s.d+(-4)*(s.d+2*s.C)+2*s.R+(-1)*s.T+10*s.S+(s.a%2)+(-2)*s.w+4*s.L
private theorem row249 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g249 (v i))<=0) :
 (-49)*x.p+(48*x.v+(x.z+(8*x.n1+((-1)*x.a+((-12)*x.k+((-4)*x.e+(4*x.o+(x.r+((-4)*x.d+((-4)*x.P+(10*x.Zz+((-2)*x.limit))))))))))))<=-4718592:=by
 have l:=cut
 simp only [g249,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.second
 have:=o.R
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 have:=o.W
 have:=o.sumL
 omega
def g251 (s:Site):ℤ:=(-264)*s.i+84*s.b+88*s.H+(-60)*(2*s.K)+(-4)*s.a+4*s.j+(-52)*s.d+(-44)*(s.d+2*s.C)+24*s.R+(-8)*s.T+44*s.S+4*(s.a%2)+32*s.L
private theorem row251 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g251 (v i))<=(x.b-4*x.r)) :
 (-264)*x.p+(88*x.v+(4*x.z+(84*x.n1+((-4)*x.a+((-60)*x.k+((-32)*x.e+(32*x.o+(20*x.r+(4*x.j+((-52)*x.d+((-44)*x.P+((-1)*x.b+(44*x.Zz)))))))))))))<=-37748736:=by
 have l:=cut
 simp only [g251,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.R
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g252 (s:Site):ℤ:=(-4)*s.i+4*s.H+(-1)*(2*s.K)+(-1)*s.a+(-1)*s.d+(-1)*(s.d+2*s.C)+2*s.S+(s.a%2)
private theorem row252 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g252 (v i))<=0) :
 (-4)*x.p+(4*x.v+(x.z+((-1)*x.a+((-1)*x.k+((-1)*x.d+((-1)*x.P+(2*x.Zz)))))))<=0:=by
 have l:=cut
 simp only [g252,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.second
 have:=o.pole
 have:=o.parity
 omega
def g253 (s:Site):ℤ:=(-6)*s.i+(-2)*s.a+(-4)*s.d+(-12)*s.bb+(-4)*(s.d+2*s.C)+2*(s.a%2)+2*s.L
private theorem row253 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g253 (v i))<=6*(x.u-(x.fo-x.d)/2)) :
 (-6)*x.p+(2*x.z+((-2)*x.a+((-2)*x.e+(2*x.o+((-6)*x.u+((-1)*x.d+((-4)*x.P+((-3)*x.fo))))))))<=-2097152:=by
 have l:=cut
 simp only [g253,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.leading
 have:=o.second
 have:=o.sumbb
 have:=o.parity
 have:=o.sumL
 omega
def g255 (s:Site):ℤ:=(-130)*s.i+8*s.b+131*s.H+(-38)*(2*s.K)+(-17)*s.a+(-24)*s.j+10*s.d+(-38)*(s.d+2*s.C)+31*s.R+43*s.S+17*(s.a%2)+21*s.L
private theorem row255 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g255 (v i))<=0) :
 (-130)*x.p+(131*x.v+(17*x.z+(8*x.n1+((-17)*x.a+((-38)*x.k+((-21)*x.e+(21*x.o+(31*x.r+((-24)*x.j+(10*x.d+((-38)*x.P+(43*x.Zz))))))))))))<=-22020096:=by
 have l:=cut
 simp only [g255,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g256 (s:Site):ℤ:=(-6)*s.i+7*s.H+(-2)*(2*s.K)+s.R+s.S+s.L
private theorem row256 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g256 (v i))<=0) :
 (-6)*x.p+(7*x.v+((-2)*x.k+((-1)*x.e+(x.o+(x.r+(x.Zz))))))<=-1048576:=by
 have l:=cut
 simp only [g256,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.R
 have:=o.pole
 have:=o.sumL
 omega
def g257 (s:Site):ℤ:=(-220)*s.i+240*s.H+(-60)*(2*s.K)+(-28)*s.a+4*s.j+(-56)*s.d+(-48)*(s.d+2*s.C)+16*s.R+(-8)*s.T+68*s.S+28*(s.a%2)+20*s.L
private theorem row257 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g257 (v i))<=(x.b-4*x.r)) :
 (-220)*x.p+(240*x.v+(28*x.z+((-28)*x.a+((-60)*x.k+((-20)*x.e+(20*x.o+(12*x.r+(4*x.j+((-56)*x.d+((-48)*x.P+((-1)*x.b+(68*x.Zz))))))))))))<=-25165824:=by
 have l:=cut
 simp only [g257,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.R
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g258 (s:Site):ℤ:=(-14)*s.i+4*s.b+16*s.H+(-4)*(2*s.K)+(-1)*s.a+(-1)*s.d+(-1)*(s.d+2*s.C)+4*s.S+(s.a%2)+s.L
private theorem row258 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g258 (v i))<=0) :
 (-14)*x.p+(16*x.v+(x.z+(4*x.n1+((-1)*x.a+((-4)*x.k+((-1)*x.e+(x.o+((-1)*x.d+((-1)*x.P+(4*x.Zz))))))))))<=-1048576:=by
 have l:=cut
 simp only [g258,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.second
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g259 (s:Site):ℤ:=(-1568)*s.i+1400*s.H+(-392)*(2*s.K)+(-180)*s.a+(-100)*s.j+(-224)*s.d+(-424)*(s.d+2*s.C)+236*s.R+(-112)*s.T+452*s.S+180*(s.a%2)+140*s.L
private theorem row259 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g259 (v i))<=9*(x.b-4*x.r)) :
 (-1568)*x.p+(1400*x.v+(180*x.z+((-180)*x.a+((-392)*x.k+((-140)*x.e+(140*x.o+(160*x.r+((-100)*x.j+((-224)*x.d+((-424)*x.P+((-9)*x.b+(452*x.Zz))))))))))))<=-205520896:=by
 have l:=cut
 simp only [g259,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.R
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g264 (s:Site):ℤ:=(-36)*s.i+8*s.b+32*s.H+(-8)*(2*s.K)+(-4)*s.a+(-4)*s.d+(-4)*(s.d+2*s.C)+(-8)*s.T+4*s.S+4*(s.a%2)
private theorem row264 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g264 (v i))<=(x.b-4*x.r)) :
 (-36)*x.p+(32*x.v+(4*x.z+(8*x.n1+((-4)*x.a+((-8)*x.k+((-4)*x.r+((-4)*x.d+((-4)*x.P+((-1)*x.b+(4*x.Zz))))))))))<=-4194304:=by
 have l:=cut
 simp only [g264,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.second
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 omega
def g266 (s:Site):ℤ:=(-5)*s.i+(-1)*s.a+(-2)*s.d+(-4)*s.bb+(-2)*(s.d+2*s.C)+(s.a%2)+s.L
private theorem row266 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g266 (v i))<=2*(x.u-(x.fo-x.d)/2)) :
 (-5)*x.p+(x.z+((-1)*x.a+((-1)*x.e+(x.o+((-2)*x.u+((-1)*x.d+((-2)*x.P+((-1)*x.fo))))))))<=-1048576:=by
 have l:=cut
 simp only [g266,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.leading
 have:=o.second
 have:=o.sumbb
 have:=o.parity
 have:=o.sumL
 omega
def g268 (s:Site):ℤ:=(-50321516179)*s.i+7066027454*s.b+57173819856*s.H+(-14293454964)*(2*s.K)+(-4536427935)*s.a+(-80046557)*s.h+2152912586*s.j+(-8691034426)*s.d+(-320186228)*s.aa+(-4065023026)*(s.d+2*s.C)+148966949*s.R+17382068852*s.S+4456381378*(s.a%2)+2250752174*s.L
private theorem row268 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g268 (v i))<=0) :
 (-50321516179)*x.p+(57173819856*x.v+(4456381378*x.z+(7066027454*x.n1+((-4536427935)*x.a+((-80046557)*x.h+((-14293454964)*x.k+((-2250752174)*x.e+(2250752174*x.o+(148966949*x.r+(2152912586*x.j+((-320186228)*x.y+((-8691034426)*x.d+((-4065023026)*x.P+(17382068852*x.Zz))))))))))))))<=-2360084711604224:=by
 have l:=cut
 simp only [g268,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.middle
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g272 (s:Site):ℤ:=(-131)*s.i+15*s.b+152*s.H+(-38)*(2*s.K)+(-11)*s.a+(-1)*s.h+6*s.j+(-22)*s.d+(-4)*s.aa+(-6)*(s.d+2*s.C)+s.R+44*s.S+10*(s.a%2)+6*s.L
private theorem row272 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g272 (v i))<=0) :
 (-131)*x.p+(152*x.v+(10*x.z+(15*x.n1+((-11)*x.a+((-1)*x.h+((-38)*x.k+((-6)*x.e+(6*x.o+(x.r+(6*x.j+((-4)*x.y+((-22)*x.d+((-6)*x.P+(44*x.Zz))))))))))))))<=-6291456:=by
 have l:=cut
 simp only [g272,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.middle
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g273 (s:Site):ℤ:=(-320)*s.i+100*s.b+144*s.H+(-68)*(2*s.K)+(-19)*s.a+(-3)*s.h+2*s.j+(-32)*s.d+(-12)*s.aa+(-16)*(s.d+2*s.C)+8*s.R+(-24)*s.T+52*s.S+16*(s.a%2)+16*s.L
private theorem row273 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g273 (v i))<=3*(x.b-4*x.r)) :
 (-320)*x.p+(144*x.v+(16*x.z+(100*x.n1+((-19)*x.a+((-3)*x.h+((-68)*x.k+((-16)*x.e+(16*x.o+((-4)*x.r+(2*x.j+((-12)*x.y+((-32)*x.d+((-16)*x.P+((-3)*x.b+(52*x.Zz)))))))))))))))<=-29360128:=by
 have l:=cut
 simp only [g273,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.middle
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.R
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g274 (s:Site):ℤ:=(-44)*s.i+32*s.H+(-8)*(2*s.K)+(-4)*s.a+(-4)*s.j+(-8)*(s.d+2*s.C)+(-8)*s.T+8*s.S+4*(s.a%2)
private theorem row274 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g274 (v i))<=(x.b-4*x.r)) :
 (-44)*x.p+(32*x.v+(4*x.z+((-4)*x.a+((-8)*x.k+((-4)*x.r+((-4)*x.j+((-8)*x.P+((-1)*x.b+(8*x.Zz)))))))))<=-4194304:=by
 have l:=cut
 simp only [g274,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 omega
def g278 (s:Site):ℤ:=(-74)*s.i+8*s.b+84*s.H+(-21)*(2*s.K)+(-5)*s.a+(-1)*s.h+2*s.j+(-11)*s.d+(-4)*s.aa+(-3)*(s.d+2*s.C)+2*s.R+24*s.S+4*(s.a%2)+4*s.L
private theorem row278 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g278 (v i))<=0) :
 (-74)*x.p+(84*x.v+(4*x.z+(8*x.n1+((-5)*x.a+((-1)*x.h+((-21)*x.k+((-4)*x.e+(4*x.o+(2*x.r+(2*x.j+((-4)*x.y+((-11)*x.d+((-3)*x.P+(24*x.Zz))))))))))))))<=-4194304:=by
 have l:=cut
 simp only [g278,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.middle
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g279 (s:Site):ℤ:=(-16)*s.i+16*s.H+(-4)*(2*s.K)+(-5)*s.a+(-1)*s.h+2*s.j+(-8)*s.d+(-4)*s.aa+(-16)*s.bb+8*s.S+4*(s.a%2)
private theorem row279 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g279 (v i))<=8*(x.u-(x.fo-x.d)/2)) :
 (-16)*x.p+(16*x.v+(4*x.z+((-5)*x.a+((-1)*x.h+((-4)*x.k+(2*x.j+((-4)*x.y+((-8)*x.u+((-4)*x.d+((-4)*x.fo+(8*x.Zz)))))))))))<=0:=by
 have l:=cut
 simp only [g279,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.middle
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.sumbb
 have:=o.pole
 have:=o.parity
 omega
def g280 (s:Site):ℤ:=(-16)*s.i+4*s.b+16*s.H+(-4)*(2*s.K)+(-1)*s.a+(-2)*s.j+(-1)*s.d+(-4)*s.aa+(-1)*(s.d+2*s.C)+s.R+5*s.S+(s.a%2)+(-2)*s.v+s.L
private theorem row280 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g280 (v i))<=0) :
 (-16)*x.p+(16*x.v+(x.z+(4*x.n1+((-1)*x.a+((-4)*x.k+((-1)*x.e+(x.o+(x.r+((-2)*x.j+((-4)*x.y+((-1)*x.d+((-1)*x.P+(5*x.Zz+((-2)*x.vc))))))))))))))<=-1048576:=by
 have l:=cut
 simp only [g280,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.V
 have:=o.sumL
 have:=f.cost
 omega
def g281 (s:Site):ℤ:=(-144)*s.i+(-12)*s.b+96*s.H+(-36)*(2*s.K)+(-13)*s.a+(-5)*s.h+(-10)*s.j+(-12)*s.d+(-20)*s.aa+(-8)*(s.d+2*s.C)+16*s.R+(-16)*s.T+40*s.S+8*(s.a%2)+4*s.L
private theorem row281 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g281 (v i))<=2*(x.b-4*x.r)) :
 (-144)*x.p+(96*x.v+(8*x.z+((-12)*x.n1+((-13)*x.a+((-5)*x.h+((-36)*x.k+((-4)*x.e+(4*x.o+(8*x.r+((-10)*x.j+((-20)*x.y+((-12)*x.d+((-8)*x.P+((-2)*x.b+(40*x.Zz)))))))))))))))<=-12582912:=by
 have l:=cut
 simp only [g281,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.middle
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.R
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g282 (s:Site):ℤ:=(-240)*s.i+36*s.b+192*s.H+(-64)*(2*s.K)+(-27)*s.a+(-3)*s.h+2*s.j+(-40)*s.d+(-12)*s.aa+(-28)*(s.d+2*s.C)+4*s.R+(-24)*s.T+68*s.S+24*(s.a%2)+8*s.L
private theorem row282 {c:Tag} (o:Orders c A v x) (f:Frame x) (nz:c.zero=false)
 (cut:(∑ i ∈ A,g282 (v i))<=3*(x.b-4*x.r)) :
 (-240)*x.p+(192*x.v+(24*x.z+(36*x.n1+((-27)*x.a+((-3)*x.h+((-64)*x.k+((-8)*x.e+(8*x.o+((-8)*x.r+(2*x.j+((-12)*x.y+((-40)*x.d+((-28)*x.P+((-3)*x.b+(68*x.Zz)))))))))))))))<=-20971520:=by
 have l:=cut
 simp only [g282,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have hp:=o.cross nz
 rw [Finset.sum_add_distrib,<- Finset.mul_sum] at hp
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.middle
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.R
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g283 (s:Site):ℤ:=(-1)*s.i+(-1)*s.j
private theorem row283 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g283 (v i))<=0) :
 (-1)*x.p+((-1)*x.j)<=0:=by
 have l:=cut
 simp only [g283,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have:=o.slots
 have:=o.first
 omega
def g286 (s:Site):ℤ:=(-8)*s.i+s.b+8*s.H+(-2)*(2*s.K)+(-2)*s.aa+(-2)*s.bb+(-1)*s.T+(-1)*(s.a%2)+s.L
private theorem row286 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g286 (v i))<=6+2*(x.u-(x.fo-x.d)/2)) :
 (-8)*x.p+(8*x.v+((-1)*x.z+(x.n1+((-2)*x.k+((-1)*x.e+(x.o+((-1)*x.r+((-2)*x.y+((-2)*x.u)))))))))<=-1572858:=by
 have l:=cut
 simp only [g286,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.den
 have:=o.sumbb
 have:=o.sumT
 have:=o.parity
 have:=o.sumL
 omega
def g287 (s:Site):ℤ:=(-100)*s.i+100*s.H+(-25)*(2*s.K)+(-23)*s.a+(-4)*s.j+(-42)*s.d+(-37)*s.aa+(-37)*s.bb+50*s.S+23*(s.a%2)
private theorem row287 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g287 (v i))<=111+37*(x.u-(x.fo-x.d)/2)) :
 (-100)*x.p+(100*x.v+(23*x.z+((-23)*x.a+((-25)*x.k+((-4)*x.j+((-37)*x.y+((-37)*x.u+((-42)*x.d+(50*x.Zz)))))))))<=111:=by
 have l:=cut
 simp only [g287,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.sumbb
 have:=o.pole
 have:=o.parity
 omega
def g288 (s:Site):ℤ:=(-7)*s.i+2*s.b+6*s.H+(-2)*(2*s.K)+s.R+s.S+(-1)*(s.a%2)+s.L
private theorem row288 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g288 (v i))<=0) :
 (-7)*x.p+(6*x.v+((-1)*x.z+(2*x.n1+((-2)*x.k+((-1)*x.e+(x.o+(x.r+(x.Zz))))))))<=-1048576:=by
 have l:=cut
 simp only [g288,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.R
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g289 (s:Site):ℤ:=(-10)*s.i+12*s.H+(-3)*(2*s.K)+(-1)*s.a+(-2)*s.d+(-2)*s.aa+(-2)*s.bb+3*s.S+s.L
private theorem row289 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g289 (v i))<=6+2*(x.u-(x.fo-x.d)/2)) :
 (-10)*x.p+(12*x.v+((-1)*x.a+((-3)*x.k+((-1)*x.e+(x.o+((-2)*x.y+((-2)*x.u+((-2)*x.d+(3*x.Zz)))))))))<=-1048570:=by
 have l:=cut
 simp only [g289,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.triple
 have:=o.leading
 have:=o.second
 have:=o.den
 have:=o.sumbb
 have:=o.pole
 have:=o.sumL
 omega
def g290 (s:Site):ℤ:=(-34)*s.i+2*s.b+39*s.H+(-10)*(2*s.K)+(-3)*s.a+2*s.j+(-6)*s.d+(-2)*s.aa+(-2)*s.bb+10*s.S+(s.a%2)+2*s.L
private theorem row290 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g290 (v i))<=6+2*(x.u-(x.fo-x.d)/2)) :
 (-34)*x.p+(39*x.v+(x.z+(2*x.n1+((-3)*x.a+((-10)*x.k+((-2)*x.e+(2*x.o+(2*x.j+((-2)*x.y+((-2)*x.u+((-6)*x.d+(10*x.Zz))))))))))))<=-2097146:=by
 have l:=cut
 simp only [g290,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.sumbb
 have:=o.pole
 have:=o.parity
 have:=o.sumL
 omega
def g291 (s:Site):ℤ:=(-40)*s.i+4*s.b+44*s.H+(-11)*(2*s.K)+(-4)*s.a+(-8)*s.d+(-4)*s.aa+(-4)*s.bb+16*s.S+2*(s.a%2)
private theorem row291 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g291 (v i))<=12+4*(x.u-(x.fo-x.d)/2)) :
 (-40)*x.p+(44*x.v+(2*x.z+(4*x.n1+((-4)*x.a+((-11)*x.k+((-4)*x.y+((-4)*x.u+((-8)*x.d+(16*x.Zz)))))))))<=12:=by
 have l:=cut
 simp only [g291,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.second
 have:=o.den
 have:=o.sumbb
 have:=o.pole
 have:=o.parity
 omega
def g294 (s:Site):ℤ:=(-49)*s.i+2*s.b+46*s.H+(-12)*(2*s.K)+(-6)*s.a+(-7)*s.j+s.d+(-22)*s.aa+s.R+(-2)*s.T+17*s.S+11*(s.a%2)+(-2)*s.w+(-11)*s.v
private theorem row294 {c:Tag} (o:Orders c A v x) (f:Frame x)
 (cut:(∑ i ∈ A,g294 (v i))<=0) :
 (-49)*x.p+(46*x.v+(11*x.z+(2*x.n1+((-6)*x.a+((-12)*x.k+((-1)*x.r+((-7)*x.j+((-22)*x.y+(x.d+(17*x.Zz+((-11)*x.vc+((-2)*x.limit))))))))))))<=-1048576:=by
 have l:=cut
 simp only [g294,Finset.sum_add_distrib,<- Finset.mul_sum] at l
 have hk:=o.sumK2
 rw [<- Finset.mul_sum] at hk
 have:=o.slots
 have:=o.one
 have:=o.triple
 have:=o.leading
 have:=o.first
 have:=o.second
 have:=o.den
 have:=o.R
 have:=o.sumT
 have:=o.pole
 have:=o.parity
 have:=o.W
 have:=o.V
 have:=f.cost
 omega
structure Caps (c : Tag) (x : Point) : Prop where
 odd:2*x.fo+1<=x.j
 top:x.vc=c.route.cap ((x.b-2097152)/2+2*(x.r-524288)) (x.firstMax-x.y) x.r
 product:c=.pb->2*x.costV<=4*(x.r-524288)+max (x.k-2*x.o-2*x.r) (2*(x.firstMax-x.y))
 limit:c≠.ea->x.limit=if c=.eight then x.firstMax-x.y+7 else 0
 fee:c=.eight->x.costF=0
private theorem row34 (h:2*x.e<=x.b+4*x.o\/x.e<=2*(x.o+x.r+(x.firstMax-x.y))) :
 ((2*x.e+((-4)*x.o+((-1)*x.b))<=0)\/(x.e+((-2)*x.o+((-2)*x.r+(2*x.y+((-2)*x.firstMax))))<=0)):=by
 omega
private theorem row52 {c:Tag} (h:Caps c x) :
 (-1)*x.j+(2*x.fo)<=-1:=by
 have:=h.odd;omega
private theorem row77_eb (h:Caps .eb x) :
 (-4)*x.r+((-1)*x.b+(8*x.vc))<=-4194304:=by
 have a:=h.top
 simp only [Tag.route,ucs.Route.cap] at a
 omega
private theorem row102_pb (h:Caps .pb x) :
 (-4)*x.r+((-1)*x.b+(4*x.vc))<=-4194304:=by
 have a:=h.top
 simp only [Tag.route,ucs.Route.cap] at a
 omega
private theorem row103_pb (h:Caps .pb x) :
 (((-2)*x.r+(x.y+((-1)*x.firstMax+(x.costV)))<=-1048576)\/((-1)*x.k+(2*x.o+((-2)*x.r+(2*x.costV)))<=-2097152)):=by
 have:=h.product rfl;omega
private theorem row114 (h:524288+x.o-x.j<=x.k+2*(x.p-x.v)\/1048576<=4*(x.p-x.v)+x.k+2*(x.r+x.j+x.u-x.y)) :
 (((-2)*x.p+(2*x.v+((-1)*x.k+(x.o+((-1)*x.j))))<=-524288)\/((-4)*x.p+(4*x.v+((-1)*x.k+((-2)*x.r+((-2)*x.j+(2*x.y+((-2)*x.u))))))<=-1048576)):=by
 omega
private theorem row125_nr (h:Caps .nr x) :
 x.y+((-1)*x.firstMax+(x.vc))<=0:=by
 have a:=h.top
 simp only [Tag.route,ucs.Route.cap] at a
 omega
private theorem row125_qb (h:Caps .qb x) :
 x.y+((-1)*x.firstMax+(x.vc))<=0:=by
 have a:=h.top
 simp only [Tag.route,ucs.Route.cap] at a
 omega
private theorem row145 {c:Tag} (h:Caps c x) (n:c≠.ea) (e:c≠.eight) :
 x.limit<=0:=by
 have:=h.limit n;rw [if_neg e] at this;omega
private theorem row206 (h:let a:=x.a+x.h+2*x.fo;let b:=3*x.j+4*x.y;let d:=2*x.j+2*x.P;(a=b/\d<=a)\/(b=d/\a<=b)\/(a=d/\b<=a)) :
 ((x.a+(x.h+((-3)*x.j+((-4)*x.y+(2*x.fo))))<=0/\(-1)*x.a+((-1)*x.h+(3*x.j+(4*x.y+((-2)*x.fo))))<=0/\(-1)*x.a+((-1)*x.h+(2*x.j+(2*x.P+((-2)*x.fo))))<=0)\/(x.j+(4*x.y+((-2)*x.P))<=0/\(-1)*x.j+((-4)*x.y+(2*x.P))<=0/\x.a+(x.h+((-3)*x.j+((-4)*x.y+(2*x.fo))))<=0)\/(x.a+(x.h+((-2)*x.j+((-2)*x.P+(2*x.fo))))<=0/\(-1)*x.a+((-1)*x.h+(2*x.j+(2*x.P+((-2)*x.fo))))<=0/\(-1)*x.a+((-1)*x.h+(3*x.j+(4*x.y+((-2)*x.fo))))<=0)):=by
 dsimp only at h
 omega
private theorem row221 (h:let a:=1048576+2*x.o+x.d-x.fo-x.e;let b:=1048576-2*x.r+2*x.y+x.d-x.P;a<=2*x.Zz\/b<=2*x.Zz\/a=b) :
 (((-1)*x.e+(2*x.o+(x.d+((-1)*x.fo+((-2)*x.Zz))))<=-1048576)\/(x.e+((-2)*x.o+((-2)*x.r+(2*x.y+((-1)*x.P+(x.fo)))))<=0/\(-1)*x.e+(2*x.o+(2*x.r+((-2)*x.y+(x.P+((-1)*x.fo)))))<=0)\/((-2)*x.r+(2*x.y+(x.d+((-1)*x.P+((-2)*x.Zz))))<=-1048576)):=by
 dsimp only at h
 omega
private theorem row233_eight (h:Caps .eight x) :
 x.y+((-1)*x.firstMax+(x.limit))<=7:=by
 have:=h.limit (by intro h;cases h);rw [if_pos rfl] at this;omega
private theorem row234_eight (h:Caps .eight x) :
 x.costF<=0:=by
 have:=h.fee rfl;omega
private theorem row260 (h:let a:=1048576+2*x.o+x.d-x.fo-x.e;let b:=1048576-2*x.r+2*x.y+x.d-x.P;a<=2*x.Zz\/b<=2*x.Zz\/a=b) :
 (((-1)*x.e+(2*x.o+(x.d+((-1)*x.fo+((-2)*x.Zz))))<=-1048576)\/((-2)*x.r+(2*x.y+(x.d+((-1)*x.P+((-2)*x.Zz))))<=-1048576)\/(x.e+((-2)*x.o+((-2)*x.r+(2*x.y+((-1)*x.P+(x.fo)))))<=0/\(-1)*x.e+(2*x.o+(2*x.r+((-2)*x.y+(x.P+((-1)*x.fo)))))<=0)):=by
 dsimp only at h
 omega
private theorem row293_ha (h:Caps .ha x) :
 x.y+((-1)*x.firstMax+(x.vc))<=3:=by
 have a:=h.top
 simp only [Tag.route,ucs.Route.cap] at a
 omega
private theorem halfBudget (h:Caps .ha x) (f:Frame x) (z:Zero x) :
 x.costV<=x.u-(x.fo-x.d)/2+3/\x.limit=0:=by
 have b:=h.top
 simp only [Tag.route,ucs.Route.cap] at b
 have l:=h.limit (by intro a;cases a)
 rw [if_neg (by intro a;cases a)] at l
 have:=f.cost
 have:=z.odd
 have:=z.sameHeight
 omega
private theorem half286 (o:Orders .ha A v x) (h:Caps .ha x) (f:Frame x) (z:Zero x)
 (q : ∀ i ∈ A,Q03.Facts (v i)) :
 (∑ i ∈ A,g286 (v i))<=6+2*(x.u-(x.fo-x.d)/2):=by
 have localBound (i : ι) (hi:i ∈ A):g286 (v i)<=2*(v i).v:=by
  have a:=(q i hi).h42
  obtain ⟨_,r,_⟩:=(o.atSite i hi).cell
  have d:=(r.ze rfl).2.2.2.2.2
  unfold g286
  clear * - a d;omega
 have m:=Finset.sum_le_sum localBound
 rw [<- Finset.mul_sum] at m
 have:=halfBudget h f z
 have:=o.V
 omega
private theorem half287 (o:Orders .ha A v x) (h:Caps .ha x) (f:Frame x) (z:Zero x)
 (q : ∀ i ∈ A,Q03.Facts (v i)) :
 (∑ i ∈ A,g287 (v i))<=111+37*(x.u-(x.fo-x.d)/2):=by
 have localBound (i : ι) (hi:i ∈ A):g287 (v i)<=37*(v i).v:=by
  have a:=(q i hi).h46
  obtain ⟨_,r,_⟩:=(o.atSite i hi).cell
  have d:=(r.ze rfl).2.2.2.2.2
  unfold g287
  clear * - a d;omega
 have m:=Finset.sum_le_sum localBound
 rw [<- Finset.mul_sum] at m
 have:=halfBudget h f z
 have:=o.V
 omega
private theorem half288 (o:Orders .ha A v x) (h:Caps .ha x) (f:Frame x) (z:Zero x)
 (q : ∀ i ∈ A,Q03.Facts (v i)) :
 (∑ i ∈ A,g288 (v i))<=0:=by
 have localBound (i : ι) (hi:i ∈ A):g288 (v i)<=2*(v i).w:=by
  have a:=(q i hi).h45
  unfold g288
  clear * - a;omega
 have m:=Finset.sum_le_sum localBound
 rw [<- Finset.mul_sum] at m
 have:=halfBudget h f z
 have:=o.W
 omega
private theorem half289 (o:Orders .ha A v x) (h:Caps .ha x) (f:Frame x) (z:Zero x)
 (q : ∀ i ∈ A,Q03.Facts (v i)) :
 (∑ i ∈ A,g289 (v i))<=6+2*(x.u-(x.fo-x.d)/2):=by
 have localBound (i : ι) (hi:i ∈ A):g289 (v i)<=2*(v i).v:=by
  have a:=(q i hi).h43
  obtain ⟨_,r,_⟩:=(o.atSite i hi).cell
  have d:=(r.ze rfl).2.2.2.2.2
  unfold g289
  clear * - a d;omega
 have m:=Finset.sum_le_sum localBound
 rw [<- Finset.mul_sum] at m
 have:=halfBudget h f z
 have:=o.V
 omega
private theorem half290 (o:Orders .ha A v x) (h:Caps .ha x) (f:Frame x) (z:Zero x)
 (q : ∀ i ∈ A,Q03.Facts (v i)) :
 (∑ i ∈ A,g290 (v i))<=6+2*(x.u-(x.fo-x.d)/2):=by
 have localBound (i : ι) (hi:i ∈ A):g290 (v i)<=2*(v i).v:=by
  have a:=(q i hi).h74
  obtain ⟨_,r,_⟩:=(o.atSite i hi).cell
  have d:=(r.ze rfl).2.2.2.2.2
  unfold g290
  clear * - a d;omega
 have m:=Finset.sum_le_sum localBound
 rw [<- Finset.mul_sum] at m
 have:=halfBudget h f z
 have:=o.V
 omega
private theorem half291 (o:Orders .ha A v x) (h:Caps .ha x) (f:Frame x) (z:Zero x)
 (p : ∀ i ∈ A,Previous .ha (v i)) :
 (∑ i ∈ A,g291 (v i))<=12+4*(x.u-(x.fo-x.d)/2):=by
 have localBound (i : ι) (hi:i ∈ A):g291 (v i)<=4*(v i).v:=by
  have a:=((p i hi).half rfl).low
  obtain ⟨_,r,_⟩:=(o.atSite i hi).cell
  have d:=(r.ze rfl).2.2.2.2.2
  unfold g291
  clear * - a d;omega
 have m:=Finset.sum_le_sum localBound
 rw [<- Finset.mul_sum] at m
 have:=halfBudget h f z
 have:=o.V
 omega
private theorem half294 (o:Orders .ha A v x) (h:Caps .ha x) (f:Frame x) (z:Zero x)
 (p : ∀ i ∈ A,Previous .ha (v i)) :
 (∑ i ∈ A,g294 (v i))<=0:=by
 have localBound (i : ι) (hi:i ∈ A):g294 (v i)<=0:=by
  have a:=((p i hi).half rfl).last
  unfold g294
  clear * - a;omega
 have m:=Finset.sum_le_sum localBound
 simpa only [Finset.sum_const_zero] using m
private theorem base283 {c:Tag} (o:Orders c A v x):(∑ i ∈ A,g283 (v i))<=0:=by
 apply Finset.sum_nonpos
 intro i hi
 obtain ⟨_,r,_⟩:=(o.atSite i hi).cell
 have d:=r.data
 have:=d.site
 have:=d.leading
 have:=d.middle
 have:=d.source
 have:=d.factor
 unfold g283
 omega
/-- For every previously priced ticket the caller supplies the positive
payment direction. Only tickets used on the selected route are queried. -/
inductive Ticket where
 | pay_CrossEF71_1
 | pay_NewTail711_3
 | pay_P6Cross74x2
 | pay_global_0_1
 | pay_j_uDfw_1
 | pay_hard_uDfw
 | pay_global_4_0
 | pay_global_2_0
 | pay_CrossEF71
 | pay_CrossPlan433
 | pay_CrossQA71
 | pay_NativePlaceNonflatRatioCost6407
 | pay_ThinTotal69
 | pay_clip_uDf6_1
 | pay_BlockCrossExtraMoments501
 | pay_clip_u3hi63_0_1
 | pay_clip_uAQG_0_1
 | pay_clip_u3lo63_1_1
 | pay_BetaKernelZeroMiddleProfile
 | pay_CrossLo63
 | pay_CrossNq63
 | pay_FourthCostLemmas52
 | pay_CrossPlan434
 | pay_CrossNr63
 | pay_clip_uAQK_0_0
 | pay_CrossPlan431
 | pay_CrossPlan435
 | pay_MuTail72
 | pay_CrossEF71_2
 | pay_CrossPb63
 | pay_clip_u3hi63_0_0
 | pay_clip_uAQG_1_1
 | pay_CrossFour68
 | pay_CrossFour73
 | pay_CrossPlan432
 | pay_CrossPlus73
 | pay_41
 | pay_MuTail72_1
 | pay_63
 | pay_CrossEven73
 | pay_GroupOfCrossPlan430
 | pay_NewTail713
 | pay_TailFinish65
 | pay_fit_uDf3_1_2
 | pay_deep_uDf3_2
 | pay_deep_uDf3_25
 | pay_deep_uDf3_60
 | pay_deep_uDgM_160
 | pay_fit_uDgP_0_2_local
 | pay_deep_uDgM_25
 | pay_deep_uDgM_60
 | pay_fit_uDgM_1_2
 | pay_fit_nearM0_0_2_local
 | pay_fit_nearM0_0_25_local
 | pay_fit_uDgM_0_2_local
 | pay_fit_nearM0_1_2
 | pay_fit_nearM0_0_2
 | pay_fit_nearM0_0_25
 | pay_j_uDgM_1
 | pay_fit_nearM0_1_25
 | pay_CrossEighth64_1
 | pay_TwinPayment64
 | pay_clip_uAQF_0_1
 | pay_CrossMu63
 | pay_CrossResidue64
 | pay_fit_uDgE_1_25
 | pay_fit_uDgL_1_2
 | pay_j_uDgh_0
 | pay_full_fy
 | pay_j_uDfy_1
def ScalarMiss (x:P6NewSharp77.Counts):Ticket->Prop
 | .pay_CrossEF71_1 => 100000000*x.t+((-96330547)*x.v+((-17130455)*x.z+(192752603*x.n+(96311776*x.m+((-57034)*x.e)))))<=27210548828190
 | .pay_NewTail711_3 => 100000000*x.t+((-109502119)*x.v+((-7578458)*x.z+(239264474*x.n+(119617315*x.m+(3349991*x.e)))))<=29445201807896
 | .pay_P6Cross74x2 => 100000000*x.t+((-110058909)*x.v+((-9166354)*x.z+(231626653*x.n+(115798851*x.m+(1937463*x.e)))))<=28830782222384
 | .pay_global_0_1 => 100000000*x.t+((-120783535)*x.v+((-8604190)*x.z+(236514613*x.n+(118245558*x.m+(901*x.e+(14959478*x.U+(13577263*x.D)))))))<=29306863272647
 | .pay_j_uDfw_1 => (((-2020)*x.v+((-2938)*x.z+((-2020)*x.n+((-2020)*x.m+((-1966)*x.e)))) < -417232289)\/((-1)*x.t+((-2020)*x.v+((-2937)*x.z+((-2020)*x.n+((-2020)*x.m+((-1966)*x.e))))) < -417232290)\/(100000000*x.t+((-95704541)*x.v+((-17365960)*x.z+(191140651*x.n+(95479787*x.m+((-112539)*x.e)))))<=27167841261904))
 | .pay_hard_uDfw => (((-2106)*x.v+((-3077)*x.z+((-2106)*x.n+((-2106)*x.m+((-2052)*x.e)))) < -422177446)\/((-1)*x.t+((-2106)*x.v+((-3076)*x.z+((-2106)*x.n+((-2106)*x.m+((-2052)*x.e))))) < -422177447)\/(50000000*x.t+((-47860776)*x.v+((-8696995)*x.z+(95576913*x.n+(47742461*x.m+((-59229)*x.e)))))<=13583280603568))
 | .pay_global_4_0 => (((-1)*x.U < -286500)\/((-860)*x.v+((-2500)*x.z+((-1960)*x.n+((-1960)*x.m+((-1960)*x.e+(1340*x.U))))) < -768938919)\/((-1)*x.t+((-860)*x.v+((-2499)*x.z+((-1960)*x.n+((-1960)*x.m+((-1960)*x.e+(1340*x.U)))))) < -768938920)\/(100000000*x.t+((-105002456)*x.v+((-12894507)*x.z+(212408058*x.n+(106183596*x.m+(384*x.e+(10799320*x.U))))))<=27894684991544))
 | .pay_global_2_0 => (((-1)*x.U < -286500)\/((-2106)*x.v+((-3077)*x.z+((-2106)*x.n+((-2106)*x.m+((-2106)*x.e+(700*x.U))))) < -422177446)\/((-1)*x.t+((-2106)*x.v+((-3076)*x.z+((-2106)*x.n+((-2106)*x.m+((-2106)*x.e+(700*x.U)))))) < -422177447)\/(100000000*x.t+((-95721641)*x.v+((-17394714)*x.z+(191154450*x.n+(95485308*x.m+((-140053)*x.e+(6264546*x.U))))))<=27174473491494))
 | .pay_CrossEF71 => 100000000*x.t+((-99098231)*x.v+((-16415829)*x.z+(198386635*x.n+(99168767*x.m+(1052*x.e)))))<=27355629278825
 | .pay_CrossPlan433 => 100000000*x.t+((-112645912)*x.v+((-10922012)*x.z+(228083626*x.n+(114029824*x.m+(5963*x.e)))))<=28433821173053
 | .pay_CrossQA71 => 100000000*x.t+((-111897774)*x.v+((-11611941)*x.z+(224220766*x.n+(112093643*x.m+(6771*x.e)))))<=28256158352033
 | .pay_NativePlaceNonflatRatioCost6407 => 100000000*x.t+((-115990465)*x.v+((-11296765)*x.z+(227735768*x.n+(113851811*x.m+(6732*x.e)))))<=28404358456737
 | .pay_ThinTotal69 => 100000000*x.t+((-107084527)*x.v+((-12903755)*x.z+(213758822*x.n+(106861078*x.m+(5799*x.e)))))<=27895651920759
 | .pay_clip_uDf6_1 => 100000000*x.t+((-114798627)*x.v+((-9437488)*x.z+(237351757*x.n+(118662782*x.m+(1274037*x.e)))))<=28924427228401
 | .pay_BlockCrossExtraMoments501 => 100000000*x.t+((-112407938)*x.v+((-9892003)*x.z+(231683899*x.n+(115827908*x.m+(9033*x.e)))))<=28655155017808
 | .pay_clip_u3hi63_0_1 => 100000000*x.t+((-112936466)*x.v+((-8907706)*x.z+(236549813*x.n+(118266410*x.m+(354*x.e)))))<=28960794310320
 | .pay_clip_uAQG_0_1 => 100000000*x.t+((-116465413)*x.v+((-8216340)*x.z+(244547734*x.n+(122264114*x.m+(210*x.e)))))<=29405676653515
 | .pay_clip_u3lo63_1_1 => 100000000*x.t+((-117163823)*x.v+((-8669950)*x.z+(243544596*x.n+(121761756*x.m+(200*x.e)))))<=29317404125788
 | .pay_BetaKernelZeroMiddleProfile => 100000000*x.t+((-114777845)*x.v+((-7258767)*x.z+(247836639*x.n+(123907275*x.m+(2799273*x.e)))))<=29738868836266
 | .pay_CrossLo63 => 100000000*x.t+((-114844448)*x.v+((-7639660)*x.z+(245471170*x.n+(122724966*x.m+(11161*x.e)))))<=29537038699553
 | .pay_CrossNq63 => 100000000*x.t+((-113505676)*x.v+((-7962275)*x.z+(242253986*x.n+(121115862*x.m+(11113*x.e)))))<=29336476836494
 | .pay_FourthCostLemmas52 => 100000000*x.t+((-111873156)*x.v+((-6390118)*x.z+(250095062*x.n+(125037175*x.m+(15036*x.e)))))<=30108032247747
 | .pay_CrossPlan434 => 100000000*x.t+((-112598167)*x.v+((-10808222)*x.z+(228443551*x.n+(114206426*x.m+(7649*x.e)))))<=28452972054957
 | .pay_CrossNr63 => 100000000*x.t+((-112365360)*x.v+((-8822649)*x.z+(236443205*x.n+(118208729*x.m+(10746*x.e)))))<=28974574794916
 | .pay_clip_uAQK_0_0 => 100000000*x.t+((-114164903)*x.v+((-8483458)*x.z+(240471686*x.n+(120222981*x.m+(2006201*x.e)))))<=29170935222333
 | .pay_CrossPlan431 => 100000000*x.t+((-108422379)*x.v+((-13281893)*x.z+(217775753*x.n+(108868020*x.m+(4450*x.e)))))<=27988386140716
 | .pay_CrossPlan435 => 100000000*x.t+((-111324451)*x.v+((-10541928)*x.z+(227636240*x.n+(113804170*x.m+(7848*x.e)))))<=28459469616374
 | .pay_MuTail72 => 100000000*x.t+((-110495313)*x.v+((-9620797)*x.z+(230568392*x.n+(115272263*x.m+(227*x.e)))))<=28689249790156
 | .pay_CrossEF71_2 => 100000000*x.t+((-102644240)*x.v+((-14554074)*x.z+(206224016*x.n+(103087036*x.m+(4259*x.e)))))<=27611093253197
 | .pay_CrossPb63 => 100000000*x.t+((-117190489)*x.v+((-6916892)*x.z+(253003302*x.n+(126491233*x.m+(12241*x.e)))))<=30147385086043
 | .pay_clip_u3hi63_0_0 => 100000000*x.t+((-112940078)*x.v+((-8903165)*x.z+(236574053*x.n+(118278538*x.m+(354*x.e)))))<=28962372453112
 | .pay_clip_uAQG_1_1 => 100000000*x.t+((-116540010)*x.v+((-8199541)*x.z+(244723195*x.n+(122351754*x.m+(205*x.e)))))<=29417922863166
 | .pay_CrossFour68 => 100000000*x.t+((-110870855)*x.v+((-9709207)*x.z+(230397910*x.n+(115185023*x.m+(9754*x.e)))))<=28665707887747
 | .pay_CrossFour73 => 100000000*x.t+((-110065081)*x.v+((-9932674)*x.z+(228473269*x.n+(114222381*x.m+(9621*x.e)))))<=28593096706359
 | .pay_CrossPlan432 => 100000000*x.t+((-110192577)*x.v+((-10968671)*x.z+(224469470*x.n+(112221967*x.m+(6724*x.e)))))<=28333181477026
 | .pay_CrossPlus73 => 100000000*x.t+((-109300709)*x.v+((-9001939)*x.z+(231445844*x.n+(115710013*x.m+(11101*x.e)))))<=28884973485887
 | .pay_41 => 100000000*x.t+((-121042665)*x.v+(255700725*x.n+(127841514*x.m+(819*x.e))))<=31731199638881
 | .pay_MuTail72_1 => 100000000*x.t+((-106904585)*x.v+((-9587880)*x.z+(225457845*x.n+(112717040*x.m+(245*x.e)))))<=28743400352673
 | .pay_63 => 100000000*x.t+((-118654826)*x.v+(253282445*x.n+(126631962*x.m+(858*x.e))))<=31768833630448
 | .pay_CrossEven73 => 100000000*x.t+((-108253746)*x.v+((-12429906)*x.z+(215209610*x.n+(107586953*x.m+(6619*x.e)))))<=27981487895810
 | .pay_GroupOfCrossPlan430 => 100000000*x.t+((-109983254)*x.v+((-6804610)*x.z+(244862491*x.n+(122421809*x.m+(13025*x.e)))))<=29815093491733
 | .pay_NewTail713 => 100000000*x.t+((-111038898)*x.v+((-6869076)*x.z+(245718061*x.n+(122844946*x.m+(3914907*x.e)))))<=29798443291794
 | .pay_TailFinish65 => 100000000*x.t+((-100902295)*x.v+((-4780657)*x.z+(253722706*x.n+(126847765*x.m+(8615041*x.e)))))<=31348008787848
 | .pay_fit_uDf3_1_2 => (((-2178)*x.v+((-3232)*x.z+((-2178)*x.n+((-2178)*x.m+((-2178)*x.e)))) < -459668285)\/((-1)*x.t+((-2178)*x.v+((-3231)*x.z+((-2178)*x.n+((-2178)*x.m+((-2178)*x.e))))) < -459668286)\/(100000000*x.t+((-113595069)*x.v+((-10913153)*x.z+(227271713*x.n+(113622445*x.m+(185*x.e)))))<=28403629823473))
 | .pay_deep_uDf3_2 => (((-2132)*x.v+((-3144)*x.z+((-2132)*x.n+((-2132)*x.m+((-1592)*x.e)))) < -463093513)\/((-1)*x.t+((-2132)*x.v+((-3143)*x.z+((-2132)*x.n+((-2132)*x.m+((-1592)*x.e))))) < -463093514)\/(100000000*x.t+((-114266637)*x.v+((-10613501)*x.z+(228615098*x.n+(114294186*x.m+(951315*x.e)))))<=28477825146952))
 | .pay_deep_uDf3_25 => (((-1066)*x.v+((-1572)*x.z+((-1066)*x.n+((-1066)*x.m+((-796)*x.e)))) < -243605369)\/((-1)*x.t+((-2132)*x.v+((-3143)*x.z+((-2132)*x.n+((-2132)*x.m+((-1592)*x.e))))) < -487210739)\/(100000000*x.t+((-114444308)*x.v+((-10630004)*x.z+(228970564*x.n+(114471899*x.m+(926085*x.e)))))<=28487478081034))
 | .pay_deep_uDf3_60 => (((-2132)*x.v+((-3144)*x.z+((-2132)*x.n+((-2132)*x.m+((-1592)*x.e)))) < -523910863)\/((-1)*x.t+((-2132)*x.v+((-3143)*x.z+((-2132)*x.n+((-2132)*x.m+((-1592)*x.e))))) < -523910864)\/(100000000*x.t+((-114715737)*x.v+((-10655216)*x.z+(229513611*x.n+(114743390*x.m+(887541*x.e)))))<=28504519341958))
 | .pay_deep_uDgM_160 => (((-1964)*x.v+((-2568)*x.z+((-1964)*x.n+((-1964)*x.m+((-1492)*x.e)))) < -809653777)\/((-1)*x.t+((-1964)*x.v+((-2567)*x.z+((-1964)*x.n+((-1964)*x.m+((-1492)*x.e))))) < -809653778)\/(100000000*x.t+((-113066633)*x.v+((-10914667)*x.z+(226235880*x.n+(113101049*x.m+(862563*x.e)))))<=28378848318742))
 | .pay_fit_uDgP_0_2_local => (((-1)*x.v < -95500)\/((-1)*x.e < -286500)\/((-1)*x.t < -427000)\/((-1)*x.t+(2*x.v+((-4)*x.n+((-2)*x.m))) < -320420)\/((-2402)*x.v+((-3142)*x.z+((-2402)*x.n+((-2402)*x.m+((-2402)*x.e)))) < -810066733)\/((-1)*x.t+((-2402)*x.v+((-3141)*x.z+((-2402)*x.n+((-2402)*x.m+((-2402)*x.e))))) < -810066734)\/(100000000*x.t+((-113351330)*x.v+((-10216094)*x.z+(226781255*x.n+(113377721*x.m+(193*x.e)))))<=28510225472061))
 | .pay_deep_uDgM_25 => (((-491)*x.v+((-642)*x.z+((-491)*x.n+((-491)*x.m+((-373)*x.e)))) < -167024038)\/((-1)*x.t+((-1964)*x.v+((-2567)*x.z+((-1964)*x.n+((-1964)*x.m+((-1492)*x.e))))) < -668096153)\/(100000000*x.t+((-111784175)*x.v+((-10790864)*x.z+(223669814*x.n+(111818210*x.m+(1061290*x.e)))))<=28360855604362))
 | .pay_deep_uDgM_60 => (((-1964)*x.v+((-2568)*x.z+((-1964)*x.n+((-1964)*x.m+((-1492)*x.e)))) < -704796277)\/((-1)*x.t+((-1964)*x.v+((-2567)*x.z+((-1964)*x.n+((-1964)*x.m+((-1492)*x.e))))) < -704796278)\/(100000000*x.t+((-112113861)*x.v+((-10822691)*x.z+(224329481*x.n+(112147994*x.m+(1010202*x.e)))))<=28359456777305))
 | .pay_fit_uDgM_1_2 => (((-2266)*x.v+((-2989)*x.z+((-2266)*x.n+((-2266)*x.m+((-2266)*x.e)))) < -727023371)\/((-1)*x.t+((-2266)*x.v+((-2988)*x.z+((-2266)*x.n+((-2266)*x.m+((-2266)*x.e))))) < -727023372)\/(100000000*x.t+((-110946641)*x.v+((-11059684)*x.z+(221982603*x.n+(110976594*x.m+(179*x.e)))))<=28288077204749))
 | .pay_fit_nearM0_0_2_local => (((-1)*x.v < -95500)\/((-1)*x.t < -427000)\/((-1)*x.e < -3000)\/((-2208)*x.v+((-2949)*x.z+((-2208)*x.n+((-2208)*x.m+((-1750)*x.e)))) < -660178005)\/((-1)*x.t+((-2208)*x.v+((-2948)*x.z+((-2208)*x.n+((-2208)*x.m+((-1750)*x.e))))) < -660178006)\/(100000000*x.t+((-109833246)*x.v+((-11459353)*x.z+(219760217*x.n+(109864649*x.m+(832499*x.e)))))<=28190889896387)\/((-1)*x.t+(2*x.v+((-4)*x.n+((-2)*x.m))) < -313920))
 | .pay_fit_nearM0_0_25_local => (((-1)*x.v < -95500)\/((-1)*x.t < -427000)\/(100000000*x.t+((-110029878)*x.v+((-11479871)*x.z+(220153647*x.n+(110061336*x.m+(806180*x.e)))))<=28188733153838)\/((-1)*x.e < -3000)\/((-2208)*x.v+((-2949)*x.z+((-2208)*x.n+((-2208)*x.m+((-1750)*x.e)))) < -684295230)\/((-1)*x.t+((-2208)*x.v+((-2948)*x.z+((-2208)*x.n+((-2208)*x.m+((-1750)*x.e))))) < -684295231)\/((-1)*x.t+(2*x.v+((-4)*x.n+((-2)*x.m))) < -313920))
 | .pay_fit_uDgM_0_2_local => (((-1)*x.v < -95500)\/((-1)*x.e < -286500)\/((-1)*x.t < -427000)\/((-2418)*x.v+((-3195)*x.z+((-2418)*x.n+((-2418)*x.m+((-2418)*x.e)))) < -767426840)\/((-1)*x.t+(2*x.v+((-4)*x.n+((-2)*x.m))) < -315420)\/((-1)*x.t+((-2418)*x.v+((-3194)*x.z+((-2418)*x.n+((-2418)*x.m+((-2418)*x.e))))) < -767426841)\/(100000000*x.t+((-110929548)*x.v+((-11063063)*x.z+(221942755*x.n+(110957626*x.m+(191*x.e)))))<=28286634878271))
 | .pay_fit_nearM0_1_2 => (((-1988)*x.v+((-2658)*x.z+((-1988)*x.n+((-1988)*x.m+((-1566)*x.e)))) < -591166485)\/((-1)*x.t+((-1988)*x.v+((-2657)*x.z+((-1988)*x.n+((-1988)*x.m+((-1566)*x.e))))) < -591166486)\/(100000000*x.t+((-109840074)*x.v+((-11458786)*x.z+(219784242*x.n+(109874990*x.m+(831473*x.e)))))<=28195195698880))
 | .pay_fit_nearM0_0_2 => (((-2208)*x.v+((-2949)*x.z+((-2208)*x.n+((-2208)*x.m+((-1750)*x.e)))) < -660178005)\/((-1)*x.t+((-2208)*x.v+((-2948)*x.z+((-2208)*x.n+((-2208)*x.m+((-1750)*x.e))))) < -660178006)\/(100000000*x.t+((-109833441)*x.v+((-11459700)*x.z+(219760922*x.n+(109865055*x.m+(831527*x.e)))))<=28195164871614))
 | .pay_fit_nearM0_0_25 => (((-2208)*x.v+((-2949)*x.z+((-2208)*x.n+((-2208)*x.m+((-1750)*x.e)))) < -684295230)\/((-1)*x.t+((-2208)*x.v+((-2948)*x.z+((-2208)*x.n+((-2208)*x.m+((-1750)*x.e))))) < -684295231)\/(100000000*x.t+((-110030072)*x.v+((-11480219)*x.z+(220154350*x.n+(110061741*x.m+(805207*x.e)))))<=28193009171313))
 | .pay_j_uDgM_1 => (((-2404)*x.v+((-3214)*x.z+((-2404)*x.n+((-2404)*x.m+((-2404)*x.e)))) < -714422077)\/((-1)*x.t+((-2404)*x.v+((-3213)*x.z+((-2404)*x.n+((-2404)*x.m+((-2404)*x.e))))) < -714422078)\/(100000000*x.t+((-110041476)*x.v+((-11385892)*x.z+(220168577*x.n+(110070225*x.m+(207*x.e)))))<=28208855920096))
 | .pay_fit_nearM0_1_25 => (((-994)*x.v+((-1329)*x.z+((-994)*x.n+((-994)*x.m+((-783)*x.e)))) < -307641855)\/((-1)*x.t+((-1988)*x.v+((-2657)*x.z+((-1988)*x.n+((-1988)*x.m+((-1566)*x.e))))) < -615283711)\/(50000000*x.t+((-55029137)*x.v+((-5740775)*x.z+(110110423*x.n+(55046629*x.m+(400790*x.e)))))<=14096467681350))
 | .pay_CrossEighth64_1 => 100000000*x.t+((-106700468)*x.v+((-7312345)*x.z+(237497728*x.n+(118731276*x.m+((-149928)*x.e)))))<=29650851035673
 | .pay_TwinPayment64 => 100000000*x.t+((-102907819)*x.v+((-5445134)*x.z+(248561660*x.n+(124267880*x.m+(7089769*x.e)))))<=30788038233721
 | .pay_clip_uAQF_0_1 => 100000000*x.t+((-109033178)*x.v+((-8039611)*x.z+(235875336*x.n+(117925567*x.m+(2941105*x.e)))))<=29258495920543
 | .pay_CrossMu63 => 100000000*x.t+((-111463662)*x.v+((-8599892)*x.z+(236333372*x.n+(118153694*x.m+(11637*x.e)))))<=29031895606084
 | .pay_CrossResidue64 => 100000000*x.t+((-111305912)*x.v+((-9053546)*x.z+(234047879*x.n+(117010894*x.m+(10555*x.e)))))<=28875233978192
 | .pay_fit_uDgE_1_25 => (((-406)*x.v+((-3043)*x.z+((-2396)*x.n+((-2396)*x.m+((-2396)*x.e)))) < -900402076)\/((-1)*x.t+((-406)*x.v+((-3042)*x.z+((-2396)*x.n+((-2396)*x.m+((-2396)*x.e))))) < -900402077)\/(100000000*x.t+((-109248851)*x.v+((-10076341)*x.z+(227022523*x.n+(113498112*x.m+(186*x.e)))))<=28547569010223))
 | .pay_fit_uDgL_1_2 => (((-2422)*x.v+((-3164)*x.z+((-2422)*x.n+((-2422)*x.m+((-2422)*x.e)))) < -839531393)\/((-1)*x.t+((-2422)*x.v+((-3163)*x.z+((-2422)*x.n+((-2422)*x.m+((-2422)*x.e))))) < -839531394)\/(100000000*x.t+((-113564197)*x.v+((-10193517)*x.z+(227206286*x.n+(113590357*x.m+(196*x.e)))))<=28518624645602))
 | .pay_j_uDgh_0 => (((-2054)*x.v+((-3094)*x.z+((-2054)*x.n+((-2054)*x.m+((-2054)*x.e)))) < -316510147)\/((-1)*x.t+((-2054)*x.v+((-3093)*x.z+((-2054)*x.n+((-2054)*x.m+((-2054)*x.e))))) < -316510148)\/(100000000*x.t+((-106082479)*x.v+((-13531604)*x.z+(212270449*x.n+(106117826*x.m+(184*x.e)))))<=27803768252905))
 | .pay_full_fy => (((-1642)*x.v+((-2407)*x.z+((-1842)*x.n+((-1842)*x.m+((-1794)*x.e)))) < -709786233)\/((-1)*x.t+((-1642)*x.v+((-2406)*x.z+((-1842)*x.n+((-1842)*x.m+((-1794)*x.e))))) < -709786234)\/(100000000*x.t+((-98472842)*x.v+((-16024970)*x.z+(197324915*x.n+(98635906*x.m+(33544*x.e)))))<=27354573089381))
 | .pay_j_uDfy_1 => (((-2282)*x.v+((-3117)*x.z+((-2282)*x.n+((-2282)*x.m+((-2130)*x.e)))) < -679285088)\/((-1)*x.t+((-2282)*x.v+((-3116)*x.z+((-2282)*x.n+((-2282)*x.m+((-2130)*x.e))))) < -679285089)\/(100000000*x.t+((-101101089)*x.v+((-14987575)*x.z+(202318298*x.n+(101140044*x.m+(112067*x.e)))))<=27513928213780))
def Miss (x:Point):=ScalarMiss (P6NewSharp77.wallCounts x)
/-- One implication for each of the existing scalar price rows. Neither the
    native flag nor the support or local orders are parameters of this bundle. -/
def AllPrices (b:P6NewSharp77.Inputs):Prop:=
 ∀ t:Ticket,¬ ScalarMiss b.counts t->b.Paid
theorem AllPrices.atPoint {b:P6NewSharp77.Inputs} {x:Point}
 (prices:AllPrices b) (eq:b.counts=P6NewSharp77.wallCounts x) :
 ∀ t,¬ Miss x t->b.Paid:=by
 intro t n
 apply prices t
 rw [eq]
 exact n
def Prices (x:Point) (paid:Prop):Route->Prop
 | .uDfw => (¬ Miss x .pay_CrossEF71_1->paid)/\
  (¬ Miss x .pay_NewTail711_3->paid)/\
  (¬ Miss x .pay_P6Cross74x2->paid)/\
  (¬ Miss x .pay_global_0_1->paid)/\
  (¬ Miss x .pay_j_uDfw_1->paid)/\
  (¬ Miss x .pay_hard_uDfw->paid)/\
  (¬ Miss x .pay_global_4_0->paid)/\
  (¬ Miss x .pay_global_2_0->paid)
 | .uDgi => (¬ Miss x .pay_CrossEF71->paid)/\
  (¬ Miss x .pay_CrossEF71_1->paid)/\
  (¬ Miss x .pay_global_0_1->paid)
 | .uDgj => (¬ Miss x .pay_CrossPlan433->paid)/\
  (¬ Miss x .pay_CrossQA71->paid)/\
  (¬ Miss x .pay_NativePlaceNonflatRatioCost6407->paid)/\
  (¬ Miss x .pay_ThinTotal69->paid)/\
  (¬ Miss x .pay_clip_uDf6_1->paid)
 | .uDfz => (¬ Miss x .pay_BlockCrossExtraMoments501->paid)/\
  (¬ Miss x .pay_clip_u3hi63_0_1->paid)/\
  (¬ Miss x .pay_global_0_1->paid)
 | .uDf0 => (¬ Miss x .pay_clip_uDf6_1->paid)/\
  (¬ Miss x .pay_clip_uAQG_0_1->paid)/\
  (¬ Miss x .pay_clip_u3lo63_1_1->paid)
 | .uDgW => (¬ Miss x .pay_BetaKernelZeroMiddleProfile->paid)/\
  (¬ Miss x .pay_CrossLo63->paid)/\
  (¬ Miss x .pay_CrossNq63->paid)/\
  (¬ Miss x .pay_FourthCostLemmas52->paid)
 | .uDgX => (¬ Miss x .pay_CrossPlan434->paid)/\
  (¬ Miss x .pay_clip_uDf6_1->paid)
 | .uDgY => (¬ Miss x .pay_BlockCrossExtraMoments501->paid)/\
  (¬ Miss x .pay_CrossNr63->paid)
 | .uDgZ => (¬ Miss x .pay_CrossNq63->paid)/\
  (¬ Miss x .pay_CrossNr63->paid)/\
  (¬ Miss x .pay_clip_uAQK_0_0->paid)/\
  (¬ Miss x .pay_clip_uAQG_0_1->paid)
 | .uDga => (¬ Miss x .pay_BlockCrossExtraMoments501->paid)/\
  (¬ Miss x .pay_CrossNq63->paid)/\
  (¬ Miss x .pay_CrossNr63->paid)/\
  (¬ Miss x .pay_clip_uDf6_1->paid)/\
  (¬ Miss x .pay_clip_uAQK_0_0->paid)
 | .uDgb => (¬ Miss x .pay_CrossNq63->paid)/\
  (¬ Miss x .pay_CrossNr63->paid)/\
  (¬ Miss x .pay_CrossPlan431->paid)/\
  (¬ Miss x .pay_CrossPlan434->paid)/\
  (¬ Miss x .pay_CrossPlan435->paid)/\
  (¬ Miss x .pay_clip_uAQK_0_0->paid)
 | .uDgc => (¬ Miss x .pay_CrossNq63->paid)/\
  (¬ Miss x .pay_CrossNr63->paid)/\
  (¬ Miss x .pay_CrossPlan431->paid)/\
  (¬ Miss x .pay_CrossPlan434->paid)/\
  (¬ Miss x .pay_CrossPlan435->paid)/\
  (¬ Miss x .pay_clip_uAQK_0_0->paid)
 | .uDgd => (¬ Miss x .pay_BlockCrossExtraMoments501->paid)/\
  (¬ Miss x .pay_CrossPlan435->paid)/\
  (¬ Miss x .pay_MuTail72->paid)
 | .uDge => (¬ Miss x .pay_BlockCrossExtraMoments501->paid)/\
  (¬ Miss x .pay_CrossPlan435->paid)/\
  (¬ Miss x .pay_MuTail72->paid)
 | .uDgf => (¬ Miss x .pay_CrossEF71_1->paid)/\
  (¬ Miss x .pay_CrossEF71_2->paid)/\
  (¬ Miss x .pay_global_0_1->paid)
 | .uDf4 => (¬ Miss x .pay_CrossNq63->paid)/\
  (¬ Miss x .pay_CrossNr63->paid)/\
  (¬ Miss x .pay_CrossPb63->paid)/\
  (¬ Miss x .pay_clip_uAQK_0_0->paid)/\
  (¬ Miss x .pay_clip_u3hi63_0_0->paid)
 | .uDf5 => (¬ Miss x .pay_CrossPb63->paid)/\
  (¬ Miss x .pay_clip_uAQG_1_1->paid)
 | .uDf7 => (¬ Miss x .pay_CrossFour68->paid)/\
  (¬ Miss x .pay_CrossFour73->paid)/\
  (¬ Miss x .pay_CrossPlan432->paid)/\
  (¬ Miss x .pay_MuTail72->paid)
 | .uDf8 => (¬ Miss x .pay_CrossPlus73->paid)/\
  (¬ Miss x .pay_P6Cross74x2->paid)/\
  (¬ Miss x .pay_41->paid)
 | .uDf9 => (¬ Miss x .pay_CrossPlus73->paid)/\
  (¬ Miss x .pay_MuTail72_1->paid)/\
  (¬ Miss x .pay_63->paid)/\
  (¬ Miss x .pay_global_0_1->paid)
 | .uDgA => (¬ Miss x .pay_CrossPlus73->paid)/\
  (¬ Miss x .pay_41->paid)
 | .uDgB => (¬ Miss x .pay_CrossEF71_2->paid)/\
  (¬ Miss x .pay_CrossFour73->paid)
 | .uDgG => (¬ Miss x .pay_CrossPlus73->paid)/\
  (¬ Miss x .pay_P6Cross74x2->paid)/\
  (¬ Miss x .pay_41->paid)
 | .uDgI => (¬ Miss x .pay_CrossEven73->paid)/\
  (¬ Miss x .pay_CrossPlan432->paid)/\
  (¬ Miss x .pay_P6Cross74x2->paid)
 | .uDgK => (¬ Miss x .pay_CrossFour73->paid)/\
  (¬ Miss x .pay_CrossPlan432->paid)/\
  (¬ Miss x .pay_MuTail72->paid)
 | .uDgN => (¬ Miss x .pay_CrossFour73->paid)/\
  (¬ Miss x .pay_CrossPlus73->paid)/\
  (¬ Miss x .pay_P6Cross74x2->paid)/\
  (¬ Miss x .pay_global_0_1->paid)
 | .uDgO => (¬ Miss x .pay_CrossEven73->paid)/\
  (¬ Miss x .pay_CrossPlan432->paid)
 | .uDgU => (¬ Miss x .pay_BlockCrossExtraMoments501->paid)/\
  (¬ Miss x .pay_CrossPlan434->paid)/\
  (¬ Miss x .pay_CrossPlan435->paid)
 | .uDgV => (¬ Miss x .pay_FourthCostLemmas52->paid)/\
  (¬ Miss x .pay_GroupOfCrossPlan430->paid)/\
  (¬ Miss x .pay_NewTail713->paid)
 | .uDf3 => (¬ Miss x .pay_TailFinish65->paid)/\
  (¬ Miss x .pay_clip_uDf6_1->paid)/\
  (¬ Miss x .pay_fit_uDf3_1_2->paid)/\
  (¬ Miss x .pay_deep_uDf3_2->paid)/\
  (¬ Miss x .pay_deep_uDf3_25->paid)/\
  (¬ Miss x .pay_deep_uDf3_60->paid)/\
  (¬ Miss x .pay_deep_uDgM_160->paid)
 | .uDgM => (¬ Miss x .pay_CrossEven73->paid)/\
  (¬ Miss x .pay_CrossFour73->paid)/\
  (¬ Miss x .pay_CrossPlan432->paid)/\
  (¬ Miss x .pay_CrossPlus73->paid)/\
  (¬ Miss x .pay_MuTail72->paid)/\
  (¬ Miss x .pay_MuTail72_1->paid)/\
  (¬ Miss x .pay_P6Cross74x2->paid)/\
  (¬ Miss x .pay_TailFinish65->paid)/\
  (¬ Miss x .pay_fit_uDgP_0_2_local->paid)/\
  (¬ Miss x .pay_deep_uDgM_25->paid)/\
  (¬ Miss x .pay_deep_uDgM_60->paid)/\
  (¬ Miss x .pay_fit_uDgM_1_2->paid)/\
  (¬ Miss x .pay_fit_nearM0_0_2_local->paid)/\
  (¬ Miss x .pay_fit_nearM0_0_25_local->paid)/\
  (¬ Miss x .pay_fit_uDgM_0_2_local->paid)/\
  (¬ Miss x .pay_fit_nearM0_1_2->paid)/\
  (¬ Miss x .pay_fit_nearM0_0_2->paid)/\
  (¬ Miss x .pay_fit_nearM0_0_25->paid)
 | .uDgL => (¬ Miss x .pay_CrossEF71_2->paid)/\
  (¬ Miss x .pay_CrossEven73->paid)/\
  (¬ Miss x .pay_CrossFour73->paid)/\
  (¬ Miss x .pay_CrossPlan432->paid)/\
  (¬ Miss x .pay_P6Cross74x2->paid)/\
  (¬ Miss x .pay_ThinTotal69->paid)/\
  (¬ Miss x .pay_j_uDgM_1->paid)/\
  (¬ Miss x .pay_fit_nearM0_1_25->paid)/\
  (¬ Miss x .pay_deep_uDgM_25->paid)
 | .uDf1 => (¬ Miss x .pay_CrossPlan435->paid)
 | .uDf2 => (¬ Miss x .pay_CrossPlan435->paid)
 | .uDfx => (¬ Miss x .pay_CrossEF71_1->paid)/\
  (¬ Miss x .pay_global_0_1->paid)
 | .uDfy => (¬ Miss x .pay_CrossEF71_1->paid)/\
  (¬ Miss x .pay_global_0_1->paid)
 | .uDgg => (¬ Miss x .pay_CrossEF71_2->paid)/\
  (¬ Miss x .pay_ThinTotal69->paid)/\
  (¬ Miss x .pay_clip_uDf6_1->paid)
 | .uDf6 => (¬ Miss x .pay_CrossEighth64_1->paid)/\
  (¬ Miss x .pay_MuTail72_1->paid)/\
  (¬ Miss x .pay_TwinPayment64->paid)
 | .uDgC => (¬ Miss x .pay_P6Cross74x2->paid)/\
  (¬ Miss x .pay_41->paid)/\
  (¬ Miss x .pay_clip_uAQF_0_1->paid)
 | .uDgD => (¬ Miss x .pay_CrossPlan432->paid)/\
  (¬ Miss x .pay_P6Cross74x2->paid)/\
  (¬ Miss x .pay_ThinTotal69->paid)
 | .uDgE => (¬ Miss x .pay_CrossEven73->paid)/\
  (¬ Miss x .pay_CrossFour73->paid)/\
  (¬ Miss x .pay_CrossPlan432->paid)
 | .uDgF => (¬ Miss x .pay_CrossEven73->paid)/\
  (¬ Miss x .pay_CrossFour68->paid)/\
  (¬ Miss x .pay_CrossFour73->paid)/\
  (¬ Miss x .pay_CrossMu63->paid)/\
  (¬ Miss x .pay_CrossPlan432->paid)/\
  (¬ Miss x .pay_CrossResidue64->paid)
 | .uDgH => (¬ Miss x .pay_CrossFour68->paid)/\
  (¬ Miss x .pay_CrossFour73->paid)/\
  (¬ Miss x .pay_CrossNr63->paid)/\
  (¬ Miss x .pay_CrossResidue64->paid)
 | .uDgJ => (¬ Miss x .pay_CrossMu63->paid)/\
  (¬ Miss x .pay_CrossPlus73->paid)/\
  (¬ Miss x .pay_41->paid)
 | .uDgP => (¬ Miss x .pay_CrossFour73->paid)/\
  (¬ Miss x .pay_CrossPlan432->paid)/\
  (¬ Miss x .pay_P6Cross74x2->paid)/\
  (¬ Miss x .pay_fit_uDgE_1_25->paid)/\
  (¬ Miss x .pay_fit_uDgL_1_2->paid)
 | .uDgQ => (¬ Miss x .pay_CrossEF71_2->paid)/\
  (¬ Miss x .pay_CrossFour73->paid)/\
  (¬ Miss x .pay_MuTail72->paid)/\
  (¬ Miss x .pay_MuTail72_1->paid)
 | .uDgR => (¬ Miss x .pay_CrossEven73->paid)/\
  (¬ Miss x .pay_CrossFour73->paid)/\
  (¬ Miss x .pay_CrossPlan432->paid)
 | .uDgS => (¬ Miss x .pay_BlockCrossExtraMoments501->paid)/\
  (¬ Miss x .pay_MuTail72->paid)/\
  (¬ Miss x .pay_clip_u3hi63_0_1->paid)
 | .uDgT => (¬ Miss x .pay_CrossEven73->paid)/\
  (¬ Miss x .pay_CrossFour73->paid)/\
  (¬ Miss x .pay_CrossPlan432->paid)
 | .uDgh => (¬ Miss x .pay_CrossEF71_1->paid)/\
  (¬ Miss x .pay_CrossEF71_2->paid)/\
  (¬ Miss x .pay_CrossFour73->paid)/\
  (¬ Miss x .pay_NewTail711_3->paid)/\
  (¬ Miss x .pay_ThinTotal69->paid)/\
  (¬ Miss x .pay_global_0_1->paid)/\
  (¬ Miss x .pay_j_uDgh_0->paid)/\
  (¬ Miss x .pay_full_fy->paid)/\
  (¬ Miss x .pay_j_uDfy_1->paid)
private theorem failure {x:Point} {paid:Prop} {k:Ticket}
 (no : ¬ paid) (p : ¬ Miss x k->paid):Miss x k:=
 Classical.byContradiction (fun h => no (p h))
private theorem misseduDfw {x:Point} {paid:Prop} (p:Prices x paid .uDfw) (no : ¬ paid) :
 ujG.Wall77.uDfwUnpaid x:=by
 obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7⟩:=p
 exact ⟨⟨⟨failure no p0,failure no p1⟩,⟨failure no p2,failure no p3⟩⟩,⟨⟨failure no p4,failure no p5⟩,⟨failure no p6,failure no p7⟩⟩⟩
private theorem misseduDgi {x:Point} {paid:Prop} (p:Prices x paid .uDgi) (no : ¬ paid) :
 ujG.Wall77.uDgiUnpaid x:=by
 obtain ⟨p0,p1,p2⟩:=p
 exact ⟨failure no p0,⟨failure no p1,failure no p2⟩⟩
private theorem misseduDgj {x:Point} {paid:Prop} (p:Prices x paid .uDgj) (no : ¬ paid) :
 ujG.Wall77.uDgjUnpaid x:=by
 obtain ⟨p0,p1,p2,p3,p4⟩:=p
 exact ⟨⟨failure no p0,failure no p1⟩,⟨failure no p2,⟨failure no p3,failure no p4⟩⟩⟩
private theorem misseduDfz {x:Point} {paid:Prop} (p:Prices x paid .uDfz) (no : ¬ paid) :
 ujG.Wall77.uDfzUnpaid x:=by
 obtain ⟨p0,p1,p2⟩:=p
 exact ⟨failure no p0,⟨failure no p1,failure no p2⟩⟩
private theorem misseduDf0 {x:Point} {paid:Prop} (p:Prices x paid .uDf0) (no : ¬ paid) :
 ujG.Wall77.uDf0Unpaid x:=by
 obtain ⟨p0,p1,p2⟩:=p
 exact ⟨failure no p0,⟨failure no p1,failure no p2⟩⟩
private theorem misseduDgW {x:Point} {paid:Prop} (p:Prices x paid .uDgW) (no : ¬ paid) :
 ujG.Wall77.uDgWUnpaid x:=by
 obtain ⟨p0,p1,p2,p3⟩:=p
 exact ⟨⟨failure no p0,failure no p1⟩,⟨failure no p2,failure no p3⟩⟩
private theorem misseduDgX {x:Point} {paid:Prop} (p:Prices x paid .uDgX) (no : ¬ paid) :
 ujG.Wall77.uDgXUnpaid x:=by
 obtain ⟨p0,p1⟩:=p
 exact ⟨failure no p0,failure no p1⟩
private theorem misseduDgY {x:Point} {paid:Prop} (p:Prices x paid .uDgY) (no : ¬ paid) :
 ujG.Wall77.uDgYUnpaid x:=by
 obtain ⟨p0,p1⟩:=p
 exact ⟨failure no p0,failure no p1⟩
private theorem misseduDgZ {x:Point} {paid:Prop} (p:Prices x paid .uDgZ) (no : ¬ paid) :
 ujG.Wall77.uDgZUnpaid x:=by
 obtain ⟨p0,p1,p2,p3⟩:=p
 exact ⟨⟨failure no p0,failure no p1⟩,⟨failure no p2,failure no p3⟩⟩
private theorem misseduDga {x:Point} {paid:Prop} (p:Prices x paid .uDga) (no : ¬ paid) :
 ujG.Wall77.uDgaUnpaid x:=by
 obtain ⟨p0,p1,p2,p3,p4⟩:=p
 exact ⟨⟨failure no p0,failure no p1⟩,⟨failure no p2,⟨failure no p3,failure no p4⟩⟩⟩
private theorem misseduDgb {x:Point} {paid:Prop} (p:Prices x paid .uDgb) (no : ¬ paid) :
 ujG.Wall77.uDgbUnpaid x:=by
 obtain ⟨p0,p1,p2,p3,p4,p5⟩:=p
 exact ⟨⟨failure no p0,⟨failure no p1,failure no p2⟩⟩,⟨failure no p3,⟨failure no p4,failure no p5⟩⟩⟩
private theorem misseduDgc {x:Point} {paid:Prop} (p:Prices x paid .uDgc) (no : ¬ paid) :
 ujG.Wall77.uDgcUnpaid x:=by
 obtain ⟨p0,p1,p2,p3,p4,p5⟩:=p
 exact ⟨⟨failure no p0,⟨failure no p1,failure no p2⟩⟩,⟨failure no p3,⟨failure no p4,failure no p5⟩⟩⟩
private theorem misseduDgd {x:Point} {paid:Prop} (p:Prices x paid .uDgd) (no : ¬ paid) :
 ujG.Wall77.uDgdUnpaid x:=by
 obtain ⟨p0,p1,p2⟩:=p
 exact ⟨failure no p0,⟨failure no p1,failure no p2⟩⟩
private theorem misseduDge {x:Point} {paid:Prop} (p:Prices x paid .uDge) (no : ¬ paid) :
 ujG.Wall77.uDgeUnpaid x:=by
 obtain ⟨p0,p1,p2⟩:=p
 exact ⟨failure no p0,⟨failure no p1,failure no p2⟩⟩
private theorem misseduDgf {x:Point} {paid:Prop} (p:Prices x paid .uDgf) (no : ¬ paid) :
 ujG.Wall77.uDgfUnpaid x:=by
 obtain ⟨p0,p1,p2⟩:=p
 exact ⟨failure no p0,⟨failure no p1,failure no p2⟩⟩
private theorem misseduDf4 {x:Point} {paid:Prop} (p:Prices x paid .uDf4) (no : ¬ paid) :
 ujG.Wall77.uDf4Unpaid x:=by
 obtain ⟨p0,p1,p2,p3,p4⟩:=p
 exact ⟨⟨failure no p0,failure no p1⟩,⟨failure no p2,⟨failure no p3,failure no p4⟩⟩⟩
private theorem misseduDf5 {x:Point} {paid:Prop} (p:Prices x paid .uDf5) (no : ¬ paid) :
 ujG.Wall77.uDf5Unpaid x:=by
 obtain ⟨p0,p1⟩:=p
 exact ⟨failure no p0,failure no p1⟩
private theorem misseduDf7 {x:Point} {paid:Prop} (p:Prices x paid .uDf7) (no : ¬ paid) :
 ujG.Wall77.uDf7Unpaid x:=by
 obtain ⟨p0,p1,p2,p3⟩:=p
 exact ⟨⟨failure no p0,failure no p1⟩,⟨failure no p2,failure no p3⟩⟩
private theorem misseduDf8 {x:Point} {paid:Prop} (p:Prices x paid .uDf8) (no : ¬ paid) :
 ujG.Wall77.uDf8Unpaid x:=by
 obtain ⟨p0,p1,p2⟩:=p
 exact ⟨failure no p0,⟨failure no p1,failure no p2⟩⟩
private theorem misseduDf9 {x:Point} {paid:Prop} (p:Prices x paid .uDf9) (no : ¬ paid) :
 ujG.Wall77.uDf9Unpaid x:=by
 obtain ⟨p0,p1,p2,p3⟩:=p
 exact ⟨⟨failure no p0,failure no p1⟩,⟨failure no p2,failure no p3⟩⟩
private theorem misseduDgA {x:Point} {paid:Prop} (p:Prices x paid .uDgA) (no : ¬ paid) :
 ujG.Wall77.uDgAUnpaid x:=by
 obtain ⟨p0,p1⟩:=p
 exact ⟨failure no p0,failure no p1⟩
private theorem misseduDgB {x:Point} {paid:Prop} (p:Prices x paid .uDgB) (no : ¬ paid) :
 ujG.Wall77.uDgBUnpaid x:=by
 obtain ⟨p0,p1⟩:=p
 exact ⟨failure no p0,failure no p1⟩
private theorem misseduDgG {x:Point} {paid:Prop} (p:Prices x paid .uDgG) (no : ¬ paid) :
 ujG.Wall77.uDgGUnpaid x:=by
 obtain ⟨p0,p1,p2⟩:=p
 exact ⟨failure no p0,⟨failure no p1,failure no p2⟩⟩
private theorem misseduDgI {x:Point} {paid:Prop} (p:Prices x paid .uDgI) (no : ¬ paid) :
 ujG.Wall77.uDgIUnpaid x:=by
 obtain ⟨p0,p1,p2⟩:=p
 exact ⟨failure no p0,⟨failure no p1,failure no p2⟩⟩
private theorem misseduDgK {x:Point} {paid:Prop} (p:Prices x paid .uDgK) (no : ¬ paid) :
 ujG.Wall77.uDgKUnpaid x:=by
 obtain ⟨p0,p1,p2⟩:=p
 exact ⟨failure no p0,⟨failure no p1,failure no p2⟩⟩
private theorem misseduDgN {x:Point} {paid:Prop} (p:Prices x paid .uDgN) (no : ¬ paid) :
 ujG.Wall77.uDgNUnpaid x:=by
 obtain ⟨p0,p1,p2,p3⟩:=p
 exact ⟨⟨failure no p0,failure no p1⟩,⟨failure no p2,failure no p3⟩⟩
private theorem misseduDgO {x:Point} {paid:Prop} (p:Prices x paid .uDgO) (no : ¬ paid) :
 ujG.Wall77.uDgOUnpaid x:=by
 obtain ⟨p0,p1⟩:=p
 exact ⟨failure no p0,failure no p1⟩
private theorem misseduDgU {x:Point} {paid:Prop} (p:Prices x paid .uDgU) (no : ¬ paid) :
 ujG.Wall77.uDgUUnpaid x:=by
 obtain ⟨p0,p1,p2⟩:=p
 exact ⟨failure no p0,⟨failure no p1,failure no p2⟩⟩
private theorem misseduDgV {x:Point} {paid:Prop} (p:Prices x paid .uDgV) (no : ¬ paid) :
 ujG.Wall77.uDgVUnpaid x:=by
 obtain ⟨p0,p1,p2⟩:=p
 exact ⟨failure no p0,⟨failure no p1,failure no p2⟩⟩
private theorem misseduDf3 {x:Point} {paid:Prop} (p:Prices x paid .uDf3) (no : ¬ paid) :
 ujG.Wall77.uDf3Unpaid x:=by
 obtain ⟨p0,p1,p2,p3,p4,p5,p6⟩:=p
 exact ⟨⟨failure no p0,⟨failure no p1,failure no p2⟩⟩,⟨⟨failure no p3,failure no p4⟩,⟨failure no p5,failure no p6⟩⟩⟩
private theorem misseduDgM {x:Point} {paid:Prop} (p:Prices x paid .uDgM) (no : ¬ paid) :
 ujG.Wall77.uDgMUnpaid x:=by
 obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17⟩:=p
 exact ⟨⟨⟨⟨failure no p0,failure no p1⟩,⟨failure no p2,failure no p3⟩⟩,⟨⟨failure no p4,failure no p5⟩,⟨failure no p6,⟨failure no p7,failure no p8⟩⟩⟩⟩,⟨⟨⟨failure no p9,failure no p10⟩,⟨failure no p11,failure no p12⟩⟩,⟨⟨failure no p13,failure no p14⟩,⟨failure no p15,⟨failure no p16,failure no p17⟩⟩⟩⟩⟩
private theorem misseduDgL {x:Point} {paid:Prop} (p:Prices x paid .uDgL) (no : ¬ paid) :
 ujG.Wall77.uDgLUnpaid x:=by
 obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8⟩:=p
 exact ⟨⟨⟨failure no p0,failure no p1⟩,⟨failure no p2,failure no p3⟩⟩,⟨⟨failure no p4,failure no p5⟩,⟨failure no p6,⟨failure no p7,failure no p8⟩⟩⟩⟩
private theorem misseduDf1 {x:Point} {paid:Prop} (p:Prices x paid .uDf1) (no : ¬ paid) :
 ujG.Wall77.uDf1Unpaid x:=by
 exact failure no p
private theorem misseduDf2 {x:Point} {paid:Prop} (p:Prices x paid .uDf2) (no : ¬ paid) :
 ujG.Wall77.uDf2Unpaid x:=by
 exact failure no p
private theorem misseduDfx {x:Point} {paid:Prop} (p:Prices x paid .uDfx) (no : ¬ paid) :
 ujG.Wall77.uDfxUnpaid x:=by
 obtain ⟨p0,p1⟩:=p
 exact ⟨failure no p0,failure no p1⟩
private theorem misseduDfy {x:Point} {paid:Prop} (p:Prices x paid .uDfy) (no : ¬ paid) :
 ujG.Wall77.uDfyUnpaid x:=by
 obtain ⟨p0,p1⟩:=p
 exact ⟨failure no p0,failure no p1⟩
private theorem misseduDgg {x:Point} {paid:Prop} (p:Prices x paid .uDgg) (no : ¬ paid) :
 ujG.Wall77.uDggUnpaid x:=by
 obtain ⟨p0,p1,p2⟩:=p
 exact ⟨failure no p0,⟨failure no p1,failure no p2⟩⟩
private theorem misseduDf6 {x:Point} {paid:Prop} (p:Prices x paid .uDf6) (no : ¬ paid) :
 ujG.Wall77.uDf6Unpaid x:=by
 obtain ⟨p0,p1,p2⟩:=p
 exact ⟨failure no p0,⟨failure no p1,failure no p2⟩⟩
private theorem misseduDgC {x:Point} {paid:Prop} (p:Prices x paid .uDgC) (no : ¬ paid) :
 ujG.Wall77.uDgCUnpaid x:=by
 obtain ⟨p0,p1,p2⟩:=p
 exact ⟨failure no p0,⟨failure no p1,failure no p2⟩⟩
private theorem misseduDgD {x:Point} {paid:Prop} (p:Prices x paid .uDgD) (no : ¬ paid) :
 ujG.Wall77.uDgDUnpaid x:=by
 obtain ⟨p0,p1,p2⟩:=p
 exact ⟨failure no p0,⟨failure no p1,failure no p2⟩⟩
private theorem misseduDgE {x:Point} {paid:Prop} (p:Prices x paid .uDgE) (no : ¬ paid) :
 ujG.Wall77.uDgEUnpaid x:=by
 obtain ⟨p0,p1,p2⟩:=p
 exact ⟨failure no p0,⟨failure no p1,failure no p2⟩⟩
private theorem misseduDgF {x:Point} {paid:Prop} (p:Prices x paid .uDgF) (no : ¬ paid) :
 ujG.Wall77.uDgFUnpaid x:=by
 obtain ⟨p0,p1,p2,p3,p4,p5⟩:=p
 exact ⟨⟨failure no p0,⟨failure no p1,failure no p2⟩⟩,⟨failure no p3,⟨failure no p4,failure no p5⟩⟩⟩
private theorem misseduDgH {x:Point} {paid:Prop} (p:Prices x paid .uDgH) (no : ¬ paid) :
 ujG.Wall77.uDgHUnpaid x:=by
 obtain ⟨p0,p1,p2,p3⟩:=p
 exact ⟨⟨failure no p0,failure no p1⟩,⟨failure no p2,failure no p3⟩⟩
private theorem misseduDgJ {x:Point} {paid:Prop} (p:Prices x paid .uDgJ) (no : ¬ paid) :
 ujG.Wall77.uDgJUnpaid x:=by
 obtain ⟨p0,p1,p2⟩:=p
 exact ⟨failure no p0,⟨failure no p1,failure no p2⟩⟩
private theorem misseduDgP {x:Point} {paid:Prop} (p:Prices x paid .uDgP) (no : ¬ paid) :
 ujG.Wall77.uDgPUnpaid x:=by
 obtain ⟨p0,p1,p2,p3,p4⟩:=p
 exact ⟨⟨failure no p0,failure no p1⟩,⟨failure no p2,⟨failure no p3,failure no p4⟩⟩⟩
private theorem misseduDgQ {x:Point} {paid:Prop} (p:Prices x paid .uDgQ) (no : ¬ paid) :
 ujG.Wall77.uDgQUnpaid x:=by
 obtain ⟨p0,p1,p2,p3⟩:=p
 exact ⟨⟨failure no p0,failure no p1⟩,⟨failure no p2,failure no p3⟩⟩
private theorem misseduDgR {x:Point} {paid:Prop} (p:Prices x paid .uDgR) (no : ¬ paid) :
 ujG.Wall77.uDgRUnpaid x:=by
 obtain ⟨p0,p1,p2⟩:=p
 exact ⟨failure no p0,⟨failure no p1,failure no p2⟩⟩
private theorem misseduDgS {x:Point} {paid:Prop} (p:Prices x paid .uDgS) (no : ¬ paid) :
 ujG.Wall77.uDgSUnpaid x:=by
 obtain ⟨p0,p1,p2⟩:=p
 exact ⟨failure no p0,⟨failure no p1,failure no p2⟩⟩
private theorem misseduDgT {x:Point} {paid:Prop} (p:Prices x paid .uDgT) (no : ¬ paid) :
 ujG.Wall77.uDgTUnpaid x:=by
 obtain ⟨p0,p1,p2⟩:=p
 exact ⟨failure no p0,⟨failure no p1,failure no p2⟩⟩
private theorem misseduDgh {x:Point} {paid:Prop} (p:Prices x paid .uDgh) (no : ¬ paid) :
 ujG.Wall77.uDghBasePrices x:=by
 obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8⟩:=p
 exact ⟨⟨⟨failure no p0,failure no p1⟩,⟨failure no p2,failure no p3⟩⟩,⟨⟨failure no p4,failure no p5⟩,⟨failure no p6,⟨failure no p7,failure no p8⟩⟩⟩⟩
structure Charges (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 paid:4*((∑ i ∈ A,(v i).Pay)+x.r)<=x.b
 sec:(∑ i ∈ A,(v i).sec)<=x.u+(∑ i ∈ A,(v i).bb)
structure uDfwData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g17cap:(∑ i ∈ A,g17 (v i))<=0
 g18cap:(∑ i ∈ A,g18 (v i))<=0
 g20cap:(∑ i ∈ A,g20 (v i))<=0
 g26cap:(∑ i ∈ A,g26 (v i))<=0
 g30cap:(∑ i ∈ A,g30 (v i))<=0
 g31cap:(∑ i ∈ A,g31 (v i))<=0
 g32cap:(∑ i ∈ A,g32 (v i))<=0
 g33cap:(∑ i ∈ A,g33 (v i))<=0
structure uDgiData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g49cap:(∑ i ∈ A,g49 (v i))<=3+(x.u-(x.fo-x.d)/2)
 g50cap:(∑ i ∈ A,g50 (v i))<=9+3*(x.u-(x.fo-x.d)/2)
 g51cap:(∑ i ∈ A,g51 (v i))<=3+(x.u-(x.fo-x.d)/2)
structure uDgjData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g56cap:(∑ i ∈ A,g56 (v i))<=0
 g57cap:(∑ i ∈ A,g57 (v i))<=0
 g58cap:(∑ i ∈ A,g58 (v i))<=0
structure uDfzData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g68cap:(∑ i ∈ A,g68 (v i))<=7*(x.b-4*x.r)
 g69cap:(∑ i ∈ A,g69 (v i))<=3*(x.b-4*x.r)+8*(x.u-(x.fo-x.d)/2)
 g70cap:(∑ i ∈ A,g70 (v i))<=3*(x.b-4*x.r)+8*(x.u-(x.fo-x.d)/2)
structure uDf0Data (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g75cap:(∑ i ∈ A,g75 (v i))<=(x.b-4*x.r)
 g76cap:(∑ i ∈ A,g76 (v i))<=(x.b-4*x.r)
 g79cap:(∑ i ∈ A,g79 (v i))<=0
structure uDgWData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g82cap:(∑ i ∈ A,g82 (v i))<=(x.b-4*x.r)
 g83cap:(∑ i ∈ A,g83 (v i))<=5*(x.b-4*x.r)
 g85cap:(∑ i ∈ A,g85 (v i))<=(x.b-4*x.r)
structure uDgXData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g90cap:(∑ i ∈ A,g90 (v i))<=(x.b-4*x.r)
 g91cap:(∑ i ∈ A,g91 (v i))<=(x.b-4*x.r)
 g92cap:(∑ i ∈ A,g92 (v i))<=3*(x.b-4*x.r)
structure uDgYData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g94cap:(∑ i ∈ A,g94 (v i))<=(x.b-4*x.r)
 g95cap:(∑ i ∈ A,g95 (v i))<=(x.b-4*x.r)
 g92cap:(∑ i ∈ A,g92 (v i))<=3*(x.b-4*x.r)
 g90cap:(∑ i ∈ A,g90 (v i))<=(x.b-4*x.r)
structure uDgZData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g97cap:(∑ i ∈ A,g97 (v i))<=(x.b-4*x.r)
 g98cap:(∑ i ∈ A,g98 (v i))<=(x.b-4*x.r)
 g99cap:(∑ i ∈ A,g99 (v i))<=14*(x.b-4*x.r)
 g100cap:(∑ i ∈ A,g100 (v i))<=0
 g101cap:(∑ i ∈ A,g101 (v i))<=(x.b-4*x.r)
 g104cap:(∑ i ∈ A,g104 (v i))<=0
 g105cap:(∑ i ∈ A,g105 (v i))<=0
 g106cap:(∑ i ∈ A,g106 (v i))<=0
 g107cap:(∑ i ∈ A,g107 (v i))<=0
 g108cap:(∑ i ∈ A,g108 (v i))<=0
structure uDgaData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g98cap:(∑ i ∈ A,g98 (v i))<=(x.b-4*x.r)
 g110cap:(∑ i ∈ A,g110 (v i))<=2*(x.b-4*x.r)
 g99cap:(∑ i ∈ A,g99 (v i))<=14*(x.b-4*x.r)
 g111cap:(∑ i ∈ A,g111 (v i))<=12*(x.u-(x.fo-x.d)/2)
 g112cap:(∑ i ∈ A,g112 (v i))<=14*(x.u-(x.fo-x.d)/2)
 product:524288+x.o-x.j<=x.k+2*(x.p-x.v)\/1048576<=4*(x.p-x.v)+x.k+2*(x.r+x.j+x.u-x.y)
 g104cap:(∑ i ∈ A,g104 (v i))<=0
 g105cap:(∑ i ∈ A,g105 (v i))<=0
 g106cap:(∑ i ∈ A,g106 (v i))<=0
 g108cap:(∑ i ∈ A,g108 (v i))<=0
structure uDgbData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g115cap:(∑ i ∈ A,g115 (v i))<=2*(x.u-(x.fo-x.d)/2)
 g116cap:(∑ i ∈ A,g116 (v i))<=0
 g117cap:(∑ i ∈ A,g117 (v i))<=1
 g119cap:(∑ i ∈ A,g119 (v i))<=0
structure uDgcData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g115cap:(∑ i ∈ A,g115 (v i))<=2*(x.u-(x.fo-x.d)/2)
 g116cap:(∑ i ∈ A,g116 (v i))<=0
 g117cap:(∑ i ∈ A,g117 (v i))<=1
 g119cap:(∑ i ∈ A,g119 (v i))<=0
structure uDgdData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g115cap:(∑ i ∈ A,g115 (v i))<=2*(x.u-(x.fo-x.d)/2)
 g122cap:(∑ i ∈ A,g122 (v i))<=2*(x.u-(x.fo-x.d)/2)
 g119cap:(∑ i ∈ A,g119 (v i))<=0
structure uDgeData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g115cap:(∑ i ∈ A,g115 (v i))<=2*(x.u-(x.fo-x.d)/2)
 g122cap:(∑ i ∈ A,g122 (v i))<=2*(x.u-(x.fo-x.d)/2)
 g119cap:(∑ i ∈ A,g119 (v i))<=0
structure uDgfData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g124cap:(∑ i ∈ A,g124 (v i))<=4*(x.u-(x.fo-x.d)/2)
 g126cap:(∑ i ∈ A,g126 (v i))<=0
structure uDf4Data (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g129cap:(∑ i ∈ A,g129 (v i))<=0
 g130cap:(∑ i ∈ A,g130 (v i))<=0
 g131cap:(∑ i ∈ A,g131 (v i))<=0
structure uDf5Data (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g138cap:(∑ i ∈ A,g138 (v i))<=(x.b-4*x.r)
structure uDf7Data (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g143cap:(∑ i ∈ A,g143 (v i))<=46*(x.u-(x.fo-x.d)/2)
 g146cap:(∑ i ∈ A,g146 (v i))<=0
structure uDf8Data (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g150cap:(∑ i ∈ A,g150 (v i))<=0
 g151cap:(∑ i ∈ A,g151 (v i))<=0
 g152cap:(∑ i ∈ A,g152 (v i))<=0
structure uDf9Data (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g155cap:(∑ i ∈ A,g155 (v i))<=24*(x.u-(x.fo-x.d)/2)
structure uDgAData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g158cap:(∑ i ∈ A,g158 (v i))<=0
 g152cap:(∑ i ∈ A,g152 (v i))<=0
 g159cap:(∑ i ∈ A,g159 (v i))<=0
structure uDgBData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g161cap:(∑ i ∈ A,g161 (v i))<=38*(x.u-(x.fo-x.d)/2)
 g162cap:(∑ i ∈ A,g162 (v i))<=0
structure uDgGData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g163cap:(∑ i ∈ A,g163 (v i))<=(x.b-4*x.r)
 g164cap:(∑ i ∈ A,g164 (v i))<=0
 g165cap:(∑ i ∈ A,g165 (v i))<=0
 g166cap:(∑ i ∈ A,g166 (v i))<=(x.b-4*x.r)
 g167cap:(∑ i ∈ A,g167 (v i))<=0
structure uDgIData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g168cap:(∑ i ∈ A,g168 (v i))<=(x.b-4*x.r)
 g169cap:(∑ i ∈ A,g169 (v i))<=(x.b-4*x.r)
structure uDgKData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g171cap:(∑ i ∈ A,g171 (v i))<=24*(x.u-(x.fo-x.d)/2)
 g172cap:(∑ i ∈ A,g172 (v i))<=0
 g173cap:(∑ i ∈ A,g173 (v i))<=0
structure uDgNData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g174cap:(∑ i ∈ A,g174 (v i))<=0
 g175cap:(∑ i ∈ A,g175 (v i))<=544*(x.u-(x.fo-x.d)/2)
 g176cap:(∑ i ∈ A,g176 (v i))<=4*(x.u-(x.fo-x.d)/2)
 g177cap:(∑ i ∈ A,g177 (v i))<=20*(x.u-(x.fo-x.d)/2)
 g178cap:(∑ i ∈ A,g178 (v i))<=0
 g172cap:(∑ i ∈ A,g172 (v i))<=0
structure uDgOData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g179cap:(∑ i ∈ A,g179 (v i))<=16*(x.b-4*x.r)
structure uDgUData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g180cap:(∑ i ∈ A,g180 (v i))<=0
 g181cap:(∑ i ∈ A,g181 (v i))<=0
 g182cap:(∑ i ∈ A,g182 (v i))<=(x.b-4*x.r)
 g183cap:(∑ i ∈ A,g183 (v i))<=0
structure uDgVData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g184cap:(∑ i ∈ A,g184 (v i))<=0
 g185cap:(∑ i ∈ A,g185 (v i))<=0
 g186cap:(∑ i ∈ A,g186 (v i))<=0
structure uDf3Data (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g189cap:(∑ i ∈ A,g189 (v i))<=84+3*(x.b-4*x.r)
 g190cap:(∑ i ∈ A,g190 (v i))<=28+(x.b-4*x.r)
 g191cap:(∑ i ∈ A,g191 (v i))<=0
 g194cap:(∑ i ∈ A,g194 (v i))<=28+(x.b-4*x.r)
structure uDgMData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g174cap:(∑ i ∈ A,g174 (v i))<=0
 g203cap:(∑ i ∈ A,g203 (v i))<=6*(x.u-(x.fo-x.d)/2)
 leading:let a:=x.a+x.h+2*x.fo;let b:=3*x.j+4*x.y;let d:=2*x.j+2*x.P;(a=b/\d<=a)\/(b=d/\a<=b)\/(a=d/\b<=a)
 g207cap:(∑ i ∈ A,g207 (v i))<=0
 g208cap:(∑ i ∈ A,g208 (v i))<=0
 g172cap:(∑ i ∈ A,g172 (v i))<=0
structure uDgLData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g219cap:(∑ i ∈ A,g219 (v i))<=20*(x.b-4*x.r)
 g220cap:(∑ i ∈ A,g220 (v i))<=3*(x.b-4*x.r)
 g207cap:(∑ i ∈ A,g207 (v i))<=0
 g173cap:(∑ i ∈ A,g173 (v i))<=0
 poles:let a:=1048576+2*x.o+x.d-x.fo-x.e;let b:=1048576-2*x.r+2*x.y+x.d-x.P;a<=2*x.Zz\/b<=2*x.Zz\/a=b
structure uDf1Data (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g224cap:(∑ i ∈ A,g224 (v i))<=28+(x.b-4*x.r)
 g225cap:(∑ i ∈ A,g225 (v i))<=84+3*(x.b-4*x.r)
 g226cap:(∑ i ∈ A,g226 (v i))<=0
 q21 : ∀ i ∈ A,Q21Extra (v i)
structure uDf2Data (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g228cap:(∑ i ∈ A,g228 (v i))<=28+(x.b-4*x.r)
 g229cap:(∑ i ∈ A,g229 (v i))<=812+29*(x.b-4*x.r)
 g226cap:(∑ i ∈ A,g226 (v i))<=0
 q21 : ∀ i ∈ A,Q21Extra (v i)
structure uDfxData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g17cap:(∑ i ∈ A,g17 (v i))<=0
 g230cap:(∑ i ∈ A,g230 (v i))<=14+2*(x.u-(x.fo-x.d)/2)
 g231cap:(∑ i ∈ A,g231 (v i))<=7+(x.u-(x.fo-x.d)/2)
 q22 : ∀ i ∈ A,Q22Extra (v i)
structure uDfyData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g30cap:(∑ i ∈ A,g30 (v i))<=0
 g235cap:(∑ i ∈ A,g235 (v i))<=0
 g17cap:(∑ i ∈ A,g17 (v i))<=0
 q23 : ∀ i ∈ A,Q23Extra (v i)
 q24 : ∀ i ∈ A,Q24Extra (v i)
structure uDggData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g237cap:(∑ i ∈ A,g237 (v i))<=0
 g238cap:(∑ i ∈ A,g238 (v i))<=3+(x.u-(x.fo-x.d)/2)
structure uDf6Data (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 q26 : ∀ i ∈ A,Q26Extra (v i)
structure uDgCData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g243cap:(∑ i ∈ A,g243 (v i))<=0
 g244cap:(∑ i ∈ A,g244 (v i))<=0
 q27 : ∀ i ∈ A,Q27Extra (v i)
structure uDgDData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g247cap:(∑ i ∈ A,g247 (v i))<=6*(x.u-(x.fo-x.d)/2)
 g248cap:(∑ i ∈ A,g248 (v i))<=6*(x.u-(x.fo-x.d)/2)
 g249cap:(∑ i ∈ A,g249 (v i))<=0
 g146cap:(∑ i ∈ A,g146 (v i))<=0
structure uDgEData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g251cap:(∑ i ∈ A,g251 (v i))<=(x.b-4*x.r)
 g252cap:(∑ i ∈ A,g252 (v i))<=0
 g253cap:(∑ i ∈ A,g253 (v i))<=6*(x.u-(x.fo-x.d)/2)
 q29 : ∀ i ∈ A,Q29Extra (v i)
structure uDgFData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g255cap:(∑ i ∈ A,g255 (v i))<=0
 g169cap:(∑ i ∈ A,g169 (v i))<=(x.b-4*x.r)
 g256cap:(∑ i ∈ A,g256 (v i))<=0
 g257cap:(∑ i ∈ A,g257 (v i))<=(x.b-4*x.r)
 g258cap:(∑ i ∈ A,g258 (v i))<=0
 g259cap:(∑ i ∈ A,g259 (v i))<=9*(x.b-4*x.r)
 poles:let a:=1048576+2*x.o+x.d-x.fo-x.e;let b:=1048576-2*x.r+2*x.y+x.d-x.P;a<=2*x.Zz\/b<=2*x.Zz\/a=b
 q30 : ∀ i ∈ A,Q30Extra (v i)
structure uDgHData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g264cap:(∑ i ∈ A,g264 (v i))<=(x.b-4*x.r)
 g256cap:(∑ i ∈ A,g256 (v i))<=0
 g257cap:(∑ i ∈ A,g257 (v i))<=(x.b-4*x.r)
 g258cap:(∑ i ∈ A,g258 (v i))<=0
 g259cap:(∑ i ∈ A,g259 (v i))<=9*(x.b-4*x.r)
 q31 : ∀ i ∈ A,Q31Extra (v i)
structure uDgJData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g168cap:(∑ i ∈ A,g168 (v i))<=(x.b-4*x.r)
 g253cap:(∑ i ∈ A,g253 (v i))<=6*(x.u-(x.fo-x.d)/2)
 g266cap:(∑ i ∈ A,g266 (v i))<=2*(x.u-(x.fo-x.d)/2)
 q32 : ∀ i ∈ A,Q32Extra (v i)
structure uDgPData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g268cap:(∑ i ∈ A,g268 (v i))<=0
 g207cap:(∑ i ∈ A,g207 (v i))<=0
 poles:let a:=1048576+2*x.o+x.d-x.fo-x.e;let b:=1048576-2*x.r+2*x.y+x.d-x.P;a<=2*x.Zz\/b<=2*x.Zz\/a=b
 q33 : ∀ i ∈ A,Q33Extra (v i)
structure uDgQData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g272cap:(∑ i ∈ A,g272 (v i))<=0
 g273cap:(∑ i ∈ A,g273 (v i))<=3*(x.b-4*x.r)
 g274cap:(∑ i ∈ A,g274 (v i))<=(x.b-4*x.r)
 g207cap:(∑ i ∈ A,g207 (v i))<=0
 g208cap:(∑ i ∈ A,g208 (v i))<=0
 q34 : ∀ i ∈ A,Q34Extra (v i)
structure uDgRData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g272cap:(∑ i ∈ A,g272 (v i))<=0
 g273cap:(∑ i ∈ A,g273 (v i))<=3*(x.b-4*x.r)
 poles:let a:=1048576+2*x.o+x.d-x.fo-x.e;let b:=1048576-2*x.r+2*x.y+x.d-x.P;a<=2*x.Zz\/b<=2*x.Zz\/a=b
 q36 : ∀ i ∈ A,Q36Extra (v i)
structure uDgSData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g278cap:(∑ i ∈ A,g278 (v i))<=0
 g273cap:(∑ i ∈ A,g273 (v i))<=3*(x.b-4*x.r)
 g279cap:(∑ i ∈ A,g279 (v i))<=8*(x.u-(x.fo-x.d)/2)
 g272cap:(∑ i ∈ A,g272 (v i))<=0
 g280cap:(∑ i ∈ A,g280 (v i))<=0
 poles:let a:=1048576+2*x.o+x.d-x.fo-x.e;let b:=1048576-2*x.r+2*x.y+x.d-x.P;a<=2*x.Zz\/b<=2*x.Zz\/a=b
structure uDgTData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g281cap:(∑ i ∈ A,g281 (v i))<=2*(x.b-4*x.r)
 g282cap:(∑ i ∈ A,g282 (v i))<=3*(x.b-4*x.r)
 g278cap:(∑ i ∈ A,g278 (v i))<=0
 poles:let a:=1048576+2*x.o+x.d-x.fo-x.e;let b:=1048576-2*x.r+2*x.y+x.d-x.P;a<=2*x.Zz\/b<=2*x.Zz\/a=b
 q39 : ∀ i ∈ A,Q39Extra (v i)
structure uDghData (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 q03 : ∀ i ∈ A,HalfStep (v i)
def Branch (A:Finset ι) (v : ι->Site) (x:Point):Route->Prop
 | .uDfw => uDfwData A v x
 | .uDgi => uDgiData A v x
 | .uDgj => uDgjData A v x
 | .uDfz => uDfzData A v x
 | .uDf0 => uDf0Data A v x
 | .uDgW => uDgWData A v x
 | .uDgX => uDgXData A v x
 | .uDgY => uDgYData A v x
 | .uDgZ => uDgZData A v x
 | .uDga => uDgaData A v x
 | .uDgb => uDgbData A v x
 | .uDgc => uDgcData A v x
 | .uDgd => uDgdData A v x
 | .uDge => uDgeData A v x
 | .uDgf => uDgfData A v x
 | .uDf4 => uDf4Data A v x
 | .uDf5 => uDf5Data A v x
 | .uDf7 => uDf7Data A v x
 | .uDf8 => uDf8Data A v x
 | .uDf9 => uDf9Data A v x
 | .uDgA => uDgAData A v x
 | .uDgB => uDgBData A v x
 | .uDgG => uDgGData A v x
 | .uDgI => uDgIData A v x
 | .uDgK => uDgKData A v x
 | .uDgN => uDgNData A v x
 | .uDgO => uDgOData A v x
 | .uDgU => uDgUData A v x
 | .uDgV => uDgVData A v x
 | .uDf3 => uDf3Data A v x
 | .uDgM => uDgMData A v x
 | .uDgL => uDgLData A v x
 | .uDf1 => uDf1Data A v x
 | .uDf2 => uDf2Data A v x
 | .uDfx => uDfxData A v x
 | .uDfy => uDfyData A v x
 | .uDgg => uDggData A v x
 | .uDf6 => uDf6Data A v x
 | .uDgC => uDgCData A v x
 | .uDgD => uDgDData A v x
 | .uDgE => uDgEData A v x
 | .uDgF => uDgFData A v x
 | .uDgH => uDgHData A v x
 | .uDgJ => uDgJData A v x
 | .uDgP => uDgPData A v x
 | .uDgQ => uDgQData A v x
 | .uDgR => uDgRData A v x
 | .uDgS => uDgSData A v x
 | .uDgT => uDgTData A v x
 | .uDgh => uDghData A v x
private theorem closeuDfw (o:Orders .eight A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .eight (v i)) (f:Frame x) (h:Caps .eight x) (z:Zero x) (b:uDfwData A v x)
 {paid:Prop} (p:Prices x paid .uDfw) (no : ¬ paid):False:=by
 have rt:=countRows o t
 have a:ujG.Wall77.uDfwNative x:=
  ⟨⟨⟨⟨⟨row0 f,
   row1 f⟩,
   ⟨row2 f,
   row3 f⟩⟩,
   ⟨⟨row4 f,
   row5 f⟩,
   ⟨row6 f,
   ⟨row7 f,
   row8 f⟩⟩⟩⟩,
   ⟨⟨⟨row9 f,
   row10 f⟩,
   ⟨row11 f,
   ⟨row12 f,
   row13 f⟩⟩⟩,
   ⟨⟨row14 f z,
   row15 f z⟩,
   ⟨row16 f z,
   ⟨row17 o f b.g17cap,
   row18 o f b.g18cap⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨row19 f,
   row20 o f b.g20cap⟩,
   ⟨row21 f,
   ⟨row22 f,
   row23 f⟩⟩⟩,
   ⟨⟨row24 f,
   row25 f z⟩,
   ⟨row26 o f b.g26cap,
   ⟨row27 f rt,
   row28 f⟩⟩⟩⟩,
   ⟨⟨⟨row29 f,
   row30 o f b.g30cap⟩,
   ⟨row31 o f b.g31cap,
   ⟨row32 o f b.g32cap,
   row33 o f b.g33cap⟩⟩⟩,
   ⟨⟨row34 f.distance,
   row35 f⟩,
   ⟨row36 f rt,
   ⟨row37 f rt,
   row38 f rt⟩⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDfw x a True.intro (misseduDfw p no)
private theorem closeuDgi (o:Orders .hb A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .hb (v i)) (f:Frame x) (h:Caps .hb x) (z:Zero x) (b:uDgiData A v x)
 {paid:Prop} (p:Prices x paid .uDgi) (no : ¬ paid):False:=by
 have rt:=countRows o t
 have a:ujG.Wall77.uDgiNative x:=
  ⟨⟨⟨⟨row1 f,
   row2 f⟩,
   ⟨row3 f,
   row6 f⟩⟩,
   ⟨⟨row7 f,
   row47 f⟩,
   ⟨row9 f,
   ⟨row10 f,
   row48 f⟩⟩⟩⟩,
   ⟨⟨⟨row12 f,
   row19 f⟩,
   ⟨row49 o f b.g49cap,
   ⟨row50 o f b.g50cap,
   row51 o f b.g51cap⟩⟩⟩,
   ⟨⟨row52 h,
   row29 f⟩,
   ⟨row36 f rt,
   ⟨row37 f rt,
   row38 f rt⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDgi x a True.intro (misseduDgi p no)
private theorem closeuDgj (o:Orders .tilt A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .tilt (v i)) (f:Frame x) (h:Caps .tilt x) (z:Zero x) (b:uDgjData A v x)
 {paid:Prop} (p:Prices x paid .uDgj) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDgjNative x:=
  ⟨⟨⟨⟨row54 f,
   ⟨row55 f,
   row1 f⟩⟩,
   ⟨⟨row2 f,
   row3 f⟩,
   ⟨row5 f,
   row6 f⟩⟩⟩,
   ⟨⟨row7 f,
   ⟨row47 f,
   row13 f⟩⟩,
   ⟨⟨row19 f,
   row15 f z⟩,
   ⟨row16 f z,
   row56 o f b.g56cap⟩⟩⟩⟩,
   ⟨⟨⟨row57 o f b.g57cap,
   ⟨row58 o f b.g58cap,
   row59 f⟩⟩,
   ⟨⟨row8 f,
   row9 f⟩,
   ⟨row10 f,
   row22 f⟩⟩⟩,
   ⟨⟨row23 f,
   ⟨row60 f,
   row61 f⟩⟩,
   ⟨⟨row11 f,
   row28 f⟩,
   ⟨row29 f,
   row34 f.distance⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDgj x a True.intro (misseduDgj p no)
private theorem closeuDfz (o:Orders .ea A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .ea (v i)) (f:Frame x) (h:Caps .ea x) (z:Zero x) (b:uDfzData A v x)
 {paid:Prop} (p:Prices x paid .uDfz) (no : ¬ paid):False:=by
 have rt:=countRows o t
 have a:ujG.Wall77.uDfzNative x:=
  ⟨⟨⟨⟨row54 f,
   row1 f⟩,
   ⟨row2 f,
   ⟨row3 f,
   row5 f⟩⟩⟩,
   ⟨⟨row59 f,
   row6 f⟩,
   ⟨row7 f,
   ⟨row8 f,
   row10 f⟩⟩⟩⟩,
   ⟨⟨⟨row12 f,
   row19 f⟩,
   ⟨row67 f z,
   ⟨row68 o f b.g68cap,
   row69 o f b.g69cap⟩⟩⟩,
   ⟨⟨row70 o f b.g70cap,
   ⟨row16 f z,
   row22 f⟩⟩,
   ⟨row71 f,
   ⟨row37 f rt,
   row72 f rt⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDfz x a True.intro (misseduDfz p no)
private theorem closeuDf0 (o:Orders .eb A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .eb (v i)) (f:Frame x) (h:Caps .eb x) (z:Zero x) (b:uDf0Data A v x)
 {paid:Prop} (p:Prices x paid .uDf0) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDf0Native x:=
  ⟨⟨⟨⟨row54 f,
   row1 f⟩,
   ⟨row2 f,
   ⟨row3 f,
   row5 f⟩⟩⟩,
   ⟨⟨row7 f,
   ⟨row9 f,
   row10 f⟩⟩,
   ⟨row12 f,
   ⟨row13 f,
   row15 f z⟩⟩⟩⟩,
   ⟨⟨⟨row16 f z,
   ⟨row75 o f b.g75cap,
   row76 o f b.g76cap⟩⟩,
   ⟨row11 f,
   ⟨row8 f,
   row59 f⟩⟩⟩,
   ⟨⟨row67 f z,
   ⟨row22 f,
   row29 f⟩⟩,
   ⟨row77_eb h,
   ⟨row78 f,
   row79 o f b.g79cap⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDf0 x a True.intro (misseduDf0 p no)
private theorem closeuDgW (o:Orders .pa A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .pa (v i)) (f:Frame x) (h:Caps .pa x) (z:Zero x) (b:uDgWData A v x)
 {paid:Prop} (p:Prices x paid .uDgW) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDgWNative x:=
  ⟨⟨⟨⟨row54 f,
   ⟨row1 f,
   row3 f⟩⟩,
   ⟨row4 f,
   ⟨row59 f,
   row7 f⟩⟩⟩,
   ⟨⟨row47 f,
   ⟨row11 f,
   row12 f⟩⟩,
   ⟨row19 f,
   ⟨row25 f z,
   row82 o f b.g82cap⟩⟩⟩⟩,
   ⟨⟨⟨row83 o f b.g83cap,
   ⟨row0 f,
   row2 f⟩⟩,
   ⟨row5 f,
   ⟨row13 f,
   row16 f z⟩⟩⟩,
   ⟨⟨row84 f,
   ⟨row85 o f b.g85cap,
   row8 f⟩⟩,
   ⟨row22 f,
   ⟨row24 f,
   row29 f⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDgW x a True.intro (misseduDgW p no)
private theorem closeuDgX (o:Orders .pa A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .pa (v i)) (f:Frame x) (h:Caps .pa x) (z:Zero x) (b:uDgXData A v x)
 {paid:Prop} (p:Prices x paid .uDgX) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDgXNative x:=
  ⟨⟨⟨⟨row54 f,
   row55 f⟩,
   ⟨row1 f,
   ⟨row3 f,
   row5 f⟩⟩⟩,
   ⟨⟨row59 f,
   row6 f⟩,
   ⟨row7 f,
   ⟨row8 f,
   row12 f⟩⟩⟩⟩,
   ⟨⟨⟨row67 f z,
   row90 o f b.g90cap⟩,
   ⟨row91 o f b.g91cap,
   ⟨row11 f,
   row13 f⟩⟩⟩,
   ⟨⟨row15 f z,
   row92 o f b.g92cap⟩,
   ⟨row16 f z,
   ⟨row84 f,
   row22 f⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDgX x a True.intro (misseduDgX p no)
private theorem closeuDgY (o:Orders .pa A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .pa (v i)) (f:Frame x) (h:Caps .pa x) (z:Zero x) (b:uDgYData A v x)
 {paid:Prop} (p:Prices x paid .uDgY) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDgYNative x:=
  ⟨⟨⟨⟨row54 f,
   row55 f⟩,
   ⟨row1 f,
   row3 f⟩⟩,
   ⟨⟨row5 f,
   row59 f⟩,
   ⟨row7 f,
   row8 f⟩⟩⟩,
   ⟨⟨⟨row11 f,
   row12 f⟩,
   ⟨row13 f,
   row67 f z⟩⟩,
   ⟨⟨row15 f z,
   row94 o f b.g94cap⟩,
   ⟨row95 o f b.g95cap,
   ⟨row92 o f b.g92cap,
   row90 o f b.g90cap⟩⟩⟩⟩⟩
 exact ujG.Wall77.uDgY x a (misseduDgY p no)
private theorem closeuDgZ (o:Orders .pb A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .pb (v i)) (f:Frame x) (h:Caps .pb x) (z:Zero x) (b:uDgZData A v x)
 {paid:Prop} (p:Prices x paid .uDgZ) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDgZNative x:=
  ⟨⟨⟨⟨row54 f,
   ⟨row1 f,
   row2 f⟩⟩,
   ⟨⟨row3 f,
   row4 f⟩,
   ⟨row5 f,
   row59 f⟩⟩⟩,
   ⟨⟨row7 f,
   ⟨row47 f,
   row12 f⟩⟩,
   ⟨⟨row67 f z,
   row97 o f b.g97cap⟩,
   ⟨row98 o f b.g98cap,
   row99 o f b.g99cap⟩⟩⟩⟩,
   ⟨⟨⟨row100 o f b.g100cap,
   ⟨row101 o f b.g101cap,
   row8 f⟩⟩,
   ⟨⟨row22 f,
   row24 f⟩,
   ⟨row16 f z,
   row28 f⟩⟩⟩,
   ⟨⟨⟨row102_pb h,
   row78 f⟩,
   ⟨row103_pb h,
   row104 o f b.g104cap⟩⟩,
   ⟨⟨row105 o f b.g105cap,
   row106 o f b.g106cap⟩,
   ⟨row107 o f b.g107cap,
   row108 o f b.g108cap⟩⟩⟩⟩⟩
 exact ujG.Wall77.uDgZ x a (misseduDgZ p no)
private theorem closeuDga (o:Orders .pb A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .pb (v i)) (f:Frame x) (h:Caps .pb x) (z:Zero x) (b:uDgaData A v x)
 {paid:Prop} (p:Prices x paid .uDga) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDgaNative x:=
  ⟨⟨⟨⟨row54 f,
   ⟨row1 f,
   row2 f⟩⟩,
   ⟨⟨row3 f,
   row4 f⟩,
   ⟨row5 f,
   row59 f⟩⟩⟩,
   ⟨⟨⟨row7 f,
   row8 f⟩,
   ⟨row10 f,
   row12 f⟩⟩,
   ⟨⟨row19 f,
   row67 f z⟩,
   ⟨row98 o f b.g98cap,
   row110 o f b.g110cap⟩⟩⟩⟩,
   ⟨⟨⟨⟨row99 o f b.g99cap,
   row111 o f b.g111cap⟩,
   ⟨row112 o f b.g112cap,
   row16 f z⟩⟩,
   ⟨⟨row22 f,
   row24 f⟩,
   ⟨row113 f,
   row114 b.product⟩⟩⟩,
   ⟨⟨⟨row28 f,
   row102_pb h⟩,
   ⟨row78 f,
   row103_pb h⟩⟩,
   ⟨⟨row104 o f b.g104cap,
   row105 o f b.g105cap⟩,
   ⟨row106 o f b.g106cap,
   row108 o f b.g108cap⟩⟩⟩⟩⟩
 exact ujG.Wall77.uDga x a (misseduDga p no)
private theorem closeuDgb (o:Orders .qa A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .qa (v i)) (f:Frame x) (h:Caps .qa x) (z:Zero x) (b:uDgbData A v x)
 {paid:Prop} (p:Prices x paid .uDgb) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDgbNative x:=
  ⟨⟨⟨⟨row54 f,
   row1 f⟩,
   ⟨row3 f,
   ⟨row5 f,
   row6 f⟩⟩⟩,
   ⟨⟨row7 f,
   row8 f⟩,
   ⟨row47 f,
   ⟨row9 f,
   row10 f⟩⟩⟩⟩,
   ⟨⟨⟨row12 f,
   row13 f⟩,
   ⟨row19 f,
   ⟨row15 f z,
   row16 f z⟩⟩⟩,
   ⟨⟨row115 o f b.g115cap,
   ⟨row116 o f b.g116cap,
   row117 o f b.g117cap⟩⟩,
   ⟨row118 f,
   ⟨row23 f,
   row119 o f b.g119cap⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDgb x a True.intro (misseduDgb p no)
private theorem closeuDgc (o:Orders .qa A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .qa (v i)) (f:Frame x) (h:Caps .qa x) (z:Zero x) (b:uDgcData A v x)
 {paid:Prop} (p:Prices x paid .uDgc) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDgcNative x:=
  ⟨⟨⟨⟨row54 f,
   row1 f⟩,
   ⟨row3 f,
   ⟨row5 f,
   row6 f⟩⟩⟩,
   ⟨⟨row7 f,
   row8 f⟩,
   ⟨row47 f,
   ⟨row9 f,
   row10 f⟩⟩⟩⟩,
   ⟨⟨⟨row12 f,
   row13 f⟩,
   ⟨row19 f,
   ⟨row15 f z,
   row16 f z⟩⟩⟩,
   ⟨⟨row115 o f b.g115cap,
   ⟨row116 o f b.g116cap,
   row117 o f b.g117cap⟩⟩,
   ⟨row118 f,
   ⟨row23 f,
   row119 o f b.g119cap⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDgc x a True.intro (misseduDgc p no)
private theorem closeuDgd (o:Orders .qa A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .qa (v i)) (f:Frame x) (h:Caps .qa x) (z:Zero x) (b:uDgdData A v x)
 {paid:Prop} (p:Prices x paid .uDgd) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDgdNative x:=
  ⟨⟨⟨⟨row1 f,
   row3 f⟩,
   ⟨row5 f,
   row59 f⟩⟩,
   ⟨⟨row7 f,
   row47 f⟩,
   ⟨row9 f,
   row10 f⟩⟩⟩,
   ⟨⟨⟨row12 f,
   row19 f⟩,
   ⟨row67 f z,
   row115 o f b.g115cap⟩⟩,
   ⟨⟨row122 o f b.g122cap,
   row54 f⟩,
   ⟨row11 f,
   row119 o f b.g119cap⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDgd x a True.intro (misseduDgd p no)
private theorem closeuDge (o:Orders .qa A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .qa (v i)) (f:Frame x) (h:Caps .qa x) (z:Zero x) (b:uDgeData A v x)
 {paid:Prop} (p:Prices x paid .uDge) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDgeNative x:=
  ⟨⟨⟨⟨row1 f,
   row3 f⟩,
   ⟨row5 f,
   row59 f⟩⟩,
   ⟨⟨row7 f,
   row47 f⟩,
   ⟨row9 f,
   row10 f⟩⟩⟩,
   ⟨⟨⟨row12 f,
   row19 f⟩,
   ⟨row67 f z,
   row115 o f b.g115cap⟩⟩,
   ⟨⟨row122 o f b.g122cap,
   row54 f⟩,
   ⟨row11 f,
   row119 o f b.g119cap⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDge x a True.intro (misseduDge p no)
private theorem closeuDgf (o:Orders .qb A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .qb (v i)) (f:Frame x) (h:Caps .qb x) (z:Zero x) (b:uDgfData A v x)
 {paid:Prop} (p:Prices x paid .uDgf) (no : ¬ paid):False:=by
 have rt:=countRows o t
 have a:ujG.Wall77.uDgfNative x:=
  ⟨⟨⟨⟨row1 f,
   row2 f⟩,
   ⟨row3 f,
   ⟨row5 f,
   row7 f⟩⟩⟩,
   ⟨⟨row47 f,
   ⟨row9 f,
   row10 f⟩⟩,
   ⟨row48 f,
   ⟨row12 f,
   row19 f⟩⟩⟩⟩,
   ⟨⟨⟨row124 o f b.g124cap,
   ⟨row6 f,
   row16 f z⟩⟩,
   ⟨row59 f,
   ⟨row67 f z,
   row28 f⟩⟩⟩,
   ⟨⟨row125_qb h,
   ⟨row78 f,
   row126 o f b.g126cap⟩⟩,
   ⟨row36 f rt,
   ⟨row37 f rt,
   row38 f rt⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDgf x a True.intro (misseduDgf p no)
private theorem closeuDf4 (o:Orders .lg A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .lg (v i)) (f:Frame x) (h:Caps .lg x) (z:Zero x) (b:uDf4Data A v x)
 {paid:Prop} (p:Prices x paid .uDf4) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDf4Native x:=
  ⟨⟨⟨⟨⟨row54 f,
   row128 f⟩,
   ⟨row1 f,
   row3 f⟩⟩,
   ⟨⟨row4 f,
   row6 f⟩,
   ⟨row7 f,
   row47 f⟩⟩⟩,
   ⟨⟨⟨row48 f,
   row13 f⟩,
   ⟨row19 f,
   row15 f z⟩⟩,
   ⟨⟨row129 o f b.g129cap,
   row130 o f b.g130cap⟩,
   ⟨row2 f,
   row131 o f b.g131cap⟩⟩⟩⟩,
   ⟨⟨⟨⟨row55 f,
   row132 f⟩,
   ⟨row0 f,
   row59 f⟩⟩,
   ⟨⟨row8 f,
   row22 f⟩,
   ⟨row60 f,
   row133 f⟩⟩⟩,
   ⟨⟨⟨row61 f,
   row11 f⟩,
   ⟨row14 f z,
   row67 f z⟩⟩,
   ⟨⟨row134 f,
   row28 f⟩,
   ⟨row29 f,
   row34 f.distance⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDf4 x a True.intro (misseduDf4 p no)
private theorem closeuDf5 (o:Orders .np A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .np (v i)) (f:Frame x) (h:Caps .np x) (z:Cross x) (b:uDf5Data A v x)
 {paid:Prop} (p:Prices x paid .uDf5) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDf5Native x:=
  ⟨⟨⟨⟨row128 f,
   row1 f⟩,
   ⟨row2 f,
   row3 f⟩⟩,
   ⟨⟨row7 f,
   row47 f⟩,
   ⟨row12 f,
   row137 f z⟩⟩⟩,
   ⟨⟨⟨row138 o f rfl b.g138cap,
   row11 f⟩,
   ⟨row59 f,
   row54 f⟩⟩,
   ⟨⟨row139 f z,
   row29 f⟩,
   ⟨row52 h,
   row134 f⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDf5 x a True.intro (misseduDf5 p no)
private theorem closeuDf7 (o:Orders .nq A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nq (v i)) (f:Frame x) (h:Caps .nq x) (z:Cross x) (b:uDf7Data A v x)
 {paid:Prop} (p:Prices x paid .uDf7) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDf7Native x:=
  ⟨⟨⟨⟨row54 f,
   ⟨row1 f,
   row2 f⟩⟩,
   ⟨row3 f,
   ⟨row5 f,
   row59 f⟩⟩⟩,
   ⟨⟨row6 f,
   ⟨row7 f,
   row47 f⟩⟩,
   ⟨row9 f,
   ⟨row10 f,
   row48 f⟩⟩⟩⟩,
   ⟨⟨⟨row12 f,
   ⟨row13 f,
   row137 f z⟩⟩,
   ⟨row139 f z,
   ⟨row141 f z,
   row142 f z⟩⟩⟩,
   ⟨⟨row143 o f rfl b.g143cap,
   ⟨row19 f,
   row22 f⟩⟩,
   ⟨⟨row23 f,
   row144 f⟩,
   ⟨row145 h (by intro a;cases a) (by intro a;cases a),
   row146 o f rfl b.g146cap⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDf7 x a True.intro (misseduDf7 p no)
private theorem closeuDf8 (o:Orders .nq A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nq (v i)) (f:Frame x) (h:Caps .nq x) (z:Cross x) (b:uDf8Data A v x)
 {paid:Prop} (p:Prices x paid .uDf8) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDf8Native x:=
  ⟨⟨⟨⟨row54 f,
   row1 f⟩,
   ⟨row21 f,
   ⟨row2 f,
   row3 f⟩⟩⟩,
   ⟨⟨row5 f,
   row59 f⟩,
   ⟨row7 f,
   ⟨row47 f,
   row9 f⟩⟩⟩⟩,
   ⟨⟨⟨row10 f,
   row48 f⟩,
   ⟨row12 f,
   ⟨row137 f z,
   row139 f z⟩⟩⟩,
   ⟨⟨row150 o f rfl b.g150cap,
   row151 o f rfl b.g151cap⟩,
   ⟨row152 o f rfl b.g152cap,
   ⟨row22 f,
   row23 f⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDf8 x a True.intro (misseduDf8 p no)
private theorem closeuDf9 (o:Orders .nq A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nq (v i)) (f:Frame x) (h:Caps .nq x) (z:Cross x) (b:uDf9Data A v x)
 {paid:Prop} (p:Prices x paid .uDf9) (no : ¬ paid):False:=by
 have rt:=countRows o t
 have a:ujG.Wall77.uDf9Native x:=
  ⟨⟨⟨⟨row54 f,
   ⟨row1 f,
   row21 f⟩⟩,
   ⟨row3 f,
   ⟨row5 f,
   row59 f⟩⟩⟩,
   ⟨⟨row6 f,
   ⟨row7 f,
   row47 f⟩⟩,
   ⟨row9 f,
   ⟨row10 f,
   row12 f⟩⟩⟩⟩,
   ⟨⟨⟨row137 f z,
   ⟨row139 f z,
   row141 f z⟩⟩,
   ⟨row142 f z,
   ⟨row19 f,
   row155 o f rfl b.g155cap⟩⟩⟩,
   ⟨⟨row48 f,
   ⟨row22 f,
   row52 h⟩⟩,
   ⟨row71 f,
   ⟨row37 f rt,
   row72 f rt⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDf9 x a True.intro (misseduDf9 p no)
private theorem closeuDgA (o:Orders .nq A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nq (v i)) (f:Frame x) (h:Caps .nq x) (z:Cross x) (b:uDgAData A v x)
 {paid:Prop} (p:Prices x paid .uDgA) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDgANative x:=
  ⟨⟨⟨⟨row54 f,
   row1 f⟩,
   ⟨row3 f,
   ⟨row5 f,
   row59 f⟩⟩⟩,
   ⟨⟨row7 f,
   row47 f⟩,
   ⟨row9 f,
   ⟨row10 f,
   row48 f⟩⟩⟩⟩,
   ⟨⟨⟨row12 f,
   row137 f z⟩,
   ⟨row139 f z,
   ⟨row158 o f rfl b.g158cap,
   row152 o f rfl b.g152cap⟩⟩⟩,
   ⟨⟨row21 f,
   row22 f⟩,
   ⟨row23 f,
   ⟨row142 f z,
   row159 o f rfl b.g159cap⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDgA x a True.intro (misseduDgA p no)
private theorem closeuDgB (o:Orders .nq A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nq (v i)) (f:Frame x) (h:Caps .nq x) (z:Cross x) (b:uDgBData A v x)
 {paid:Prop} (p:Prices x paid .uDgB) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDgBNative x:=
  ⟨⟨⟨⟨row54 f,
   row1 f⟩,
   ⟨row3 f,
   ⟨row4 f,
   row5 f⟩⟩⟩,
   ⟨⟨row59 f,
   ⟨row7 f,
   row47 f⟩⟩,
   ⟨row9 f,
   ⟨row10 f,
   row48 f⟩⟩⟩⟩,
   ⟨⟨⟨row12 f,
   row137 f z⟩,
   ⟨row139 f z,
   ⟨row141 f z,
   row142 f z⟩⟩⟩,
   ⟨⟨row160 f,
   ⟨row19 f,
   row161 o f rfl b.g161cap⟩⟩,
   ⟨row52 h,
   ⟨row145 h (by intro a;cases a) (by intro a;cases a),
   row162 o f rfl b.g162cap⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDgB x a True.intro (misseduDgB p no)
private theorem closeuDgG (o:Orders .nq A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nq (v i)) (f:Frame x) (h:Caps .nq x) (z:Cross x) (b:uDgGData A v x)
 {paid:Prop} (p:Prices x paid .uDgG) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDgGNative x:=
  ⟨⟨⟨⟨row1 f,
   row21 f⟩,
   ⟨row3 f,
   ⟨row5 f,
   row59 f⟩⟩⟩,
   ⟨⟨row7 f,
   ⟨row47 f,
   row9 f⟩⟩,
   ⟨row10 f,
   ⟨row12 f,
   row13 f⟩⟩⟩⟩,
   ⟨⟨⟨row137 f z,
   ⟨row139 f z,
   row29 f⟩⟩,
   ⟨row23 f,
   ⟨row163 o f rfl b.g163cap,
   row164 o f rfl b.g164cap⟩⟩⟩,
   ⟨⟨row165 o f rfl b.g165cap,
   ⟨row22 f,
   row52 h⟩⟩,
   ⟨row145 h (by intro a;cases a) (by intro a;cases a),
   ⟨row166 o f rfl b.g166cap,
   row167 o f rfl b.g167cap⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDgG x a True.intro (misseduDgG p no)
private theorem closeuDgI (o:Orders .nq A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nq (v i)) (f:Frame x) (h:Caps .nq x) (z:Cross x) (b:uDgIData A v x)
 {paid:Prop} (p:Prices x paid .uDgI) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDgINative x:=
  ⟨⟨⟨⟨row1 f,
   ⟨row21 f,
   row2 f⟩⟩,
   ⟨row3 f,
   ⟨row5 f,
   row59 f⟩⟩⟩,
   ⟨⟨row7 f,
   ⟨row47 f,
   row9 f⟩⟩,
   ⟨row10 f,
   ⟨row48 f,
   row12 f⟩⟩⟩⟩,
   ⟨⟨⟨row137 f z,
   ⟨row139 f z,
   row142 f z⟩⟩,
   ⟨row168 o f rfl b.g168cap,
   ⟨row169 o f rfl b.g169cap,
   row54 f⟩⟩⟩,
   ⟨⟨row19 f,
   ⟨row141 f z,
   row22 f⟩⟩,
   ⟨row23 f,
   ⟨row144 f,
   row52 h⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDgI x a True.intro (misseduDgI p no)
private theorem closeuDgK (o:Orders .nr A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nr (v i)) (f:Frame x) (h:Caps .nr x) (z:Cross x) (b:uDgKData A v x)
 {paid:Prop} (p:Prices x paid .uDgK) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDgKNative x:=
  ⟨⟨⟨⟨row54 f,
   ⟨row1 f,
   row3 f⟩⟩,
   ⟨⟨row5 f,
   row59 f⟩,
   ⟨row7 f,
   row47 f⟩⟩⟩,
   ⟨⟨row9 f,
   ⟨row10 f,
   row12 f⟩⟩,
   ⟨⟨row13 f,
   row19 f⟩,
   ⟨row137 f z,
   row139 f z⟩⟩⟩⟩,
   ⟨⟨⟨row141 f z,
   ⟨row142 f z,
   row171 o f rfl b.g171cap⟩⟩,
   ⟨⟨row160 f,
   row22 f⟩,
   ⟨row48 f,
   row29 f⟩⟩⟩,
   ⟨⟨row144 f,
   ⟨row52 h,
   row28 f⟩⟩,
   ⟨⟨row125_nr h,
   row78 f⟩,
   ⟨row172 o f rfl b.g172cap,
   row173 o f rfl b.g173cap⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDgK x a True.intro (misseduDgK p no)
private theorem closeuDgN (o:Orders .nr A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nr (v i)) (f:Frame x) (h:Caps .nr x) (z:Cross x) (b:uDgNData A v x)
 {paid:Prop} (p:Prices x paid .uDgN) (no : ¬ paid):False:=by
 have rt:=countRows o t
 have a:ujG.Wall77.uDgNNative x:=
  ⟨⟨⟨⟨⟨row1 f,
   row21 f⟩,
   ⟨row2 f,
   row3 f⟩⟩,
   ⟨⟨row5 f,
   row59 f⟩,
   ⟨row7 f,
   row47 f⟩⟩⟩,
   ⟨⟨⟨row9 f,
   row10 f⟩,
   ⟨row48 f,
   row12 f⟩⟩,
   ⟨⟨row13 f,
   row137 f z⟩,
   ⟨row139 f z,
   row29 f⟩⟩⟩⟩,
   ⟨⟨⟨⟨row174 o f rfl b.g174cap,
   row175 o f rfl b.g175cap⟩,
   ⟨row176 o f rfl b.g176cap,
   row177 o f rfl b.g177cap⟩⟩,
   ⟨⟨row178 o f rfl b.g178cap,
   row54 f⟩,
   ⟨row22 f,
   row23 f⟩⟩⟩,
   ⟨⟨⟨row52 h,
   row28 f⟩,
   ⟨row125_nr h,
   row78 f⟩⟩,
   ⟨⟨row172 o f rfl b.g172cap,
   row71 f⟩,
   ⟨row37 f rt,
   row72 f rt⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDgN x a True.intro (misseduDgN p no)
private theorem closeuDgO (o:Orders .nr A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nr (v i)) (f:Frame x) (h:Caps .nr x) (z:Cross x) (b:uDgOData A v x)
 {paid:Prop} (p:Prices x paid .uDgO) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDgONative x:=
  ⟨⟨⟨⟨row54 f,
   row1 f⟩,
   ⟨row21 f,
   row2 f⟩⟩,
   ⟨⟨row3 f,
   row5 f⟩,
   ⟨row59 f,
   row7 f⟩⟩⟩,
   ⟨⟨⟨row160 f,
   row47 f⟩,
   ⟨row9 f,
   row10 f⟩⟩,
   ⟨⟨row48 f,
   row12 f⟩,
   ⟨row137 f z,
   ⟨row139 f z,
   row179 o f rfl b.g179cap⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDgO x a True.intro (misseduDgO p no)
private theorem closeuDgU (o:Orders .nr A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nr (v i)) (f:Frame x) (h:Caps .nr x) (z:Cross x) (b:uDgUData A v x)
 {paid:Prop} (p:Prices x paid .uDgU) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDgUNative x:=
  ⟨⟨⟨⟨row54 f,
   ⟨row1 f,
   row2 f⟩⟩,
   ⟨⟨row3 f,
   row5 f⟩,
   ⟨row59 f,
   row7 f⟩⟩⟩,
   ⟨⟨row160 f,
   ⟨row47 f,
   row9 f⟩⟩,
   ⟨⟨row10 f,
   row12 f⟩,
   ⟨row13 f,
   row137 f z⟩⟩⟩⟩,
   ⟨⟨⟨row139 f z,
   ⟨row141 f z,
   row180 o f rfl b.g180cap⟩⟩,
   ⟨⟨row181 o f rfl b.g181cap,
   row182 o f b.g182cap⟩,
   ⟨row19 f,
   row22 f⟩⟩⟩,
   ⟨⟨row23 f,
   ⟨row144 f,
   row52 h⟩⟩,
   ⟨⟨row28 f,
   row125_nr h⟩,
   ⟨row78 f,
   row183 o f rfl b.g183cap⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDgU x a True.intro (misseduDgU p no)
private theorem closeuDgV (o:Orders .ns A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .ns (v i)) (f:Frame x) (h:Caps .ns x) (z:Cross x) (b:uDgVData A v x)
 {paid:Prop} (p:Prices x paid .uDgV) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDgVNative x:=
  ⟨⟨⟨⟨row54 f,
   ⟨row132 f,
   row1 f⟩⟩,
   ⟨row3 f,
   ⟨row5 f,
   row59 f⟩⟩⟩,
   ⟨⟨row6 f,
   ⟨row7 f,
   row47 f⟩⟩,
   ⟨row9 f,
   ⟨row10 f,
   row48 f⟩⟩⟩⟩,
   ⟨⟨⟨row12 f,
   ⟨row13 f,
   row137 f z⟩⟩,
   ⟨row139 f z,
   ⟨row29 f,
   row141 f z⟩⟩⟩,
   ⟨⟨row142 f z,
   ⟨row184 o f rfl b.g184cap,
   row185 o f rfl b.g185cap⟩⟩,
   ⟨⟨row22 f,
   row23 f⟩,
   ⟨row52 h,
   row186 o f b.g186cap⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDgV x a True.intro (misseduDgV p no)
private theorem closeuDf3 (o:Orders .four A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .four (v i)) (f:Frame x) (h:Caps .four x) (z:Zero x) (b:uDf3Data A v x)
 {paid:Prop} (p:Prices x paid .uDf3) (no : ¬ paid):False:=by
 have rt:=countRows o t
 have a:ujG.Wall77.uDf3Native x:=
  ⟨⟨⟨⟨⟨row54 f,
   row1 f⟩,
   ⟨row2 f,
   row3 f⟩⟩,
   ⟨⟨row4 f,
   row5 f⟩,
   ⟨row7 f,
   row9 f⟩⟩⟩,
   ⟨⟨⟨row10 f,
   row11 f⟩,
   ⟨row12 f,
   row19 f⟩⟩,
   ⟨⟨row15 f z,
   row16 f z⟩,
   ⟨row189 o f b.g189cap,
   row190 o f b.g190cap⟩⟩⟩⟩,
   ⟨⟨⟨⟨row13 f,
   row191 o f b.g191cap⟩,
   ⟨row0 f,
   row59 f⟩⟩,
   ⟨⟨row6 f,
   row8 f⟩,
   ⟨row22 f,
   row192 f⟩⟩⟩,
   ⟨⟨⟨row193 f,
   row113 f⟩,
   ⟨row14 f z,
   row194 o f b.g194cap⟩⟩,
   ⟨⟨row195 f,
   row27 f rt⟩,
   ⟨row52 h,
   ⟨row196 f,
   row29 f⟩⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDf3 x a True.intro (misseduDf3 p no)
private theorem closeuDgM (o:Orders .nr A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nr (v i)) (f:Frame x) (h:Caps .nr x) (z:Cross x) (b:uDgMData A v x)
 {paid:Prop} (p:Prices x paid .uDgM) (no : ¬ paid):False:=by
 have rt:=countRows o t
 have a:ujG.Wall77.uDgMNative x:=
  ⟨⟨⟨⟨⟨row54 f,
   row1 f⟩,
   ⟨row21 f,
   row2 f⟩⟩,
   ⟨⟨row3 f,
   row5 f⟩,
   ⟨row59 f,
   ⟨row7 f,
   row47 f⟩⟩⟩⟩,
   ⟨⟨⟨row9 f,
   row10 f⟩,
   ⟨row48 f,
   ⟨row12 f,
   row13 f⟩⟩⟩,
   ⟨⟨row137 f z,
   row139 f z⟩,
   ⟨row141 f z,
   ⟨row142 f z,
   row174 o f rfl b.g174cap⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨row203 o f b.g203cap,
   row19 f⟩,
   ⟨row6 f,
   row22 f⟩⟩,
   ⟨⟨row23 f,
   row61 f⟩,
   ⟨row29 f,
   ⟨row204 f z,
   row205 f⟩⟩⟩⟩,
   ⟨⟨⟨row27 f rt,
   row52 h⟩,
   ⟨row206 b.leading,
   ⟨row134 f,
   row28 f⟩⟩⟩,
   ⟨⟨row125_nr h,
   row78 f⟩,
   ⟨row207 o f rfl b.g207cap,
   ⟨row208 o f b.g208cap,
   row172 o f rfl b.g172cap⟩⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDgM x a True.intro (misseduDgM p no)
private theorem closeuDgL (o:Orders .nr A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nr (v i)) (f:Frame x) (h:Caps .nr x) (z:Cross x) (b:uDgLData A v x)
 {paid:Prop} (p:Prices x paid .uDgL) (no : ¬ paid):False:=by
 have a:ujG.Wall77.uDgLNative x:=
  ⟨⟨⟨⟨⟨row54 f,
   row1 f⟩,
   ⟨row21 f,
   row2 f⟩⟩,
   ⟨⟨row3 f,
   row5 f⟩,
   ⟨row59 f,
   ⟨row7 f,
   row160 f⟩⟩⟩⟩,
   ⟨⟨⟨row47 f,
   row9 f⟩,
   ⟨row10 f,
   row48 f⟩⟩,
   ⟨⟨row12 f,
   row13 f⟩,
   ⟨row137 f z,
   ⟨row139 f z,
   row29 f⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨row219 o f rfl b.g219cap,
   row220 o f rfl b.g220cap⟩,
   ⟨row19 f,
   row141 f z⟩⟩,
   ⟨⟨row128 f,
   row8 f⟩,
   ⟨row23 f,
   ⟨row192 f,
   row113 f⟩⟩⟩⟩,
   ⟨⟨⟨row205 f,
   row52 h⟩,
   ⟨row28 f,
   row125_nr h⟩⟩,
   ⟨⟨row78 f,
   row207 o f rfl b.g207cap⟩,
   ⟨row173 o f rfl b.g173cap,
   ⟨row34 f.distance,
   row221 b.poles⟩⟩⟩⟩⟩⟩
 exact ubQ.uBgj77 .uDgL x a True.intro (misseduDgL p no)
private theorem closeuDf1 (o:Orders .four A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .four (v i)) (f:Frame x) (h:Caps .four x) (z:Zero x) (b:uDf1Data A v x)
 {paid:Prop} (p:Prices x paid .uDf1) (no : ¬ paid):False:=by
 have u:uDf1Totals A v x:=
  ⟨o.slots.trans f.parts,
   o.triple,
   o.leading,
   o.middle,
   o.first,
   o.second,
   o.sumK2,
   o.parity,
   o.pole⟩
 have q21 (i : ι) (hi:i ∈ A):Q21.Facts (v i):=
  local21 (o.atSite i hi) (t.loc i hi) (pr i hi) (b.q21 i hi)
 have a:ujG.Wall77.uDf1Native x:=
  ⟨⟨⟨⟨row54 f,
   row1 f⟩,
   ⟨row3 f,
   row4 f⟩⟩,
   ⟨⟨row5 f,
   row59 f⟩,
   ⟨row6 f,
   ⟨row7 f,
   row11 f⟩⟩⟩⟩,
   ⟨⟨⟨row12 f,
   row224 o f b.g224cap⟩,
   ⟨row225 o f b.g225cap,
   row16 f z⟩⟩,
   ⟨⟨row19 f,
   row8 f⟩,
   ⟨row118 f,
   ⟨row67 f z,
   row226 o f b.g226cap⟩⟩⟩⟩⟩
 exact Wall77.uDf1 u q21 a (misseduDf1 p no)
private theorem closeuDf2 (o:Orders .four A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .four (v i)) (f:Frame x) (h:Caps .four x) (z:Zero x) (b:uDf2Data A v x)
 {paid:Prop} (p:Prices x paid .uDf2) (no : ¬ paid):False:=by
 have u:uDf2Totals A v x:=
  ⟨o.slots.trans f.parts,
   o.triple,
   o.leading,
   o.middle,
   o.first,
   o.second,
   o.sumK2,
   o.parity,
   o.pole⟩
 have q21 (i : ι) (hi:i ∈ A):Q21.Facts (v i):=
  local21 (o.atSite i hi) (t.loc i hi) (pr i hi) (b.q21 i hi)
 have a:ujG.Wall77.uDf2Native x:=
  ⟨⟨⟨⟨row54 f,
   row0 f⟩,
   ⟨row1 f,
   ⟨row3 f,
   row4 f⟩⟩⟩,
   ⟨⟨row59 f,
   row7 f⟩,
   ⟨row11 f,
   ⟨row12 f,
   row228 o f b.g228cap⟩⟩⟩⟩,
   ⟨⟨⟨row229 o f b.g229cap,
   row10 f⟩,
   ⟨row16 f z,
   ⟨row19 f,
   row128 f⟩⟩⟩,
   ⟨⟨row9 f,
   row67 f z⟩,
   ⟨row52 h,
   ⟨row29 f,
   row226 o f b.g226cap⟩⟩⟩⟩⟩
 exact Wall77.uDf2 u q21 a (misseduDf2 p no)
private theorem closeuDfx (o:Orders .eight A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .eight (v i)) (f:Frame x) (h:Caps .eight x) (z:Zero x) (b:uDfxData A v x)
 {paid:Prop} (p:Prices x paid .uDfx) (no : ¬ paid):False:=by
 have rt:=countRows o t
 have u:uDfxTotals A v x:=
  ⟨o.sumK2,
   o.triple,
   o.slots.trans f.parts,
   o.one,
   o.sumL,
   o.pole,
   o.leading,
   o.second,
   o.first,
   o.parity,
   o.R⟩
 have q22 (i : ι) (hi:i ∈ A):Q22.Facts (v i):=
  local22 (o.atSite i hi) (t.loc i hi) (pr i hi) (b.q22 i hi)
 have a:ujG.Wall77.uDfxNative x:=
  ⟨⟨⟨⟨row1 f,
   row2 f⟩,
   ⟨row3 f,
   ⟨row5 f,
   row6 f⟩⟩⟩,
   ⟨⟨row7 f,
   ⟨row8 f,
   row9 f⟩⟩,
   ⟨row10 f,
   ⟨row12 f,
   row13 f⟩⟩⟩⟩,
   ⟨⟨⟨row15 f z,
   ⟨row16 f z,
   row17 o f b.g17cap⟩⟩,
   ⟨row23 f,
   ⟨row230 o f b.g230cap,
   row11 f⟩⟩⟩,
   ⟨⟨row19 f,
   ⟨row231 o f b.g231cap,
   row118 f⟩⟩,
   ⟨row36 f rt,
   ⟨row37 f rt,
   row38 f rt⟩⟩⟩⟩⟩
 exact Wall77.uDfx u q22 a (misseduDfx p no)
private theorem closeuDfy (o:Orders .eight A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .eight (v i)) (f:Frame x) (h:Caps .eight x) (z:Zero x) (b:uDfyData A v x)
 {paid:Prop} (p:Prices x paid .uDfy) (no : ¬ paid):False:=by
 have rt:=countRows o t
 have u:uDfyTotals A v x:=
  ⟨o.sumK2,
   o.triple,
   o.slots.trans f.parts,
   o.pole,
   o.leading,
   o.second,
   o.first,
   o.parity,
   o.one,
   o.sumL,
   o.R⟩
 have q23 (i : ι) (hi:i ∈ A):Q23.Facts (v i):=
  local23 (o.atSite i hi) (t.loc i hi) (pr i hi) (b.q23 i hi)
 have q24 (i : ι) (hi:i ∈ A):Q24.Facts (v i):=
  local24 (o.atSite i hi) (t.loc i hi) (pr i hi) (b.q24 i hi)
 have a:ujG.Wall77.uDfyNative x:=
  ⟨⟨⟨⟨row1 f,
   ⟨row3 f,
   row5 f⟩⟩,
   ⟨row7 f,
   ⟨row8 f,
   row9 f⟩⟩⟩,
   ⟨⟨row10 f,
   ⟨row11 f,
   row12 f⟩⟩,
   ⟨⟨row13 f,
   row15 f z⟩,
   ⟨row16 f z,
   row30 o f b.g30cap⟩⟩⟩⟩,
   ⟨⟨⟨row19 f,
   ⟨row6 f,
   row59 f⟩⟩,
   ⟨⟨row118 f,
   row23 f⟩,
   ⟨row14 f z,
   row28 f⟩⟩⟩,
   ⟨⟨row233_eight h,
   ⟨row234_eight h,
   row235 o f b.g235cap⟩⟩,
   ⟨⟨row17 o f b.g17cap,
   row36 f rt⟩,
   ⟨row37 f rt,
   row38 f rt⟩⟩⟩⟩⟩
 exact Wall77.uDfy u q23 q24 a (misseduDfy p no)
private theorem closeuDgg (o:Orders .ha A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .ha (v i)) (f:Frame x) (h:Caps .ha x) (z:Zero x) (b:uDggData A v x)
 {paid:Prop} (p:Prices x paid .uDgg) (no : ¬ paid):False:=by
 have u:uDggTotals A v x:=
  ⟨o.sumK2,
   o.triple,
   o.slots.trans f.parts,
   o.one,
   o.sumL,
   o.pole,
   o.parity,
   o.R,
   o.W⟩
 have q25 (i : ι) (hi:i ∈ A):Q25.Facts (v i):=
  local25 (o.atSite i hi) (t.loc i hi) (pr i hi)
 have a:ujG.Wall77.uDggNative x:=
  ⟨⟨⟨⟨row54 f,
   row1 f⟩,
   ⟨row2 f,
   ⟨row3 f,
   row5 f⟩⟩⟩,
   ⟨⟨row6 f,
   ⟨row7 f,
   row47 f⟩⟩,
   ⟨row9 f,
   ⟨row10 f,
   row48 f⟩⟩⟩⟩,
   ⟨⟨⟨row12 f,
   ⟨row13 f,
   row15 f z⟩⟩,
   ⟨row16 f z,
   ⟨row237 o f b.g237cap,
   row238 o f b.g238cap⟩⟩⟩,
   ⟨⟨row19 f,
   ⟨row118 f,
   row23 f⟩⟩,
   ⟨row52 h,
   ⟨row29 f,
   row145 h (by intro a;cases a) (by intro a;cases a)⟩⟩⟩⟩⟩
 exact Wall77.uDgg u q25 a (misseduDgg p no)
private theorem closeuDf6 (o:Orders .nq A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nq (v i)) (f:Frame x) (h:Caps .nq x) (z:Cross x) (b:uDf6Data A v x)
 {paid:Prop} (p:Prices x paid .uDf6) (no : ¬ paid):False:=by
 have u:uDf6Totals A v x:=
  ⟨o.slots.trans f.parts,
   o.one,
   o.triple,
   o.leading,
   o.first,
   o.second,
   o.R,
   o.sumK2,
   o.parity,
   o.cross rfl,
   o.sumT,
   o.pole,
   o.W,
   by have:=ch.paid;omega⟩
 have q26 (i : ι) (hi:i ∈ A):Q26.Facts (v i):=
  local26 (o.atSite i hi) (t.loc i hi) (pr i hi) (b.q26 i hi)
 have a:ujG.Wall77.uDf6Native x:=
  ⟨⟨⟨⟨row1 f,
   row3 f⟩,
   ⟨row5 f,
   row59 f⟩⟩,
   ⟨⟨row6 f,
   row7 f⟩,
   ⟨row47 f,
   row9 f⟩⟩⟩,
   ⟨⟨⟨row10 f,
   row12 f⟩,
   ⟨row137 f z,
   row139 f z⟩⟩,
   ⟨⟨row29 f,
   row21 f⟩,
   ⟨row48 f,
   ⟨row52 h,
   row145 h (by intro a;cases a) (by intro a;cases a)⟩⟩⟩⟩⟩
 exact Wall77.uDf6 u q26 a (misseduDf6 p no)
private theorem closeuDgC (o:Orders .nq A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nq (v i)) (f:Frame x) (h:Caps .nq x) (z:Cross x) (b:uDgCData A v x)
 {paid:Prop} (p:Prices x paid .uDgC) (no : ¬ paid):False:=by
 have u:uDgCTotals A v x:=
  ⟨o.sumK2,
   o.triple,
   o.slots.trans f.parts,
   o.sumL,
   o.pole,
   o.leading,
   o.second,
   o.first,
   o.parity,
   o.cross rfl,
   o.R,
   o.sumT,
   o.W⟩
 have q27 (i : ι) (hi:i ∈ A):Q27.Facts (v i):=
  local27 (o.atSite i hi) (t.loc i hi) (pr i hi) (b.q27 i hi)
 have a:ujG.Wall77.uDgCNative x:=
  ⟨⟨⟨⟨row54 f,
   row1 f⟩,
   ⟨row21 f,
   ⟨row2 f,
   row3 f⟩⟩⟩,
   ⟨⟨row5 f,
   ⟨row59 f,
   row7 f⟩⟩,
   ⟨row47 f,
   ⟨row9 f,
   row10 f⟩⟩⟩⟩,
   ⟨⟨⟨row12 f,
   ⟨row19 f,
   row137 f z⟩⟩,
   ⟨row139 f z,
   ⟨row118 f,
   row141 f z⟩⟩⟩,
   ⟨⟨row243 o f rfl b.g243cap,
   ⟨row244 o f rfl b.g244cap,
   row23 f⟩⟩,
   ⟨row205 f,
   ⟨row52 h,
   row145 h (by intro a;cases a) (by intro a;cases a)⟩⟩⟩⟩⟩
 exact Wall77.uDgC u q27 a (misseduDgC p no)
private theorem closeuDgD (o:Orders .nq A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nq (v i)) (f:Frame x) (h:Caps .nq x) (z:Cross x) (b:uDgDData A v x)
 {paid:Prop} (p:Prices x paid .uDgD) (no : ¬ paid):False:=by
 have u:uDgDTotals A v x:=
  ⟨o.triple,
   o.slots.trans f.parts,
   o.pole,
   o.leading,
   o.second,
   o.parity,
   o.cross rfl,
   o.exc⟩
 have q28 (i : ι) (hi:i ∈ A):Q28.Facts (v i):=
  local28 (o.atSite i hi) (t.loc i hi) (pr i hi)
 have a:ujG.Wall77.uDgDNative x:=
  ⟨⟨⟨⟨row132 f,
   ⟨row1 f,
   row2 f⟩⟩,
   ⟨⟨row3 f,
   row5 f⟩,
   ⟨row59 f,
   row7 f⟩⟩⟩,
   ⟨⟨row47 f,
   ⟨row9 f,
   row10 f⟩⟩,
   ⟨⟨row48 f,
   row12 f⟩,
   ⟨row13 f,
   row137 f z⟩⟩⟩⟩,
   ⟨⟨⟨row139 f z,
   ⟨row142 f z,
   row247 o f rfl b.g247cap⟩⟩,
   ⟨⟨row19 f,
   row21 f⟩,
   ⟨row248 o f b.g248cap,
   row141 f z⟩⟩⟩,
   ⟨⟨⟨row6 f,
   row118 f⟩,
   ⟨row23 f,
   row205 f⟩⟩,
   ⟨⟨row52 h,
   row145 h (by intro a;cases a) (by intro a;cases a)⟩,
   ⟨row249 o f rfl b.g249cap,
   row146 o f rfl b.g146cap⟩⟩⟩⟩⟩
 exact Wall77.uDgD u q28 a (misseduDgD p no)
private theorem closeuDgE (o:Orders .nq A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nq (v i)) (f:Frame x) (h:Caps .nq x) (z:Cross x) (b:uDgEData A v x)
 {paid:Prop} (p:Prices x paid .uDgE) (no : ¬ paid):False:=by
 have u:uDgETotals A v x:=
  ⟨o.sumK2,
   o.triple,
   o.sumL,
   o.slots.trans f.parts,
   o.R,
   o.W,
   by have:=ch.sec;have:=o.odd;omega⟩
 have q29 (i : ι) (hi:i ∈ A):Q29.Facts (v i):=
  local29 (o.atSite i hi) (t.loc i hi) (pr i hi) (b.q29 i hi)
 have a:ujG.Wall77.uDgENative x:=
  ⟨⟨⟨⟨row54 f,
   ⟨row1 f,
   row21 f⟩⟩,
   ⟨⟨row3 f,
   row5 f⟩,
   ⟨row59 f,
   row7 f⟩⟩⟩,
   ⟨⟨row47 f,
   ⟨row9 f,
   row10 f⟩⟩,
   ⟨⟨row48 f,
   row12 f⟩,
   ⟨row13 f,
   row137 f z⟩⟩⟩⟩,
   ⟨⟨⟨row139 f z,
   ⟨row141 f z,
   row142 f z⟩⟩,
   ⟨⟨row251 o f rfl b.g251cap,
   row118 f⟩,
   ⟨row19 f,
   row252 o f rfl b.g252cap⟩⟩⟩,
   ⟨⟨row8 f,
   ⟨row23 f,
   row253 o f rfl b.g253cap⟩⟩,
   ⟨⟨row52 h,
   row28 f⟩,
   ⟨row145 h (by intro a;cases a) (by intro a;cases a),
   row34 f.distance⟩⟩⟩⟩⟩
 exact Wall77.uDgE u q29 a (misseduDgE p no)
private theorem closeuDgF (o:Orders .nq A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nq (v i)) (f:Frame x) (h:Caps .nq x) (z:Cross x) (b:uDgFData A v x)
 {paid:Prop} (p:Prices x paid .uDgF) (no : ¬ paid):False:=by
 have u:uDgFTotals A v x:=
  ⟨o.sumK2,
   o.triple,
   o.slots.trans f.parts,
   o.pole,
   o.leading,
   o.first,
   o.parity,
   o.cross rfl,
   o.sumT,
   by have:=ch.paid;omega⟩
 have q30 (i : ι) (hi:i ∈ A):Q30.Facts (v i):=
  local30 (o.atSite i hi) (t.loc i hi) (pr i hi) (b.q30 i hi)
 have a:ujG.Wall77.uDgFNative x:=
  ⟨⟨⟨⟨row54 f,
   ⟨row1 f,
   row2 f⟩⟩,
   ⟨⟨row3 f,
   row5 f⟩,
   ⟨row59 f,
   row7 f⟩⟩⟩,
   ⟨⟨row47 f,
   ⟨row9 f,
   row10 f⟩⟩,
   ⟨⟨row12 f,
   row13 f⟩,
   ⟨row137 f z,
   row139 f z⟩⟩⟩⟩,
   ⟨⟨⟨row255 o f rfl b.g255cap,
   ⟨row23 f,
   row169 o f rfl b.g169cap⟩⟩,
   ⟨⟨row256 o f b.g256cap,
   row257 o f rfl b.g257cap⟩,
   ⟨row258 o f rfl b.g258cap,
   row259 o f rfl b.g259cap⟩⟩⟩,
   ⟨⟨row8 f,
   ⟨row48 f,
   row29 f⟩⟩,
   ⟨⟨row141 f z,
   row28 f⟩,
   ⟨row34 f.distance,
   row260 b.poles⟩⟩⟩⟩⟩
 exact Wall77.uDgF u q30 a (misseduDgF p no)
private theorem closeuDgH (o:Orders .nq A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nq (v i)) (f:Frame x) (h:Caps .nq x) (z:Cross x) (b:uDgHData A v x)
 {paid:Prop} (p:Prices x paid .uDgH) (no : ¬ paid):False:=by
 have u:uDgHTotals A v x:=
  ⟨o.sumK2,
   o.triple,
   o.slots.trans f.parts,
   o.sumL,
   o.pole,
   o.leading,
   o.second,
   o.parity,
   o.cross rfl,
   o.R,
   o.W⟩
 have q31 (i : ι) (hi:i ∈ A):Q31.Facts (v i):=
  local31 (o.atSite i hi) (t.loc i hi) (pr i hi) (b.q31 i hi)
 have a:ujG.Wall77.uDgHNative x:=
  ⟨⟨⟨⟨row54 f,
   row1 f⟩,
   ⟨row2 f,
   ⟨row3 f,
   row5 f⟩⟩⟩,
   ⟨⟨row59 f,
   ⟨row7 f,
   row47 f⟩⟩,
   ⟨row9 f,
   ⟨row10 f,
   row12 f⟩⟩⟩⟩,
   ⟨⟨⟨row137 f z,
   row139 f z⟩,
   ⟨row118 f,
   ⟨row264 o f rfl b.g264cap,
   row256 o f b.g256cap⟩⟩⟩,
   ⟨⟨row257 o f rfl b.g257cap,
   ⟨row258 o f rfl b.g258cap,
   row259 o f rfl b.g259cap⟩⟩,
   ⟨row23 f,
   ⟨row48 f,
   row145 h (by intro a;cases a) (by intro a;cases a)⟩⟩⟩⟩⟩
 exact Wall77.uDgH u q31 a (misseduDgH p no)
private theorem closeuDgJ (o:Orders .nq A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nq (v i)) (f:Frame x) (h:Caps .nq x) (z:Cross x) (b:uDgJData A v x)
 {paid:Prop} (p:Prices x paid .uDgJ) (no : ¬ paid):False:=by
 have u:uDgJTotals A v x:=
  ⟨o.sumK2,
   o.triple,
   o.slots.trans f.parts,
   o.sumL,
   o.pole,
   o.leading,
   o.second,
   o.first,
   o.parity,
   o.cross rfl⟩
 have q32 (i : ι) (hi:i ∈ A):Q32.Facts (v i):=
  local32 (o.atSite i hi) (t.loc i hi) (pr i hi) (b.q32 i hi)
 have a:ujG.Wall77.uDgJNative x:=
  ⟨⟨⟨⟨row54 f,
   ⟨row1 f,
   row3 f⟩⟩,
   ⟨row5 f,
   ⟨row59 f,
   row7 f⟩⟩⟩,
   ⟨⟨row47 f,
   ⟨row9 f,
   row10 f⟩⟩,
   ⟨row48 f,
   ⟨row12 f,
   row13 f⟩⟩⟩⟩,
   ⟨⟨⟨row137 f z,
   ⟨row139 f z,
   row168 o f rfl b.g168cap⟩⟩,
   ⟨row253 o f rfl b.g253cap,
   ⟨row141 f z,
   row266 o f rfl b.g266cap⟩⟩⟩,
   ⟨⟨row8 f,
   ⟨row23 f,
   row84 f⟩⟩,
   ⟨row52 h,
   ⟨row28 f,
   row34 f.distance⟩⟩⟩⟩⟩
 exact Wall77.uDgJ u q32 a (misseduDgJ p no)
private theorem closeuDgP (o:Orders .nr A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nr (v i)) (f:Frame x) (h:Caps .nr x) (z:Cross x) (b:uDgPData A v x)
 {paid:Prop} (p:Prices x paid .uDgP) (no : ¬ paid):False:=by
 have u:uDgPTotals A v x:=
  ⟨o.sumK2,
   o.triple,
   o.slots.trans f.parts,
   o.one,
   o.pole,
   o.leading,
   o.second,
   o.first,
   o.parity,
   o.cross rfl,
   o.R⟩
 have q33 (i : ι) (hi:i ∈ A):Q33.Facts (v i):=
  local33 (o.atSite i hi) (t.loc i hi) (pr i hi) (b.q33 i hi)
 have a:ujG.Wall77.uDgPNative x:=
  ⟨⟨⟨⟨row54 f,
   ⟨row1 f,
   row21 f⟩⟩,
   ⟨⟨row2 f,
   row3 f⟩,
   ⟨row5 f,
   row59 f⟩⟩⟩,
   ⟨⟨row7 f,
   ⟨row47 f,
   row9 f⟩⟩,
   ⟨⟨row10 f,
   row48 f⟩,
   ⟨row12 f,
   row137 f z⟩⟩⟩⟩,
   ⟨⟨⟨row139 f z,
   ⟨row29 f,
   row160 f⟩⟩,
   ⟨⟨row118 f,
   row23 f⟩,
   ⟨row84 f,
   row141 f z⟩⟩⟩,
   ⟨⟨⟨row142 f z,
   row268 o f rfl b.g268cap⟩,
   ⟨row52 h,
   row28 f⟩⟩,
   ⟨⟨row125_nr h,
   row78 f⟩,
   ⟨row207 o f rfl b.g207cap,
   row260 b.poles⟩⟩⟩⟩⟩
 exact Wall77.uDgP u q33 a (misseduDgP p no)
private theorem closeuDgQ (o:Orders .nr A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nr (v i)) (f:Frame x) (h:Caps .nr x) (z:Cross x) (b:uDgQData A v x)
 {paid:Prop} (p:Prices x paid .uDgQ) (no : ¬ paid):False:=by
 have u:uDgQTotals A v x:=
  ⟨o.sumK2,
   o.triple,
   o.slots.trans f.parts,
   o.one,
   o.sumL,
   o.pole,
   o.leading,
   o.second,
   o.first,
   o.parity,
   o.den,
   o.cross rfl,
   o.R,
   o.sumT,
   o.V.le,
   by have:=ch.paid;omega⟩
 have q34 (i : ι) (hi:i ∈ A):Q34.Facts (v i):=
  local34 (o.atSite i hi) (t.loc i hi) (pr i hi) (b.q34 i hi)
 have q35 (i : ι) (hi:i ∈ A):Q35.Facts (v i):=
  local35 (o.atSite i hi) (t.loc i hi) (pr i hi)
 have a:ujG.Wall77.uDgQNative x:=
  ⟨⟨⟨⟨row54 f,
   ⟨row1 f,
   row3 f⟩⟩,
   ⟨⟨row5 f,
   row59 f⟩,
   ⟨row7 f,
   row47 f⟩⟩⟩,
   ⟨⟨row9 f,
   ⟨row10 f,
   row48 f⟩⟩,
   ⟨⟨row12 f,
   row13 f⟩,
   ⟨row19 f,
   row137 f z⟩⟩⟩⟩,
   ⟨⟨⟨row139 f z,
   ⟨row29 f,
   row272 o f rfl b.g272cap⟩⟩,
   ⟨⟨row273 o f rfl b.g273cap,
   row274 o f rfl b.g274cap⟩,
   ⟨row4 f,
   row118 f⟩⟩⟩,
   ⟨⟨⟨row23 f,
   row205 f⟩,
   ⟨row52 h,
   row28 f⟩⟩,
   ⟨⟨row125_nr h,
   row78 f⟩,
   ⟨row207 o f rfl b.g207cap,
   row208 o f b.g208cap⟩⟩⟩⟩⟩
 exact Wall77.uDgQ u q34 q35 a (misseduDgQ p no)
private theorem closeuDgR (o:Orders .nr A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nr (v i)) (f:Frame x) (h:Caps .nr x) (z:Cross x) (b:uDgRData A v x)
 {paid:Prop} (p:Prices x paid .uDgR) (no : ¬ paid):False:=by
 have u:uDgRTotals A v x:=
  ⟨o.sumK2,
   o.triple,
   o.slots.trans f.parts,
   o.sumL,
   o.leading,
   o.second,
   o.first,
   o.parity,
   by have:=ch.sec;have:=o.odd;omega⟩
 have q36 (i : ι) (hi:i ∈ A):Q36.Facts (v i):=
  local36 (o.atSite i hi) (t.loc i hi) (pr i hi) (b.q36 i hi)
 have a:ujG.Wall77.uDgRNative x:=
  ⟨⟨⟨⟨row54 f,
   ⟨row1 f,
   row3 f⟩⟩,
   ⟨row5 f,
   ⟨row59 f,
   row7 f⟩⟩⟩,
   ⟨⟨row160 f,
   ⟨row47 f,
   row9 f⟩⟩,
   ⟨⟨row10 f,
   row12 f⟩,
   ⟨row13 f,
   row137 f z⟩⟩⟩⟩,
   ⟨⟨⟨row139 f z,
   ⟨row272 o f rfl b.g272cap,
   row273 o f rfl b.g273cap⟩⟩,
   ⟨row19 f,
   ⟨row142 f z,
   row141 f z⟩⟩⟩,
   ⟨⟨row2 f,
   ⟨row6 f,
   row118 f⟩⟩,
   ⟨⟨row23 f,
   row11 f⟩,
   ⟨row52 h,
   row260 b.poles⟩⟩⟩⟩⟩
 exact Wall77.uDgR u q36 a (misseduDgR p no)
private theorem closeuDgS (o:Orders .nr A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nr (v i)) (f:Frame x) (h:Caps .nr x) (z:Cross x) (b:uDgSData A v x)
 {paid:Prop} (p:Prices x paid .uDgS) (no : ¬ paid):False:=by
 have u:uDgSTotals A v x:=
  ⟨o.sumK2,
   o.triple,
   o.slots.trans f.parts,
   o.sumL,
   o.pole,
   o.leading,
   o.second,
   o.first,
   o.parity,
   o.cross rfl⟩
 have q37 (i : ι) (hi:i ∈ A):Q37.Facts (v i):=
  local37 (o.atSite i hi) (t.loc i hi) (pr i hi)
 have a:ujG.Wall77.uDgSNative x:=
  ⟨⟨⟨⟨⟨row54 f,
   row1 f⟩,
   ⟨row3 f,
   row5 f⟩⟩,
   ⟨⟨row59 f,
   row7 f⟩,
   ⟨row160 f,
   row47 f⟩⟩⟩,
   ⟨⟨⟨row9 f,
   row10 f⟩,
   ⟨row48 f,
   row12 f⟩⟩,
   ⟨⟨row13 f,
   row137 f z⟩,
   ⟨row139 f z,
   row278 o f rfl b.g278cap⟩⟩⟩⟩,
   ⟨⟨⟨⟨row273 o f rfl b.g273cap,
   row118 f⟩,
   ⟨row19 f,
   row141 f z⟩⟩,
   ⟨⟨row279 o f b.g279cap,
   row272 o f rfl b.g272cap⟩,
   ⟨row2 f,
   row6 f⟩⟩⟩,
   ⟨⟨⟨row23 f,
   row29 f⟩,
   ⟨row52 h,
   row28 f⟩⟩,
   ⟨⟨row125_nr h,
   row280 o f rfl b.g280cap⟩,
   ⟨row34 f.distance,
   row260 b.poles⟩⟩⟩⟩⟩
 exact Wall77.uDgS u q37 a (misseduDgS p no)
private theorem closeuDgT (o:Orders .nr A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .nr (v i)) (f:Frame x) (h:Caps .nr x) (z:Cross x) (b:uDgTData A v x)
 {paid:Prop} (p:Prices x paid .uDgT) (no : ¬ paid):False:=by
 have u:uDgTTotals A v x:=
  ⟨o.sumK2,
   o.triple,
   o.slots.trans f.parts,
   o.pole,
   o.leading,
   o.second,
   o.parity,
   o.cross rfl,
   o.one,
   o.sumL,
   o.den,
   o.R,
   o.V.le,
   o.first,
   o.sumT,
   by have:=ch.paid;omega⟩
 have q38 (i : ι) (hi:i ∈ A):Q38.Facts (v i):=
  local38 (o.atSite i hi) (t.loc i hi) (pr i hi)
 have q39 (i : ι) (hi:i ∈ A):Q39.Facts (v i):=
  local39 (o.atSite i hi) (t.loc i hi) (pr i hi) (b.q39 i hi)
 have a:ujG.Wall77.uDgTNative x:=
  ⟨⟨⟨⟨⟨row54 f,
   row1 f⟩,
   ⟨row3 f,
   row5 f⟩⟩,
   ⟨⟨row59 f,
   row7 f⟩,
   ⟨row47 f,
   row9 f⟩⟩⟩,
   ⟨⟨⟨row10 f,
   row48 f⟩,
   ⟨row12 f,
   row13 f⟩⟩,
   ⟨⟨row137 f z,
   row139 f z⟩,
   ⟨row141 f z,
   row142 f z⟩⟩⟩⟩,
   ⟨⟨⟨⟨row281 o f rfl b.g281cap,
   row282 o f rfl b.g282cap⟩,
   ⟨row118 f,
   row278 o f rfl b.g278cap⟩⟩,
   ⟨⟨row283 o f (base283 o),
   row29 f⟩,
   ⟨row21 f,
   row2 f⟩⟩⟩,
   ⟨⟨⟨row6 f,
   row160 f⟩,
   ⟨row23 f,
   row52 h⟩⟩,
   ⟨⟨row28 f,
   row125_nr h⟩,
   ⟨row78 f,
   row260 b.poles⟩⟩⟩⟩⟩
 exact Wall77.uDgT u q38 q39 a (misseduDgT p no)
private theorem closeuDgh (o:Orders .ha A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous .ha (v i)) (f:Frame x) (h:Caps .ha x) (z:Zero x) (b:uDghData A v x)
 {paid:Prop} (p:Prices x paid .uDgh) (no : ¬ paid)
 (s1:ujG.Wall77.newsharp_c2425ea71b x) (s2:ujG.Wall77.newsharp_348f13585f x):False:=by
 have rt:=countRows o t
 have u:uDghTotals A v x:=
  ⟨o.exc,
   t.thinCount,
   o.sumK2,
   o.triple,
   o.slots.trans f.parts,
   o.one,
   o.sumL,
   o.parity,
   o.den,
   o.sumT,
   o.V.le,
   o.pole,
   o.R,
   o.W,
   o.first,
   o.second,
   o.leading,
   t.simple.le,
   o.middle,
   o.sumbb⟩
 have q03 (i : ι) (hi:i ∈ A):Q03.Facts (v i):=
  haLocal (o.atSite i hi) (halfExtras (o.atSite i hi) (t.loc i hi) (pr i hi) (b.q03 i hi))
 have a:ujG.Wall77.uDghNative x:=
  ⟨⟨⟨⟨⟨row54 f,
   row1 f⟩,
   ⟨row2 f,
   ⟨row3 f,
   row5 f⟩⟩⟩,
   ⟨⟨row7 f,
   row8 f⟩,
   ⟨row47 f,
   ⟨row9 f,
   row10 f⟩⟩⟩⟩,
   ⟨⟨⟨row48 f,
   row12 f⟩,
   ⟨row13 f,
   ⟨row14 f z,
   row15 f z⟩⟩⟩,
   ⟨⟨row16 f z,
   ⟨row286 o f (half286 o h f z q03),
   row287 o f (half287 o h f z q03)⟩⟩,
   ⟨row288 o f (half288 o h f z q03),
   ⟨row19 f,
   row289 o f (half289 o h f z q03)⟩⟩⟩⟩⟩,
   ⟨⟨⟨⟨row21 f,
   row59 f⟩,
   ⟨row23 f,
   ⟨row67 f z,
   row290 o f (half290 o h f z q03)⟩⟩⟩,
   ⟨⟨row291 o f (half291 o h f z pr),
   row27 f rt⟩,
   ⟨row52 h,
   ⟨row292 f,
   row28 f⟩⟩⟩⟩,
   ⟨⟨⟨row29 f,
   row293_ha h⟩,
   ⟨row78 f,
   ⟨row145 h (by intro a;cases a) (by intro a;cases a),
   row294 o f (half294 o h f z pr)⟩⟩⟩,
   ⟨⟨row34 f.distance,
   ⟨row71 f,
   row35 f⟩⟩,
   ⟨row36 f rt,
   ⟨row37 f rt,
   row295 f rt⟩⟩⟩⟩⟩⟩
 exact Wall77.uDgh77 u q03 a (misseduDgh p no) s1 s2
theorem settle (r:Route) (o:Orders (tag r) A v x) (t:Roots A v x) (ch:Charges A v x)
 (pr : ∀ i ∈ A,Previous (tag r) (v i)) (f:Frame x) (h:Caps (tag r) x) (zero:(tag r).zero=true->Zero x)
 (cross:(tag r).zero=false->Cross x) (b:Branch A v x r)
 {paid:Prop} (p:Prices x paid r)
 (sharp:r=.uDgh->¬paid->ujG.Wall77.newsharp_c2425ea71b x/\ujG.Wall77.newsharp_348f13585f x) :
 paid:=by
 by_contra no
 cases r with
 | uDfw => exact closeuDfw o t ch pr f h (zero rfl) b p no
 | uDgi => exact closeuDgi o t ch pr f h (zero rfl) b p no
 | uDgj => exact closeuDgj o t ch pr f h (zero rfl) b p no
 | uDfz => exact closeuDfz o t ch pr f h (zero rfl) b p no
 | uDf0 => exact closeuDf0 o t ch pr f h (zero rfl) b p no
 | uDgW => exact closeuDgW o t ch pr f h (zero rfl) b p no
 | uDgX => exact closeuDgX o t ch pr f h (zero rfl) b p no
 | uDgY => exact closeuDgY o t ch pr f h (zero rfl) b p no
 | uDgZ => exact closeuDgZ o t ch pr f h (zero rfl) b p no
 | uDga => exact closeuDga o t ch pr f h (zero rfl) b p no
 | uDgb => exact closeuDgb o t ch pr f h (zero rfl) b p no
 | uDgc => exact closeuDgc o t ch pr f h (zero rfl) b p no
 | uDgd => exact closeuDgd o t ch pr f h (zero rfl) b p no
 | uDge => exact closeuDge o t ch pr f h (zero rfl) b p no
 | uDgf => exact closeuDgf o t ch pr f h (zero rfl) b p no
 | uDf4 => exact closeuDf4 o t ch pr f h (zero rfl) b p no
 | uDf5 => exact closeuDf5 o t ch pr f h (cross rfl) b p no
 | uDf7 => exact closeuDf7 o t ch pr f h (cross rfl) b p no
 | uDf8 => exact closeuDf8 o t ch pr f h (cross rfl) b p no
 | uDf9 => exact closeuDf9 o t ch pr f h (cross rfl) b p no
 | uDgA => exact closeuDgA o t ch pr f h (cross rfl) b p no
 | uDgB => exact closeuDgB o t ch pr f h (cross rfl) b p no
 | uDgG => exact closeuDgG o t ch pr f h (cross rfl) b p no
 | uDgI => exact closeuDgI o t ch pr f h (cross rfl) b p no
 | uDgK => exact closeuDgK o t ch pr f h (cross rfl) b p no
 | uDgN => exact closeuDgN o t ch pr f h (cross rfl) b p no
 | uDgO => exact closeuDgO o t ch pr f h (cross rfl) b p no
 | uDgU => exact closeuDgU o t ch pr f h (cross rfl) b p no
 | uDgV => exact closeuDgV o t ch pr f h (cross rfl) b p no
 | uDf3 => exact closeuDf3 o t ch pr f h (zero rfl) b p no
 | uDgM => exact closeuDgM o t ch pr f h (cross rfl) b p no
 | uDgL => exact closeuDgL o t ch pr f h (cross rfl) b p no
 | uDf1 => exact closeuDf1 o t ch pr f h (zero rfl) b p no
 | uDf2 => exact closeuDf2 o t ch pr f h (zero rfl) b p no
 | uDfx => exact closeuDfx o t ch pr f h (zero rfl) b p no
 | uDfy => exact closeuDfy o t ch pr f h (zero rfl) b p no
 | uDgg => exact closeuDgg o t ch pr f h (zero rfl) b p no
 | uDf6 => exact closeuDf6 o t ch pr f h (cross rfl) b p no
 | uDgC => exact closeuDgC o t ch pr f h (cross rfl) b p no
 | uDgD => exact closeuDgD o t ch pr f h (cross rfl) b p no
 | uDgE => exact closeuDgE o t ch pr f h (cross rfl) b p no
 | uDgF => exact closeuDgF o t ch pr f h (cross rfl) b p no
 | uDgH => exact closeuDgH o t ch pr f h (cross rfl) b p no
 | uDgJ => exact closeuDgJ o t ch pr f h (cross rfl) b p no
 | uDgP => exact closeuDgP o t ch pr f h (cross rfl) b p no
 | uDgQ => exact closeuDgQ o t ch pr f h (cross rfl) b p no
 | uDgR => exact closeuDgR o t ch pr f h (cross rfl) b p no
 | uDgS => exact closeuDgS o t ch pr f h (cross rfl) b p no
 | uDgT => exact closeuDgT o t ch pr f h (cross rfl) b p no
 | uDgh => exact closeuDgh o t ch pr f h (zero rfl) b p no (sharp rfl no).1 (sharp rfl no).2
structure Raw where
 j:ℤ
 g:ℤ
 a:ℤ
 middle:ℤ
 «Y» : ℤ
 m:ℤ
 det:ℤ
 L:ℤ
 R:ℤ
 T:ℤ
 G:ℤ
 f:ℤ
 d:ℤ
 U:ℤ
 bb:ℤ
 i:ℤ
 e:ℤ
 b:ℤ
 H:ℤ
 aa:ℤ
 P:ℤ
 v:ℤ
 w:ℤ
 fee:ℤ
 E:ℤ
structure Extra where
 Pay:ℤ
 sec:ℤ
def Raw.view (u:Raw) (b:Extra):Site where
 C:=(u.P-u.d)/2
 E:=u.E
 G:=u.G
 H:=u.H
 K:=u.det/2
 L:=u.L
 Pay:=b.Pay
 R:=u.R
 S:=max 0 (-u.U)
 T:=u.T
 U:=u.U
 yVal:=u.Y
 a:=u.a
 aa:=u.aa
 b:=u.b
 bb:=u.bb
 d:=u.d
 e:=u.e
 f:=u.f
 fee:=u.fee
 g:=u.g
 h:=u.middle-u.e
 i:=u.i
 j:=u.j
 ly:=(u.j+2*u.g-u.L-2*u.a-4*u.R)/2
 m:=u.m
 sec:=b.sec
 v:=u.v
 w:=u.w
def Raw.Valid (u:Raw) (c:Tag):=
 ∃ Q θ π : ℤ,Cell c u.j u.g u.a (u.middle-u.e) u.Y u.m (u.det-4*u.H) Q
  u.L u.R u.T θ u.G u.f u.d (max 0 (-u.U)) π u.bb u.i u.e u.b u.H u.aa u.P u.v u.w
theorem Raw.place {u:Raw} {c:Tag} (h:u.Valid c) (b:Extra) :
 Place c (u.view b)/\2*(u.view b).K=u.det/\
 (c.zero=false->(u.view b).d+2*(u.view b).C=u.P):=by
 obtain ⟨Q,θ,π,t⟩:=h
 obtain ⟨x₁,y₁,_,_,ex,ey,_⟩:=t.raw.atPlace
 have k:2*(u.det/2)=u.det:=by clear * - ex;omega
 have pc (n:c.zero=false):u.P=u.d+2*((u.P-u.d)/2):=by
  have:=(t.nz n).2.2.1
  omega
 refine ⟨⟨⟨u.P,?_,pc⟩,?_,rfl⟩,k,fun n => (pc n).symm⟩
 ·simp only [At,view,k]
  rw [<- t.data.second_wronskian,<- t.data.wronskian,<- t.data.quartic]
  exact t
 ·simp only [view];clear * - ey;omega
structure Sums (c : Tag) (A : Finset ι) (u : ι → Raw) (x : Point) : Prop where
 valid : ∀ i ∈ A,(u i).Valid c
 det:(∑ i ∈ A,(u i).det)=x.k
 triple:(∑ i ∈ A,(u i).H)=x.v
 slots:(∑ i ∈ A,(u i).i)=x.p
 one:(∑ i ∈ A,(u i).b)=x.n1
 leading:(∑ i ∈ A,(u i).a)=x.a
 middle:(∑ i ∈ A,(u i).middle)=x.h+2097152
 domain:(∑ i ∈ A,(u i).e)=2097152
 parity:(∑ i ∈ A,(u i).a%2)=x.z
 first:(∑ i ∈ A,(u i).j)=x.j
 second:(∑ i ∈ A,(u i).d)=x.d
 den:(∑ i ∈ A,(u i).aa)=x.y
 odd:x.fo=x.d+2*(∑ i ∈ A,(u i).bb)
 cross:c.zero=false->(∑ i ∈ A,(u i).P)=x.P
 pole:(∑ i ∈ A,max 0 (-(u i).U))=x.Zz
 loss:(∑ i ∈ A,-(u i).L)=x.e-(1048576+x.o)
 R:(∑ i ∈ A,(u i).R)=x.r
 T:x.r=(∑ i ∈ A,(u i).T)+524288
 V:(∑ i ∈ A,(u i).v)=x.costV
 W:(∑ i ∈ A,(u i).w)<=x.limit
 fee:(∑ i ∈ A,(u i).fee)<=x.costF
 exc:(∑ i ∈ A,(u i).E)=x.E
def views (u : ι->Raw) (b : ι->Extra) (i : ι):=(u i).view (b i)
theorem Sums.orders {c:Tag} {u : ι->Raw} (s:Sums c A u x) (b : ι->Extra) :
 Orders c A (views u b) x:=by
 have atp (i : ι) (hi:i ∈ A):=Raw.place (s.valid i hi) (b i)
 refine ⟨fun i hi => (atp i hi).1,?_,s.triple,s.slots,s.one,s.leading,?_,s.parity,s.first,
  s.second,s.den,s.odd,?_,s.pole,s.loss,s.R,s.T,s.V,s.W,s.fee,s.exc⟩
 ·rw [Finset.sum_sub_distrib,<- Finset.mul_sum _ _ 4,<- s.triple,<- s.det]
  exact congrArg (· - 4*∑ i ∈ A,(u i).H) (Finset.sum_congr rfl fun i hi => (atp i hi).2.1)
 ·simp only [views,Raw.view,Finset.sum_sub_distrib,s.middle,s.domain,add_sub_cancel_right]
 ·intro n
  exact (Finset.sum_congr rfl fun i hi => (atp i hi).2.2 n).trans (s.cross n)
theorem onSupport {α : Type*} (U S:Finset α) (h:U ⊆ S) :
 (∑ i ∈ S,if i ∈ U then (1:ℤ) else 0)=U.card:=by
 rw [<- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr h]
 simp
def cover {α : Type*} (l:List (Finset α)):=l.toFinset.biUnion id
theorem covered {α : Type*} {l:List (Finset α)} {s:Finset α} (h:s ∈ l) :
 s ⊆ cover l:=by
 intro i hi
 exact Finset.mem_biUnion.mpr ⟨s,List.mem_toFinset.mpr h,hi⟩
structure Raw.Evidence (c : Tag) (u : Raw) : Prop where
 polar:uoO u.a u.e u.i u.m u.j u.d u.G u.aa u.bb
 loc:ulQ u.e u.Y u.f u.g u.G u.aa u.bb u.P u.d (c.zero=false)
 joint:c.zero=false->uoL u.j u.L u.g u.G u.aa u.bb u.R u.T u.P u.d u.U
 small:u.e=1->u.i=0->u.a=1->∀ j:ℤ,u.middle-u.e=4*j->2*j<u.m->u.m≤1
 pair:u.e=1->u.i=0->∀ j:ℤ,u.j=2*j->u.m≤u.a\/2*u.m≤u.middle-u.e
theorem Raw.relations {u:Raw} {c:Tag} (h:u.Valid c) (a:u.Evidence c)
 (cop:u.G=0\/u.bb=0) (e:Extra):Relations c (u.view e):=by
 have px (n:c.zero=false):u.P=u.d+2*((u.P-u.d)/2):=
  ((Raw.place h e).2.2 n).symm
 refine ⟨a.polar,?_,?_,cop,?_,?_,?_,?_,?_⟩
 ·have b:=a.loc.1
  unfold Tri at b
  simp only [Lowest,view]
  clear * - b;omega
 ·have b:=a.loc.2.1
  unfold Tri at b
  simp only [Lowest,view]
  clear * - b;omega
 ·intro n
  have b:=(a.joint n).1
  unfold Tri at b
  simp only [Lowest,view]
  clear * - b;omega
 ·intro n
  have b:=(a.joint n).2.2.2
  have p:=px n
  unfold Tri at b
  simp only [Lowest,view]
  clear * - b p;omega
 ·intro n
  have b:=a.loc.2.2 n
  have p:=px n
  unfold Tri at b
  simp only [Lowest,view]
  clear * - b p;omega
 ·intro n
  have b:=(a.joint n).2.1
  have p:=px n
  unfold Tri at b
  simp only [Lowest,view]
  clear * - b p;omega
 ·intro n
  have b:=(a.joint n).2.2.1
  have p:=px n
  unfold Tri at b
  simp only [Lowest,view]
  clear * - b p;omega
def Selected (A:Finset ι) (u : ι->Raw) (b : ι->Extra) (x:Point) (paid:Prop) (c:Tag) (flag:Bool):=
 if c=.ha/\flag=false then Prices x paid .uDgh
 else ∃ (r:Route),tag r=c/\Branch A (views u b) x r/\Prices x paid r
theorem selectBranch {c:Tag} {flag active:Bool} {u : ι->Raw} {paid:Prop}
 {b : ι->Extra} (s:Sums c A u x)
 (ul : ∀ i,ulN c flag active (u i).det (u i).j (u i).L (u i).a (u i).g
  (u i).aa (u i).R (u i).T (u i).v (u i).w (u i).fee)
 (take:Selected A u b x paid c flag) :
 ∃ (r:Route),tag r=c/\Branch A (views u b) x r/\Prices x paid r:=by
 unfold Selected at take
 split at take
 ·rename_i h
  obtain ⟨rfl,rfl⟩:=h
  refine ⟨.uDgh,rfl,?_,take⟩
  change uDghData _ _ _
  refine ⟨?_⟩
  intro i hi
  have k:=(Raw.place (s.valid i hi) (b i)).2.1
  unfold HalfStep views
  rw [sub_add_cancel,k]
  exact ul i
 ·exact take
theorem Raw.off {u:Raw} {c:Tag} (h:u.Valid c)
 (e:u.e=0) (a:u.a=1) (m:0<u.middle) :
 0<u.det/\∀ Q θ π : ℤ,Cell c u.j u.g u.a (u.middle-u.e) u.Y u.m (u.det-4*u.H) Q
  u.L u.R u.T θ u.G u.f u.d (max 0 (-u.U)) π u.bb u.i u.e u.b u.H u.aa u.P u.v u.w->0<θ:=by
 obtain ⟨Q,θ,π,t⟩:=h
 have h1:=t.data.factor
 have h2:=t.data.source
 have h3:=t.g0
 have h4:=t.data.wronskian
 have p:0<u.j+2*u.g:=by omega
 refine ⟨?_,fun _ _ _ l => l.data.wronskian.symm ▸ p⟩
 obtain ⟨x₁,y₁,_,_,ex,ey,_,_,txy,_⟩:=t.raw.atPlace
 have h5:=t.data.determinant
 have h6:=t.data.plane
 have h7:=t.data.polar_lower
 have h8:=t.data.companion
 have h9:=t.data.site
 have h10:=t.h0
 have cmp:=txy.1
 clear * - e a p h4 ex ey h5 h6 h7 h8 h9 h10 cmp
 omega
theorem countBound {α : Type*} {S U:Finset α} (g : α->ℤ)
 (h : ∀ i ∈ S,g i ≤ if i ∈ U then 1 else 0):(∑ i ∈ S,g i) ≤ (U.card:ℤ):=by
 refine (Finset.sum_le_sum h).trans ?_
 rw [<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 exact Int.ofNat_le.mpr (Finset.card_le_card fun _ h => (Finset.mem_filter.mp h).2)
private theorem bigBound (t a h c v k ρ l:ℤ)
 (kcap:k+c+5<=2*t) (Rlo:524288+4*v<=ρ+k+3*l)
 (gateI:1000*t+1360*l<334037001+1053*v)
 (an:0<=a) (ln:0<=l) (en:0<=c) (v0:0<=v) (hCap:h+2<=t) (t0:0<=t) :
 max (t-a-4) (max (4*c-4) (h-a+2*c-2))-2097152<4*ρ:=by omega
private theorem poleSplit (b d fo y r u p m:ℤ) (od:fo=d+2*y) (le : -m<=p)
 (h:2097152-b-4*y<=-4*m\/524288-r-u<=-m) :
 2097152-b-2*(fo-d)<=4*p\/524288-r-u<=p:=by omega
section
open Polynomial
variable {k l : Type*} [Field k] [Field l]
private theorem simpleRoot (x:l) (a:l[X]) (an:a ≠ 0) (m:a.rootMultiplicity x=1) :
 a.eval x=0/\a.derivative.eval x≠0:=by
 have h:a.eval x=0:=(rootMultiplicity_pos an).mp (by omega)
 refine ⟨h,?_⟩
 obtain ⟨u,hu⟩:=(dvd_iff_isRoot.mpr h:Polynomial.X-C x ∣ a)
 rw [hu,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
  eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]
 intro hz
 obtain ⟨v,hv⟩:=(dvd_iff_isRoot.mpr hz:Polynomial.X-C x ∣ u)
 have tw:2<=a.rootMultiplicity x:=(le_rootMultiplicity_iff an).mpr
  ⟨v,by rw [hu,hv,sq,mul_assoc]⟩
 omega
private theorem bottomRoot (j:k →+* l) (x:l) (a b p q r:k[X])
 (ha:(a.map j).eval x=0) (hd:(a.map j).derivative.eval x≠0)
 (eq:p^2=(a*b).derivative) (hq:(q.map j).eval x=0)
 (h:0<((p^2+q*r).map j).rootMultiplicity x):(b.map j).eval x=0:=by
 have hn:(p^2+q*r).map j≠0:=fun z => by rw [z,rootMultiplicity_zero] at h;omega
 have ev:((p^2+q*r).map j).eval x=0:=(rootMultiplicity_pos hn).mp h
 rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,eval_add,eval_mul,eval_pow,
  hq,zero_mul,add_zero] at ev
 have hp:=sq_eq_zero_iff.mp ev
 have t:=congrArg (fun g:k[X] => (g.map j).eval x) eq
 rw [Polynomial.map_pow,<- derivative_map,Polynomial.map_mul,derivative_mul,eval_pow,hp,
  zero_pow (by decide),eval_add,eval_mul,eval_mul,ha,zero_mul,add_zero] at t
 exact (mul_eq_zero.mp t.symm).resolve_left hd
end
theorem supply {c:Tag} {u : ι->Raw} {paid:Prop} (s:Sums c A u x)
 (f:Frame x) (h:Caps c x) (zero:c.zero=true->Zero x) (cross:c.zero=false->Cross x)
 (rt : ∀ b : ι->Extra,Roots A (views u b) x)
 (pr : ∀ i ∈ A,∀ e:Extra,Previous c ((u i).view e))
 {b : ι->Extra} (ch:Charges A (views u b) x)
 (branch : ∃ (r:Route),tag r=c/\Branch A (views u b) x r/\Prices x paid r)
 (sharp : ¬paid->ujG.Wall77.newsharp_c2425ea71b x/\ujG.Wall77.newsharp_348f13585f x) :
 paid:=by
 obtain ⟨r,rfl,t,p⟩:=branch
 exact settle r (s.orders b) (rt b) ch (fun i hi => pr i hi (b i)) f h zero cross t p (fun _ => sharp)
private theorem halfRows {s:Site} {p:ℤ} (t:At .ha s p)
 (pr:Prior .ha (2*s.K-4*s.H) s.L s.S s.a s.d s.j s.i s.b s.aa p s.R s.H s.T s.v) :
 HalfRows s:=by
 obtain ⟨_,_,score,alt⟩:=pr.2 rfl
 have one:=(score true).1
 have two:=(score false).1
 have third:=(score true).2
 have low:=(score false).2
 have fourth:=alt (by intro a;cases a)
 have de:=(t.ze rfl).2.2.2.2.2
 simp only [Tag.route,ucs.score,ucs.ufZ,ucs.uey,if_true,if_false,Bool.false_eq_true] at one two third low fourth
 refine ⟨jdm t pr,uAHr t pr,?_,?_,?_,?_,low,xON t pr,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - one de;omega
 ·clear * - two de;omega
 ·clear * - third de;omega
 ·clear * - fourth de;omega
 ·exact fun h => Vkf t pr h
 ·exact fun h => Vqm t pr h
 ·exact fun h => Fvx t pr h
 ·exact fun h => uDBc t pr h
 ·exact fun h => Vw6 t pr h
 ·exact fun h => xWf t pr h
 ·exact fun h => uBCi t pr h
theorem Raw.previous {u:Raw} {c:Tag} (h:u.Valid c) (e:Extra)
 (rel:Relations c (u.view e))
 (pr:Prior c (u.det-4*u.H) u.L (max 0 (-u.U)) u.a u.d u.j u.i u.b u.aa u.P u.R u.H u.T u.v) :
 Previous c (u.view e):=by
 obtain ⟨_,k,p⟩:=Raw.place h e
 have pre:Prior c (2*(u.view e).K-4*(u.view e).H) (u.view e).L (u.view e).S
  (u.view e).a (u.view e).d (u.view e).j (u.view e).i (u.view e).b (u.view e).aa u.P
  (u.view e).R (u.view e).H (u.view e).T (u.view e).v:=by rw [k];exact pr
 refine ⟨rel,fun z => (pre.2 z).1,?_,?_⟩
 ·intro n
  rw [p n]
  exact pre.1 n
 ·rintro rfl
  apply halfRows _ pre
  obtain ⟨_,_,_,t⟩:=h
  change 2*(u.det/2)=u.det at k
  simp only [At,k,view]
  rw [<- t.data.second_wronskian,<- t.data.wronskian,<- t.data.quartic]
  exact t
def Raw.grades (u:Raw) (b:Extra) (c:Tag)
 (flag active flat pure fine even deeper top:Bool) (tier:wdb):=
 wil c flag active flat pure fine even deeper top tier (u.det-4*u.H) u.L
  (max 0 (-u.U)) u.a u.d u.j (u.a%2) u.i u.b u.aa u.P u.R u.H u.T u.v u.w
  u.fee b.Pay u.E b.sec
theorem Raw.localGrades {u:Raw} {b:Extra} {c:Tag}
 {flag active flat pure fine even deeper top:Bool} {tier:wdb}
 (val:u.Valid c) (ev:u.Evidence c) (loc:Locator (u.view b))
 (pr:Prior c (u.det-4*u.H) u.L (max 0 (-u.U)) u.a u.d u.j u.i u.b u.aa u.P u.R u.H u.T u.v)
 (gd:c.zero=false->u.d+2*min u.g u.G<=u.P)
 (ord:ulN c flag active u.det u.j u.L u.a u.g u.aa u.R u.T u.v u.w u.fee)
 (ratio:u2s c flat u.R u.T b.Pay/\
  ((c=.nq\/c=.nr)->uwk flat pure fine u.R u.T b.Pay))
 (layer:fine=true->if deeper then (u.R-u.T)%32=0/\
  (if top then (u.R-u.T)%64=0 else u.R-u.T-(u.R-u.T)%64<=b.Pay)
  else u.R-u.T-(u.R-u.T)%32<=b.Pay)
 (more:(u.G=0\/u.bb=0)/\(if even then (u.G-u.bb)%2=0/\u.G%2=0
  else u.G-(u.G-u.bb)%2<=b.sec/\u.G-u.G%2<=b.sec))
 (site:even=true->utv tier u.G u.bb b.sec) :
 u.grades b c flag active flat pure fine even deeper top tier:=by
 obtain ⟨_,_,_,t⟩:=val
 have det:ulN c flag active (u.det-4*u.H+4*u.H) u.j u.L u.a u.g u.aa u.R u.T u.v u.w u.fee:=by
  rw [sub_add_cancel];exact ord
 have exc0:0<=u.E:=loc.nonneg
 have exc1 (e:u.e=1) (i:u.i=0) (h:u.H=0) (a:0<u.a):1<=u.E:=by
  have hn:u.E≠0:=fun z => (ne_of_gt a) (loc.grid ⟨e,i,h,z⟩)
  clear * - hn exc0;omega
 exact ⟨charge t pr,FL5 t pr,Xk7 t pr,uArS t pr det,
  uArT t pr det exc0 exc1,uz8 t pr det exc0 exc1,
  uASW t pr det ev.small exc0 exc1,uArU t pr det ev.small exc0 exc1,
  uArW t pr det ev.small exc0 exc1,uArV t pr det ev.small gd ratio.1 exc0 exc1,
  uArX t pr det ev.small gd ⟨ratio.1,fun e => (ratio.2 (Or.inl e)).1⟩ exc0 exc1,
  uArY t pr det ev.small gd ratio exc0 exc1 more,
  uArZ t pr det ev.small gd ratio exc0 exc1 more,
  fun _ => uAra t pr det ev.small gd ratio ev.pair exc0 exc1 more layer site⟩
def Scored (c:Tag) (a:Site):=
 ∃ (p:ℤ) (flag active flat pure fine even deeper top:Bool) (tier:wdb),
  (c.zero=false->p=a.d+2*a.C)/\(c.zero=true->a.aa=a.bb)/\
  wil c flag active flat pure fine even deeper top tier (2*a.K-4*a.H) a.L a.S
   a.a a.d a.j (a.a%2) a.i a.b a.aa p a.R a.H a.T a.v a.w a.fee a.Pay a.E a.sec
theorem Raw.scored {u:Raw} {c:Tag} {b:Extra}
 {flag active flat pure fine even deeper top:Bool} {tier:wdb}
 (val:u.Valid c) (g:u.grades b c flag active flat pure fine even deeper top tier) :
 Scored c (u.view b):=by
 obtain ⟨_,det,pc⟩:=Raw.place val b
 obtain ⟨_,_,_,t⟩:=val
 refine ⟨u.P,flag,active,flat,pure,fine,even,deeper,top,tier,fun e => (pc e).symm,
  fun z => (t.ze z).2.2.2.2.2,?_⟩
 rw [det]
 exact g
private theorem scored17 {s:Site} (w:Scored .eight s) :
 g17 s<=0:=by
 unfold g17
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g70
 simp only [ufL,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total17 (o:Orders .eight A v x) (h:Caps .eight x) (f:Frame x)
 (z:Tag.eight.zero=true->Zero x) (p : ∀ i ∈ A,Scored .eight (v i)) :
 (∑ i ∈ A,g17 (v i))<=0:=by
 exact Finset.sum_nonpos fun i hi => scored17 (p i hi)
private theorem scored30 {s:Site} (w:Scored .eight s) :
 g30 s<=0:=by
 unfold g30
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g68
 simp only [ufQ,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total30 (o:Orders .eight A v x) (h:Caps .eight x) (f:Frame x)
 (z:Tag.eight.zero=true->Zero x) (p : ∀ i ∈ A,Scored .eight (v i)) :
 (∑ i ∈ A,g30 (v i))<=0:=by
 exact Finset.sum_nonpos fun i hi => scored30 (p i hi)
private theorem scored31 {s:Site} (w:Scored .eight s) :
 g31 s<=0:=by
 unfold g31
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g63
 simp only [ufP,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total31 (o:Orders .eight A v x) (h:Caps .eight x) (f:Frame x)
 (z:Tag.eight.zero=true->Zero x) (p : ∀ i ∈ A,Scored .eight (v i)) :
 (∑ i ∈ A,g31 (v i))<=0:=by
 exact Finset.sum_nonpos fun i hi => scored31 (p i hi)
private theorem scored32 {s:Site} (w:Scored .eight s) :
 g32 s<=0:=by
 unfold g32
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g67b
 simp only [ufh,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total32 (o:Orders .eight A v x) (h:Caps .eight x) (f:Frame x)
 (z:Tag.eight.zero=true->Zero x) (p : ∀ i ∈ A,Scored .eight (v i)) :
 (∑ i ∈ A,g32 (v i))<=0:=by
 exact Finset.sum_nonpos fun i hi => scored32 (p i hi)
private theorem scored33 {s:Site} (w:Scored .eight s) :
 g33 s<=0:=by
 unfold g33
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g62
 simp only [ufS,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total33 (o:Orders .eight A v x) (h:Caps .eight x) (f:Frame x)
 (z:Tag.eight.zero=true->Zero x) (p : ∀ i ∈ A,Scored .eight (v i)) :
 (∑ i ∈ A,g33 (v i))<=0:=by
 exact Finset.sum_nonpos fun i hi => scored33 (p i hi)
private theorem scored49 {s:Site} (w:Scored .hb s) :
 g49 s<=1*s.v:=by
 unfold g49
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g65
 simp only [ufK,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total49 (o:Orders .hb A v x) (h:Caps .hb x) (f:Frame x)
 (z:Tag.hb.zero=true->Zero x) (p : ∀ i ∈ A,Scored .hb (v i)) :
 (∑ i ∈ A,g49 (v i))<=3+(x.u-(x.fo-x.d)/2):=by
 have b:=Finset.sum_le_sum (s:=A) fun i hi => scored49 (p i hi)
 simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
 have:=o.V
 have:=f.cost
 have top:=h.top
 simp only [Tag.route,ucs.Route.cap] at top
 have:=(z rfl).sameHeight
 have:=(z rfl).odd
 omega
private theorem scored50 {s:Site} (w:Scored .hb s) :
 g50 s<=3*s.v:=by
 unfold g50
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g68
 simp only [ufQ,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total50 (o:Orders .hb A v x) (h:Caps .hb x) (f:Frame x)
 (z:Tag.hb.zero=true->Zero x) (p : ∀ i ∈ A,Scored .hb (v i)) :
 (∑ i ∈ A,g50 (v i))<=9+3*(x.u-(x.fo-x.d)/2):=by
 have b:=Finset.sum_le_sum (s:=A) fun i hi => scored50 (p i hi)
 simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
 have:=o.V
 have:=f.cost
 have top:=h.top
 simp only [Tag.route,ucs.Route.cap] at top
 have:=(z rfl).sameHeight
 have:=(z rfl).odd
 omega
private theorem scored51 {s:Site} (w:Scored .hb s) :
 g51 s<=1*s.v:=by
 unfold g51
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g60
 simp only [grade,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total51 (o:Orders .hb A v x) (h:Caps .hb x) (f:Frame x)
 (z:Tag.hb.zero=true->Zero x) (p : ∀ i ∈ A,Scored .hb (v i)) :
 (∑ i ∈ A,g51 (v i))<=3+(x.u-(x.fo-x.d)/2):=by
 have b:=Finset.sum_le_sum (s:=A) fun i hi => scored51 (p i hi)
 simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
 have:=o.V
 have:=f.cost
 have top:=h.top
 simp only [Tag.route,ucs.Route.cap] at top
 have:=(z rfl).sameHeight
 have:=(z rfl).odd
 omega
private theorem scored57 {s:Site} (w:Scored .tilt s) :
 g57 s<=2*s.w:=by
 unfold g57
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g65
 simp only [ufK,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total57 (o:Orders .tilt A v x) (h:Caps .tilt x) (f:Frame x)
 (z:Tag.tilt.zero=true->Zero x) (p : ∀ i ∈ A,Scored .tilt (v i)) :
 (∑ i ∈ A,g57 (v i))<=0:=by
 have b:=Finset.sum_le_sum (s:=A) fun i hi => scored57 (p i hi)
 simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
 have:=h.limit (by intro a;cases a)
 have:=o.W
 simp only [reduceCtorEq,if_false] at *
 omega
private theorem scored58 {s:Site} (w:Scored .tilt s) :
 g58 s<=0:=by
 unfold g58
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g63
 simp only [ufP,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total58 (o:Orders .tilt A v x) (h:Caps .tilt x) (f:Frame x)
 (z:Tag.tilt.zero=true->Zero x) (p : ∀ i ∈ A,Scored .tilt (v i)) :
 (∑ i ∈ A,g58 (v i))<=0:=by
 exact Finset.sum_nonpos fun i hi => scored58 (p i hi)
private theorem scored75 {s:Site} (w:Scored .eb s) :
 g75 s<=(-8)*s.T+8*s.v:=by
 unfold g75
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g60
 simp only [grade,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total75 (o:Orders .eb A v x) (h:Caps .eb x) (f:Frame x)
 (z:Tag.eb.zero=true->Zero x) (p : ∀ i ∈ A,Scored .eb (v i)) :
 (∑ i ∈ A,g75 (v i))<=(x.b-4*x.r):=by
 have b:=Finset.sum_le_sum (s:=A) fun i hi => scored75 (p i hi)
 simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
 have:=o.V
 have:=f.cost
 have top:=h.top
 simp only [Tag.route,ucs.Route.cap] at top
 have:=o.T
 omega
private theorem scored79 {s:Site} (w:Scored .eb s) :
 g79 s<=0:=by
 unfold g79
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g67
 simp only [ufH,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total79 (o:Orders .eb A v x) (h:Caps .eb x) (f:Frame x)
 (z:Tag.eb.zero=true->Zero x) (p : ∀ i ∈ A,Scored .eb (v i)) :
 (∑ i ∈ A,g79 (v i))<=0:=by
 exact Finset.sum_nonpos fun i hi => scored79 (p i hi)
private theorem scored92 {s:Site} (w:Scored .pa s) :
 g92 s<=(-24)*s.T+12*s.v+12*s.w:=by
 unfold g92
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g60
 simp only [grade,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total92 (o:Orders .pa A v x) (h:Caps .pa x) (f:Frame x)
 (z:Tag.pa.zero=true->Zero x) (p : ∀ i ∈ A,Scored .pa (v i)) :
 (∑ i ∈ A,g92 (v i))<=3*(x.b-4*x.r):=by
 have b:=Finset.sum_le_sum (s:=A) fun i hi => scored92 (p i hi)
 simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
 have:=o.V
 have:=f.cost
 have top:=h.top
 simp only [Tag.route,ucs.Route.cap] at top
 have:=o.T
 have:=h.limit (by intro a;cases a)
 have:=o.W
 simp only [reduceCtorEq,if_false] at *
 omega
private theorem scored98 {s:Site} (w:Scored .pb s) :
 g98 s<=(-8)*s.T+4*s.v:=by
 unfold g98
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g66b
 simp only [ufp,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total98 (o:Orders .pb A v x) (h:Caps .pb x) (f:Frame x)
 (z:Tag.pb.zero=true->Zero x) (p : ∀ i ∈ A,Scored .pb (v i)) :
 (∑ i ∈ A,g98 (v i))<=(x.b-4*x.r):=by
 have b:=Finset.sum_le_sum (s:=A) fun i hi => scored98 (p i hi)
 simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
 have:=o.V
 have:=f.cost
 have top:=h.top
 simp only [Tag.route,ucs.Route.cap] at top
 have:=o.T
 omega
private theorem scored99 {s:Site} (w:Scored .pb s) :
 g99 s<=(-112)*s.T+56*s.v:=by
 unfold g99
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g71 false
 simp only [ufY,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total99 (o:Orders .pb A v x) (h:Caps .pb x) (f:Frame x)
 (z:Tag.pb.zero=true->Zero x) (p : ∀ i ∈ A,Scored .pb (v i)) :
 (∑ i ∈ A,g99 (v i))<=14*(x.b-4*x.r):=by
 have b:=Finset.sum_le_sum (s:=A) fun i hi => scored99 (p i hi)
 simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
 have:=o.V
 have:=f.cost
 have top:=h.top
 simp only [Tag.route,ucs.Route.cap] at top
 have:=o.T
 omega
private theorem scored104 {s:Site} (w:Scored .pb s) :
 g104 s<=0:=by
 unfold g104
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g68
 simp only [ufQ,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total104 (o:Orders .pb A v x) (h:Caps .pb x) (f:Frame x)
 (z:Tag.pb.zero=true->Zero x) (p : ∀ i ∈ A,Scored .pb (v i)) :
 (∑ i ∈ A,g104 (v i))<=0:=by
 exact Finset.sum_nonpos fun i hi => scored104 (p i hi)
private theorem scored105 {s:Site} (w:Scored .pb s) :
 g105 s<=0:=by
 unfold g105
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g64
 simp only [ufT,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total105 (o:Orders .pb A v x) (h:Caps .pb x) (f:Frame x)
 (z:Tag.pb.zero=true->Zero x) (p : ∀ i ∈ A,Scored .pb (v i)) :
 (∑ i ∈ A,g105 (v i))<=0:=by
 exact Finset.sum_nonpos fun i hi => scored105 (p i hi)
private theorem scored107 {s:Site} (w:Scored .pb s) :
 g107 s<=0:=by
 unfold g107
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g70
 simp only [ufL,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total107 (o:Orders .pb A v x) (h:Caps .pb x) (f:Frame x)
 (z:Tag.pb.zero=true->Zero x) (p : ∀ i ∈ A,Scored .pb (v i)) :
 (∑ i ∈ A,g107 (v i))<=0:=by
 exact Finset.sum_nonpos fun i hi => scored107 (p i hi)
private theorem scored108 {s:Site} (w:Scored .pb s) :
 g108 s<=0:=by
 unfold g108
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g71 false
 simp only [ufY,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total108 (o:Orders .pb A v x) (h:Caps .pb x) (f:Frame x)
 (z:Tag.pb.zero=true->Zero x) (p : ∀ i ∈ A,Scored .pb (v i)) :
 (∑ i ∈ A,g108 (v i))<=0:=by
 exact Finset.sum_nonpos fun i hi => scored108 (p i hi)
private theorem scored110 {s:Site} (w:Scored .pb s) :
 g110 s<=(-16)*s.T+8*s.v:=by
 unfold g110
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g68
 simp only [ufQ,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total110 (o:Orders .pb A v x) (h:Caps .pb x) (f:Frame x)
 (z:Tag.pb.zero=true->Zero x) (p : ∀ i ∈ A,Scored .pb (v i)) :
 (∑ i ∈ A,g110 (v i))<=2*(x.b-4*x.r):=by
 have b:=Finset.sum_le_sum (s:=A) fun i hi => scored110 (p i hi)
 simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
 have:=o.V
 have:=f.cost
 have top:=h.top
 simp only [Tag.route,ucs.Route.cap] at top
 have:=o.T
 omega
private theorem scored116 {s:Site} (w:Scored .qa s) :
 g116 s<=2*s.w:=by
 unfold g116
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g60
 simp only [grade,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total116 (o:Orders .qa A v x) (h:Caps .qa x) (f:Frame x)
 (z:Tag.qa.zero=true->Zero x) (p : ∀ i ∈ A,Scored .qa (v i)) :
 (∑ i ∈ A,g116 (v i))<=0:=by
 have b:=Finset.sum_le_sum (s:=A) fun i hi => scored116 (p i hi)
 simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
 have:=h.limit (by intro a;cases a)
 have:=o.W
 simp only [reduceCtorEq,if_false] at *
 omega
private theorem scored119 {s:Site} (w:Scored .qa s) :
 g119 s<=0:=by
 unfold g119
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g64
 simp only [ufT,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total119 (o:Orders .qa A v x) (h:Caps .qa x) (f:Frame x)
 (z:Tag.qa.zero=true->Zero x) (p : ∀ i ∈ A,Scored .qa (v i)) :
 (∑ i ∈ A,g119 (v i))<=0:=by
 exact Finset.sum_nonpos fun i hi => scored119 (p i hi)
private theorem scored124 {s:Site} (w:Scored .qb s) :
 g124 s<=4*s.v:=by
 unfold g124
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g71 false
 simp only [ufY,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total124 (o:Orders .qb A v x) (h:Caps .qb x) (f:Frame x)
 (z:Tag.qb.zero=true->Zero x) (p : ∀ i ∈ A,Scored .qb (v i)) :
 (∑ i ∈ A,g124 (v i))<=4*(x.u-(x.fo-x.d)/2):=by
 have b:=Finset.sum_le_sum (s:=A) fun i hi => scored124 (p i hi)
 simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
 have:=o.V
 have:=f.cost
 have top:=h.top
 simp only [Tag.route,ucs.Route.cap] at top
 have:=(z rfl).sameHeight
 have:=(z rfl).odd
 omega
private theorem scored126 {s:Site} (w:Scored .qb s) :
 g126 s<=0:=by
 unfold g126
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g65
 simp only [ufK,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem total126 (o:Orders .qb A v x) (h:Caps .qb x) (f:Frame x)
 (z:Tag.qb.zero=true->Zero x) (p : ∀ i ∈ A,Scored .qb (v i)) :
 (∑ i ∈ A,g126 (v i))<=0:=by
 exact Finset.sum_nonpos fun i hi => scored126 (p i hi)
private theorem scored138 {s:Site} (w:Scored .np s) :
 g138 s<=(-8)*s.T+4*s.v:=by
 unfold g138
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g60
 simp only [grade,if_true,if_false,Bool.false_eq_true] at h
 have a:=pc rfl
 clear * - a h;omega
private theorem total138 (o:Orders .np A v x) (h:Caps .np x) (f:Frame x)
 (z:Tag.np.zero=true->Zero x) (p : ∀ i ∈ A,Scored .np (v i)) :
 (∑ i ∈ A,g138 (v i))<=(x.b-4*x.r):=by
 have b:=Finset.sum_le_sum (s:=A) fun i hi => scored138 (p i hi)
 simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
 have:=o.V
 have:=f.cost
 have top:=h.top
 simp only [Tag.route,ucs.Route.cap] at top
 have:=o.T
 omega
private theorem scored162 {s:Site} (w:Scored .nq s) :
 g162 s<=0:=by
 unfold g162
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g65
 simp only [ufK,if_true,if_false,Bool.false_eq_true] at h
 have a:=pc rfl
 clear * - a h;omega
private theorem total162 (o:Orders .nq A v x) (h:Caps .nq x) (f:Frame x)
 (z:Tag.nq.zero=true->Zero x) (p : ∀ i ∈ A,Scored .nq (v i)) :
 (∑ i ∈ A,g162 (v i))<=0:=by
 exact Finset.sum_nonpos fun i hi => scored162 (p i hi)
private theorem scored183 {s:Site} (w:Scored .nr s) :
 g183 s<=0:=by
 unfold g183
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g66
 simp only [ufb,if_true,if_false,Bool.false_eq_true] at h
 have a:=pc rfl
 clear * - a h;omega
private theorem total183 (o:Orders .nr A v x) (h:Caps .nr x) (f:Frame x)
 (z:Tag.nr.zero=true->Zero x) (p : ∀ i ∈ A,Scored .nr (v i)) :
 (∑ i ∈ A,g183 (v i))<=0:=by
 exact Finset.sum_nonpos fun i hi => scored183 (p i hi)
private theorem scored186 {s:Site} (w:Scored .ns s) :
 g186 s<=0:=by
 unfold g186
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g64
 simp only [ufT,if_true,if_false,Bool.false_eq_true] at h
 have a:=pc rfl
 clear * - a h;omega
private theorem total186 (o:Orders .ns A v x) (h:Caps .ns x) (f:Frame x)
 (z:Tag.ns.zero=true->Zero x) (p : ∀ i ∈ A,Scored .ns (v i)) :
 (∑ i ∈ A,g186 (v i))<=0:=by
 exact Finset.sum_nonpos fun i hi => scored186 (p i hi)
private theorem scored208 {s:Site} (w:Scored .nr s) :
 g208 s<=0:=by
 unfold g208
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g65
 simp only [ufK,if_true,if_false,Bool.false_eq_true] at h
 have a:=pc rfl
 clear * - a h;omega
private theorem total208 (o:Orders .nr A v x) (h:Caps .nr x) (f:Frame x)
 (z:Tag.nr.zero=true->Zero x) (p : ∀ i ∈ A,Scored .nr (v i)) :
 (∑ i ∈ A,g208 (v i))<=0:=by
 exact Finset.sum_nonpos fun i hi => scored208 (p i hi)
private theorem scored249 {s:Site} (w:Scored .nq s) :
 g249 s<=0:=by
 unfold g249
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g62
 simp only [ufS,if_true,if_false,Bool.false_eq_true] at h
 have a:=pc rfl
 clear * - a h;omega
private theorem total249 (o:Orders .nq A v x) (h:Caps .nq x) (f:Frame x)
 (z:Tag.nq.zero=true->Zero x) (p : ∀ i ∈ A,Scored .nq (v i)) :
 (∑ i ∈ A,g249 (v i))<=0:=by
 exact Finset.sum_nonpos fun i hi => scored249 (p i hi)
private theorem site91 {s:Site} (w:Scored .eight s) (pl:Place .eight s) :
 ((((((((((((8*((2*s.K)-(4*s.H)))-(1*s.L))-(8*s.S))+(3*s.a))+(9*s.d))-(4*s.j))-(5*(s.a%2)))+(31*s.i))-(17*s.b))+(2*s.R))+(24*s.H))>=0):=by
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g68
 simp only [ufQ,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem site92 {s:Site} (w:Scored .eight s) (pl:Place .eight s) :
 ((((((((((((4*((2*s.K)-(4*s.H)))-(2*s.L))-s.S)+s.a)+s.d)-s.j)-(4*(s.a%2)))+(17*s.i))-(8*s.b))+s.R)+(4*s.H))>=0):=by
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g63
 simp only [ufP,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem site93 {s:Site} (w:Scored .eight s) (pl:Place .eight s) :
 (((((((((((4*((2*s.K)-(4*s.H)))-(2*s.L))-(1*s.S))+(2*s.a))-(3*s.d))-(5*(s.a%2)))+(17*s.i))-(8*s.b))+(1*s.R))+(1*s.H))>=0):=by
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g65
 simp only [ufK,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem site94 {s:Site} (w:Scored .eight s) (pl:Place .eight s) :
 ((((((((((((7*((2*s.K)-(4*s.H)))-(5*s.L))+(1*s.S))+(2*s.a))+(3*s.d))-(5*s.j))-(4*(s.a%2)))+(26*s.i))-(8*s.b))+(1*s.R))+(4*s.H))>=0):=by
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g66b
 simp only [ufp,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem site95 {s:Site} (w:Scored .eight s) (pl:Place .eight s) :
 (((((((((((10*((2*s.K)-(4*s.H)))-(6*s.L))+(3*s.a))+(4*s.d))-(6*s.j))-(11*(s.a%2)))+(49*s.i))-(21*s.b))+(2*s.R))+(9*s.H))>=0):=by
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g62
 simp only [ufS,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem site96 {s:Site} (w:Scored .eight s) (pl:Place .eight s) :
 (((((((((((((15*((2*s.K)-(4*s.H)))-(3*s.L))-(13*s.S))+(5*s.a))+(13*s.d))-(7*s.j))-(3*(s.a%2)))+(50*s.i))-(24*s.b))+(13*s.aa))+(3*s.R))+(23*s.H))>=0):=by
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g67
 simp only [ufH,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem site97 {s:Site} (w:Scored .eight s) (pl:Place .eight s) :
 ((((((((((((17*((2*s.K)-(4*s.H)))-(3*s.L))-(16*s.S))+(5*s.a))+(10*s.d))-(5*s.j))-(6*(s.a%2)))+(59*s.i))-(16*s.b))+(2*s.R))+(7*s.H))>=0):=by
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g70
 simp only [ufL,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem site101 {s:Site} (w:Scored .eight s) (pl:Place .eight s) :
 (((((1*((2*s.K)-(4*s.H)))+(2*s.d))+(3*s.i))+(1*s.T))>=0):=by
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g67b
 simp only [ufh,if_true,if_false,Bool.false_eq_true] at h
 have a:=eq rfl
 clear * - a h;omega
private theorem site114 {s:Site} (w:Scored .nq s) (pl:Place .nq s) :
 (((((((((((7*((2*s.K)-(4*s.H)))-(3*s.L))-(6*s.S))-s.d)+(2*s.j))+(24*s.i))+(3*(s.d+(2*s.C))))-(2*s.R))+(2*s.H))+(2*s.w))>=0):=by
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g60
 simp only [grade,if_true,if_false,Bool.false_eq_true] at h
 have a:=pc rfl
 clear * - a h;omega
private theorem site116 {s:Site} (w:Scored .nq s) (pl:Place .nq s) :
 (((((((((((5*((2*s.K)-(4*s.H)))-(2*s.L))-(4*s.S))+s.a)+s.j)-(s.a%2))+(18*s.i))-(4*s.b))+(2*(s.d+(2*s.C))))+(2*s.w))>=0):=by
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g63
 simp only [ufP,if_true,if_false,Bool.false_eq_true] at h
 have a:=pc rfl
 clear * - a h;omega
private theorem site117 {s:Site} (w:Scored .nq s) (pl:Place .nq s) :
 (((((((((((((8*((2*s.K)-(4*s.H)))-(3*s.L))-(8*s.S))+(2*s.a))+(2*s.d))+(1*s.j))-(2*(s.a%2)))+(28*s.i))+(4*(s.d+(2*s.C))))-(2*s.R))+(2*s.w))+(2*s.E))>=0):=by
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g64
 simp only [ufT,if_true,if_false,Bool.false_eq_true] at h
 have a:=pc rfl
 clear * - a h;omega
private theorem site118 {s:Site} (w:Scored .nq s) (pl:Place .nq s) :
 (((((((((((((((16*((2*s.K)-(4*s.H)))-(6*s.L))-(16*s.S))+(4*s.a))+(6*s.d))+(1*s.j))-(4*(s.a%2)))+(57*s.i))-(1*s.b))+(8*(s.d+(2*s.C))))-(4*s.R))+(1*s.H))+(4*s.w))+(1*s.E))>=0):=by
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g66
 simp only [ufb,if_true,if_false,Bool.false_eq_true] at h
 have a:=pc rfl
 clear * - a h;omega
private theorem site119 {s:Site} (w:Scored .nq s) (pl:Place .nq s) :
 (((((((((((((12*((2*s.K)-(4*s.H)))-(4*s.L))-(10*s.S))+s.a)+(4*s.d))-(s.a%2))+(49*s.i))-(8*s.b))+(4*(s.d+(2*s.C))))-(2*s.R))+s.T)+(2*s.w))>=0):=by
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g62
 simp only [ufS,if_true,if_false,Bool.false_eq_true] at h
 have a:=pc rfl
 clear * - a h;omega
private theorem site120 {s:Site} (w:Scored .nq s) (pl:Place .nq s) :
 (((((((((((((5*((2*s.K)-(4*s.H)))-(3*s.L))-(6*s.S))+(4*s.a))+(3*s.j))-(4*(s.a%2)))+(20*s.i))-(1*s.b))+(6*(s.d+(2*s.C))))-(4*s.R))+(2*s.H))+(4*s.w))>=0):=by
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g67
 simp only [ufH,if_true,if_false,Bool.false_eq_true] at h
 have a:=pc rfl
 clear * - a h;omega
private theorem site124 {s:Site} (w:Scored .nq s) (pl:Place .nq s) :
 ((((((((((((7*((2*s.K)-(4*s.H)))-(3*s.L))-(6*s.S))+(1*s.a))+(3*s.d))-(1*(s.a%2)))+(25*s.i))-(1*s.b))+(3*(s.d+(2*s.C))))-(2*s.R))+(2*s.w))>=0):=by
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g65
 simp only [ufK,if_true,if_false,Bool.false_eq_true] at h
 have a:=pc rfl
 clear * - a h;omega
private theorem site149 {s:Site} (w:Scored .nr s) (pl:Place .nr s) :
 ((((((((((((((17*((2*s.K)-(4*s.H)))-(3*s.L))-(19*s.S))+(4*s.a))+(7*s.d))+(1*s.j))-(4*(s.a%2)))+(60*s.i))-(8*s.b))+(8*s.aa))+(1*(s.d+(2*s.C))))-(1*s.R))+(4*s.v))>=0):=by
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g64
 simp only [ufT,if_true,if_false,Bool.false_eq_true] at h
 have a:=pc rfl
 clear * - a h;omega
private theorem site150 {s:Site} (w:Scored .nr s) (pl:Place .nr s) :
 (((((((((((((74*((2*s.K)-(4*s.H)))-(8*s.L))-(92*s.S))+(24*s.a))+(38*s.d))+(6*s.j))-(24*(s.a%2)))+(265*s.i))-(56*s.b))+(50*s.aa))-(3*s.R))+(25*s.v))>=0):=by
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g65
 simp only [ufK,if_true,if_false,Bool.false_eq_true] at h
 have a:=pc rfl
 clear * - a h;omega
private theorem site151 {s:Site} (w:Scored .nr s) (pl:Place .nr s) :
 (((((((((((((161*((2*s.K)-(4*s.H)))-(26*s.L))-(188*s.S))+(42*s.a))+(86*s.d))-(42*(s.a%2)))+(568*s.i))-(68*s.b))+(68*s.aa))+(18*(s.d+(2*s.C))))-(6*s.R))+(34*s.v))>=0):=by
 obtain ⟨p,_,_,_,_,_,_,_,_,_,pc,eq,q⟩:=w
 have h:=q.g66
 simp only [ufb,if_true,if_false,Bool.false_eq_true] at h
 have a:=pc rfl
 clear * - a h;omega
private theorem site161 {s:Site} (w:Scored .nr s) (pl:Place .nr s) :
 (((1*s.j)+(1*s.i))>=0):=by
 obtain ⟨_,r,_⟩:=pl.cell
 have d:=r.data
 have:=d.site
 have:=d.leading
 have:=d.middle
 have:=d.source
 have:=d.factor
 omega
structure Q22Pending (s : Site) : Prop where
 h83:((s.ly%4)=0)
 h84:((((((s.j+(2*s.g))+s.T)-s.a)-(2*s.R))%4)=0)
 h90:(((((s.K-s.a)-(2*s.R))+((((s.j+(2*s.g))+s.T)-s.a)-(2*s.R)))%8)=0)
 h98:(((((((((((((17*((2*s.K)-(4*s.H)))-s.L)-(20*s.S))+(5*s.a))+(10*s.d))-(3*s.j))-(3*(s.a%2)))+(56*s.i))-(8*s.b))+s.bb)+(2*s.R))+(4*s.H))>=0)
private theorem Q22Pending.finish {s:Site} (p:Q22Pending s) (w:Scored .eight s) (pl:Place .eight s) :
 Q22Extra s:=
 ⟨p.h83,p.h84,p.h90,site91 w pl,site92 w pl,site93 w pl,site94 w pl,site95 w pl,site96 w pl,site97 w pl,p.h98⟩
structure Q23Pending (s : Site) : Prop where
 h64:(((s.R-s.T)%4)=0)
 h82:((((s.K-s.a)-(2*s.R))%4)=0)
 h83:((s.ly%4)=0)
 h99:(((s.R-s.T)%8)=0)
 h87:((((((((((9*((2*s.K)-(4*s.H)))-s.L)-(10*s.S))+(2*s.a))+(4*s.d))-s.j)-(3*(s.a%2)))+(31*s.i))+(3*s.H))>=0)
private theorem Q23Pending.finish {s:Site} (p:Q23Pending s) (w:Scored .eight s) (pl:Place .eight s) :
 Q23Extra s:=
 ⟨p.h64,p.h82,p.h83,p.h99,site92 w pl,site93 w pl,site97 w pl,p.h87⟩
structure Q24Pending (s : Site) : Prop where
 h82:((((s.K-s.a)-(2*s.R))%4)=0)
 h83:((s.ly%4)=0)
 h84:((((((s.j+(2*s.g))+s.T)-s.a)-(2*s.R))%4)=0)
 h99:(((s.R-s.T)%8)=0)
 h98:(((((((((((((17*((2*s.K)-(4*s.H)))-s.L)-(20*s.S))+(5*s.a))+(10*s.d))-(3*s.j))-(3*(s.a%2)))+(56*s.i))-(8*s.b))+s.bb)+(2*s.R))+(4*s.H))>=0)
private theorem Q24Pending.finish {s:Site} (p:Q24Pending s) (w:Scored .eight s) (pl:Place .eight s) :
 Q24Extra s:=
 ⟨p.h82,p.h83,p.h84,p.h99,site91 w pl,site92 w pl,site93 w pl,site94 w pl,site101 w pl,site95 w pl,site96 w pl,site97 w pl,p.h98⟩
structure Q26Pending (s : Site) : Prop where
 h113:(((s.R-s.T)-((s.R-s.T)%4))<=s.Pay)
 h115:((((((((((((((4*((2*s.K)-(4*s.H)))-(1*s.L))+(2*s.a))+(2*s.j))-(2*(s.a%2)))+(22*s.i))-(6*s.b))+(4*(s.d+(2*s.C))))-(1*s.R))+(8*s.H))+(6*s.T))+(1*s.w))+(3*s.Pay))>=0)
private theorem Q26Pending.finish {s:Site} (p:Q26Pending s) (w:Scored .nq s) (pl:Place .nq s) :
 Q26Extra s:=
 ⟨p.h113,site114 w pl,p.h115,site116 w pl,site117 w pl,site118 w pl,site119 w pl,site120 w pl⟩
structure Q27Pending (s : Site) : Prop where
 h123:((((((((((((((38*((2*s.K)-(4*s.H)))-(21*s.L))-(43*s.S))+(17*s.a))-(10*s.d))+(24*s.j))-(17*(s.a%2)))+(130*s.i))-(8*s.b))+(38*(s.d+(2*s.C))))-(31*s.R))+(21*s.H))+(32*s.w))>=0)
 h125:(((((((((((4*((2*s.K)-(4*s.H)))+((-1)*s.L))+((-5)*s.S))+(1*s.a))+(2*s.d))+((-1)*(s.a%2)))+(14*s.i))+(2*(s.d+(2*s.C))))+((-1)*s.R))+(1*s.w))>=0)
 h126:((((((((((-2)*s.S)+(1*s.a))+(3*s.d))-(1*(s.a%2)))+(4*s.i))+(3*(s.d+(2*s.C))))+(2*s.H))+(2*s.E))>=0)
 h127:(((((((((((((21*((2*s.K)-(4*s.H)))-(8*s.L))-(22*s.S))+(8*s.a))+(5*s.j))-(8*(s.a%2)))+(70*s.i))-(13*s.b))+(10*(s.d+(2*s.C))))-(12*s.R))+(33*s.H))+(13*s.w))>=0)
private theorem Q27Pending.finish {s:Site} (p:Q27Pending s) (w:Scored .nq s) (pl:Place .nq s) :
 Q27Extra s:=
 ⟨site114 w pl,p.h123,site116 w pl,site124 w pl,p.h125,p.h126,site120 w pl,p.h127⟩
structure Q29Pending (s : Site) : Prop where
 h99:(((s.R-s.T)%8)=0)
 h128:((s.G-(s.G%2))<=s.sec)
 h129:(((((s.U-s.T)-s.bb)-(((s.U-s.T)-s.bb)%2))+(2*s.bb))<=s.sec)
 h123:((((((((((((((38*((2*s.K)-(4*s.H)))-(21*s.L))-(43*s.S))+(17*s.a))-(10*s.d))+(24*s.j))-(17*(s.a%2)))+(130*s.i))-(8*s.b))+(38*(s.d+(2*s.C))))-(31*s.R))+(21*s.H))+(32*s.w))>=0)
 h130:(((((((0+(1*((2*s.K)-(4*s.H))))+((-1)*s.L))+(3*s.i))+((-1)*s.R))+(1*s.w))+(2*s.sec))>=0)
private theorem Q29Pending.finish {s:Site} (p:Q29Pending s) (w:Scored .nq s) (pl:Place .nq s) :
 Q29Extra s:=
 ⟨p.h99,p.h128,p.h129,p.h123,site116 w pl,p.h130,site120 w pl⟩
structure Q31Pending (s : Site) : Prop where
 h134:(((s.G-s.bb)%4)=0)
 h123:((((((((((((((38*((2*s.K)-(4*s.H)))-(21*s.L))-(43*s.S))+(17*s.a))-(10*s.d))+(24*s.j))-(17*(s.a%2)))+(130*s.i))-(8*s.b))+(38*(s.d+(2*s.C))))-(31*s.R))+(21*s.H))+(32*s.w))>=0)
 h135:(((((((((((4*((2*s.K)-(4*s.H)))-s.L)-(4*s.S))+s.a)+s.d)-(s.a%2))+(14*s.i))-(4*s.b))+(s.d+(2*s.C)))+s.w)>=0)
 h136:((((((((0+(2*((2*s.K)-(4*s.H))))+((-1)*s.L))+((-1)*s.S))+(6*s.i))+((-1)*s.R))+(1*s.H))+(1*s.w))>=0)
 h137:(((((((((((((16*((2*s.K)-(4*s.H)))-(5*s.L))-(18*s.S))+(5*s.a))+(6*s.d))+(1*s.j))-(5*(s.a%2)))+(55*s.i))+(8*(s.d+(2*s.C))))-(6*s.R))+(11*s.H))+(6*s.w))>=0)
private theorem Q31Pending.finish {s:Site} (p:Q31Pending s) (w:Scored .nq s) (pl:Place .nq s) :
 Q31Extra s:=
 ⟨p.h134,site114 w pl,p.h123,site117 w pl,site124 w pl,site118 w pl,site119 w pl,p.h135,p.h136,site120 w pl,p.h137⟩
structure Q34Pending (s : Site) : Prop where
 h99:(((s.R-s.T)%8)=0)
 h131:(((s.R-s.T)-((s.R-s.T)%16))<=s.Pay)
 h145:((s.G%4)=0)
 h146:(((((((((((((4*((2*s.K)-(4*s.H)))-s.L)-(5*s.S))+s.a)+s.d)+(2*s.j))-(s.a%2))+(16*s.i))-(3*s.b))+(s.d+(2*s.C)))-s.R)+(2*(s.v+(2*s.aa))))>=0)
 h147:(((((((((((((4*((2*s.K)-(4*s.H)))-s.L)-(5*s.S))+s.a)+s.d)+(2*s.j))-(s.a%2))+(16*s.i))-(4*s.b))+(s.d+(2*s.C)))-s.R)+(2*(s.v+(2*s.aa))))>=0)
 h148:(((((((((((((21*((2*s.K)-(4*s.H)))-(4*s.L))-(24*s.S))+(4*s.a))+(11*s.d))-(4*(s.a%2)))+(74*s.i))-(8*s.b))+(8*s.aa))+(3*(s.d+(2*s.C))))-(2*s.R))+(4*s.v))>=0)
 h152:((((((((((2*((2*s.K)-(4*s.H)))+((-2)*s.S))+(1*s.a))+(1*s.j))+((-1)*(s.a%2)))+(11*s.i))+(2*(s.d+(2*s.C))))+(2*s.T))+(1*s.Pay))>=0)
 h153:(((((((((((0+(2*((2*s.K)-(4*s.H))))+((-1)*s.S))+(1*s.a))+((-1)*s.d))+(1*s.j))+((-1)*(s.a%2)))+(8*s.i))+(1*(s.d+(2*s.C))))+(2*s.T))+(1*s.Pay))>=0)
 h154:((((((((((((((25*((2*s.K)-(4*s.H)))-(5*s.L))-(28*s.S))+(6*s.a))+(12*s.d))-(6*(s.a%2)))+(87*s.i))-(9*s.b))+(8*s.aa))+(4*(s.d+(2*s.C))))-(2*s.R))+(21*s.H))+(4*s.v))>=0)
 h155:((((((((((((((38*((2*s.K)-(4*s.H)))-(6*s.L))-(44*s.S))+(10*s.a))+(22*s.d))-(4*s.j))-(10*(s.a%2)))+(131*s.i))-(15*s.b))+(8*s.aa))+(6*(s.d+(2*s.C))))-(1*s.R))+(4*s.v))>=0)
 h156:(((((((((((((((((17*((2*s.K)-(4*s.H)))-(4*s.L))-(13*s.S))+(4*s.a))+(8*s.d))+(1*s.j))-(4*(s.a%2)))+(80*s.i))-(25*s.b))+(6*s.aa))+(4*(s.d+(2*s.C))))-(2*s.R))+(32*s.H))+(6*s.T))+(3*s.v))+(3*s.Pay))>=0)
private theorem Q34Pending.finish {s:Site} (p:Q34Pending s) (w:Scored .nr s) (pl:Place .nr s) :
 Q34Extra s:=
 ⟨p.h99,p.h131,p.h145,p.h146,p.h147,p.h148,site149 w pl,site150 w pl,site151 w pl,p.h152,p.h153,p.h154,p.h155,p.h156⟩
structure Q39Pending (s : Site) : Prop where
 h64:(((s.R-s.T)%4)=0)
 h160:(((s.R-s.T)-((s.R-s.T)%8))<=s.Pay)
 h146:(((((((((((((4*((2*s.K)-(4*s.H)))-s.L)-(5*s.S))+s.a)+s.d)+(2*s.j))-(s.a%2))+(16*s.i))-(3*s.b))+(s.d+(2*s.C)))-s.R)+(2*(s.v+(2*s.aa))))>=0)
 h147:(((((((((((((4*((2*s.K)-(4*s.H)))-s.L)-(5*s.S))+s.a)+s.d)+(2*s.j))-(s.a%2))+(16*s.i))-(4*s.b))+(s.d+(2*s.C)))-s.R)+(2*(s.v+(2*s.aa))))>=0)
 h148:(((((((((((((21*((2*s.K)-(4*s.H)))-(4*s.L))-(24*s.S))+(4*s.a))+(11*s.d))-(4*(s.a%2)))+(74*s.i))-(8*s.b))+(8*s.aa))+(3*(s.d+(2*s.C))))-(2*s.R))+(4*s.v))>=0)
 h154:((((((((((((((25*((2*s.K)-(4*s.H)))-(5*s.L))-(28*s.S))+(6*s.a))+(12*s.d))-(6*(s.a%2)))+(87*s.i))-(9*s.b))+(8*s.aa))+(4*(s.d+(2*s.C))))-(2*s.R))+(21*s.H))+(4*s.v))>=0)
 h162:(((((((((((((((((9*((2*s.K)-(4*s.H)))-(1*s.L))-(10*s.S))+(2*s.a))+(3*s.d))+(5*s.j))-(2*(s.a%2)))+(36*s.i))+(3*s.b))+(10*s.aa))+(2*(s.d+(2*s.C))))-(4*s.R))+(12*s.H))+(4*s.T))+(5*s.v))+(2*s.Pay))>=0)
 h163:(((((((((((((((((16*((2*s.K)-(4*s.H)))-(2*s.L))-(17*s.S))+(6*s.a))+(10*s.d))+(1*s.j))-(6*(s.a%2)))+(60*s.i))-(9*s.b))+(6*s.aa))+(7*(s.d+(2*s.C))))-(1*s.R))+(16*s.H))+(6*s.T))+(3*s.v))+(3*s.Pay))>=0)
private theorem Q39Pending.finish {s:Site} (p:Q39Pending s) (w:Scored .nr s) (pl:Place .nr s) :
 Q39Extra s:=
 ⟨p.h64,p.h160,p.h146,p.h147,p.h148,site149 w pl,site150 w pl,site151 w pl,site161 w pl,p.h154,p.h162,p.h163⟩
structure uDfwPending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g18cap:(∑ i ∈ A,g18 (v i))<=0
 g20cap:(∑ i ∈ A,g20 (v i))<=0
 g26cap:(∑ i ∈ A,g26 (v i))<=0
structure uDgjPending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g56cap:(∑ i ∈ A,g56 (v i))<=0
structure uDf0Pending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g76cap:(∑ i ∈ A,g76 (v i))<=(x.b-4*x.r)
structure uDgXPending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g90cap:(∑ i ∈ A,g90 (v i))<=(x.b-4*x.r)
 g91cap:(∑ i ∈ A,g91 (v i))<=(x.b-4*x.r)
structure uDgYPending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g94cap:(∑ i ∈ A,g94 (v i))<=(x.b-4*x.r)
 g95cap:(∑ i ∈ A,g95 (v i))<=(x.b-4*x.r)
 g90cap:(∑ i ∈ A,g90 (v i))<=(x.b-4*x.r)
structure uDgZPending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g97cap:(∑ i ∈ A,g97 (v i))<=(x.b-4*x.r)
 g100cap:(∑ i ∈ A,g100 (v i))<=0
 g101cap:(∑ i ∈ A,g101 (v i))<=(x.b-4*x.r)
 g106cap:(∑ i ∈ A,g106 (v i))<=0
structure uDgaPending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g111cap:(∑ i ∈ A,g111 (v i))<=12*(x.u-(x.fo-x.d)/2)
 g112cap:(∑ i ∈ A,g112 (v i))<=14*(x.u-(x.fo-x.d)/2)
 product:524288+x.o-x.j<=x.k+2*(x.p-x.v)\/1048576<=4*(x.p-x.v)+x.k+2*(x.r+x.j+x.u-x.y)
 g106cap:(∑ i ∈ A,g106 (v i))<=0
structure uDgbPending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g115cap:(∑ i ∈ A,g115 (v i))<=2*(x.u-(x.fo-x.d)/2)
 g117cap:(∑ i ∈ A,g117 (v i))<=1
structure uDgcPending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g115cap:(∑ i ∈ A,g115 (v i))<=2*(x.u-(x.fo-x.d)/2)
 g117cap:(∑ i ∈ A,g117 (v i))<=1
structure uDgdPending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g115cap:(∑ i ∈ A,g115 (v i))<=2*(x.u-(x.fo-x.d)/2)
 g122cap:(∑ i ∈ A,g122 (v i))<=2*(x.u-(x.fo-x.d)/2)
structure uDgePending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g115cap:(∑ i ∈ A,g115 (v i))<=2*(x.u-(x.fo-x.d)/2)
 g122cap:(∑ i ∈ A,g122 (v i))<=2*(x.u-(x.fo-x.d)/2)
structure uDgBPending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g161cap:(∑ i ∈ A,g161 (v i))<=38*(x.u-(x.fo-x.d)/2)
structure uDgUPending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g180cap:(∑ i ∈ A,g180 (v i))<=0
 g181cap:(∑ i ∈ A,g181 (v i))<=0
 g182cap:(∑ i ∈ A,g182 (v i))<=(x.b-4*x.r)
structure uDgVPending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g184cap:(∑ i ∈ A,g184 (v i))<=0
 g185cap:(∑ i ∈ A,g185 (v i))<=0
structure uDgMPending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g174cap:(∑ i ∈ A,g174 (v i))<=0
 g203cap:(∑ i ∈ A,g203 (v i))<=6*(x.u-(x.fo-x.d)/2)
 leading:let a:=x.a+x.h+2*x.fo;let b:=3*x.j+4*x.y;let d:=2*x.j+2*x.P;(a=b/\d<=a)\/(b=d/\a<=b)\/(a=d/\b<=a)
 g207cap:(∑ i ∈ A,g207 (v i))<=0
 g172cap:(∑ i ∈ A,g172 (v i))<=0
structure uDfxPending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g230cap:(∑ i ∈ A,g230 (v i))<=14+2*(x.u-(x.fo-x.d)/2)
 g231cap:(∑ i ∈ A,g231 (v i))<=7+(x.u-(x.fo-x.d)/2)
 q22 : ∀ i ∈ A,Q22Pending (v i)
structure uDfyPending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g235cap:(∑ i ∈ A,g235 (v i))<=0
 q23 : ∀ i ∈ A,Q23Pending (v i)
 q24 : ∀ i ∈ A,Q24Pending (v i)
structure uDf6Pending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 q26 : ∀ i ∈ A,Q26Pending (v i)
structure uDgCPending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g243cap:(∑ i ∈ A,g243 (v i))<=0
 g244cap:(∑ i ∈ A,g244 (v i))<=0
 q27 : ∀ i ∈ A,Q27Pending (v i)
structure uDgDPending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g247cap:(∑ i ∈ A,g247 (v i))<=6*(x.u-(x.fo-x.d)/2)
 g248cap:(∑ i ∈ A,g248 (v i))<=6*(x.u-(x.fo-x.d)/2)
 g146cap:(∑ i ∈ A,g146 (v i))<=0
structure uDgEPending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g251cap:(∑ i ∈ A,g251 (v i))<=(x.b-4*x.r)
 g252cap:(∑ i ∈ A,g252 (v i))<=0
 g253cap:(∑ i ∈ A,g253 (v i))<=6*(x.u-(x.fo-x.d)/2)
 q29 : ∀ i ∈ A,Q29Pending (v i)
structure uDgHPending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g264cap:(∑ i ∈ A,g264 (v i))<=(x.b-4*x.r)
 g256cap:(∑ i ∈ A,g256 (v i))<=0
 g257cap:(∑ i ∈ A,g257 (v i))<=(x.b-4*x.r)
 g258cap:(∑ i ∈ A,g258 (v i))<=0
 g259cap:(∑ i ∈ A,g259 (v i))<=9*(x.b-4*x.r)
 q31 : ∀ i ∈ A,Q31Pending (v i)
structure uDgQPending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g272cap:(∑ i ∈ A,g272 (v i))<=0
 g273cap:(∑ i ∈ A,g273 (v i))<=3*(x.b-4*x.r)
 g274cap:(∑ i ∈ A,g274 (v i))<=(x.b-4*x.r)
 g207cap:(∑ i ∈ A,g207 (v i))<=0
 q34 : ∀ i ∈ A,Q34Pending (v i)
structure uDgTPending (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 g281cap:(∑ i ∈ A,g281 (v i))<=2*(x.b-4*x.r)
 g282cap:(∑ i ∈ A,g282 (v i))<=3*(x.b-4*x.r)
 g278cap:(∑ i ∈ A,g278 (v i))<=0
 poles:let a:=1048576+2*x.o+x.d-x.fo-x.e;let b:=1048576-2*x.r+2*x.y+x.d-x.P;a<=2*x.Zz\/b<=2*x.Zz\/a=b
 q39 : ∀ i ∈ A,Q39Pending (v i)
def Pending (A:Finset ι) (v : ι->Site) (x:Point):Route->Prop
 | .uDfw => uDfwPending A v x
 | .uDgi => True
 | .uDgj => uDgjPending A v x
 | .uDfz => Branch A v x .uDfz
 | .uDf0 => uDf0Pending A v x
 | .uDgW => Branch A v x .uDgW
 | .uDgX => uDgXPending A v x
 | .uDgY => uDgYPending A v x
 | .uDgZ => uDgZPending A v x
 | .uDga => uDgaPending A v x
 | .uDgb => uDgbPending A v x
 | .uDgc => uDgcPending A v x
 | .uDgd => uDgdPending A v x
 | .uDge => uDgePending A v x
 | .uDgf => True
 | .uDf4 => Branch A v x .uDf4
 | .uDf5 => True
 | .uDf7 => Branch A v x .uDf7
 | .uDf8 => Branch A v x .uDf8
 | .uDf9 => Branch A v x .uDf9
 | .uDgA => Branch A v x .uDgA
 | .uDgB => uDgBPending A v x
 | .uDgG => Branch A v x .uDgG
 | .uDgI => Branch A v x .uDgI
 | .uDgK => Branch A v x .uDgK
 | .uDgN => Branch A v x .uDgN
 | .uDgO => Branch A v x .uDgO
 | .uDgU => uDgUPending A v x
 | .uDgV => uDgVPending A v x
 | .uDf3 => Branch A v x .uDf3
 | .uDgM => uDgMPending A v x
 | .uDgL => Branch A v x .uDgL
 | .uDf1 => Branch A v x .uDf1
 | .uDf2 => Branch A v x .uDf2
 | .uDfx => uDfxPending A v x
 | .uDfy => uDfyPending A v x
 | .uDgg => Branch A v x .uDgg
 | .uDf6 => uDf6Pending A v x
 | .uDgC => uDgCPending A v x
 | .uDgD => uDgDPending A v x
 | .uDgE => uDgEPending A v x
 | .uDgF => Branch A v x .uDgF
 | .uDgH => uDgHPending A v x
 | .uDgJ => Branch A v x .uDgJ
 | .uDgP => Branch A v x .uDgP
 | .uDgQ => uDgQPending A v x
 | .uDgR => Branch A v x .uDgR
 | .uDgS => Branch A v x .uDgS
 | .uDgT => uDgTPending A v x
 | .uDgh => Branch A v x .uDgh
theorem completeBranch (r:Route) (o:Orders (tag r) A v x) (h:Caps (tag r) x) (f:Frame x)
 (z:(tag r).zero=true->Zero x) (p : ∀ i ∈ A,Scored (tag r) (v i)) (b:Pending A v x r) :
 Branch A v x r:=by
 cases r with
 | uDfw => change uDfwData _ _ _;exact ⟨total17 o h f z p,b.g18cap,b.g20cap,b.g26cap,total30 o h f z p,total31 o h f z p,total32 o h f z p,total33 o h f z p⟩
 | uDgi => change uDgiData _ _ _;exact ⟨total49 o h f z p,total50 o h f z p,total51 o h f z p⟩
 | uDgj => change uDgjData _ _ _;exact ⟨b.g56cap,total57 o h f z p,total58 o h f z p⟩
 | uDfz => exact b
 | uDf0 => change uDf0Data _ _ _;exact ⟨total75 o h f z p,b.g76cap,total79 o h f z p⟩
 | uDgW => exact b
 | uDgX => change uDgXData _ _ _;exact ⟨b.g90cap,b.g91cap,total92 o h f z p⟩
 | uDgY => change uDgYData _ _ _;exact ⟨b.g94cap,b.g95cap,total92 o h f z p,b.g90cap⟩
 | uDgZ => change uDgZData _ _ _;exact ⟨b.g97cap,total98 o h f z p,total99 o h f z p,b.g100cap,b.g101cap,total104 o h f z p,total105 o h f z p,b.g106cap,total107 o h f z p,total108 o h f z p⟩
 | uDga => change uDgaData _ _ _;exact ⟨total98 o h f z p,total110 o h f z p,total99 o h f z p,b.g111cap,b.g112cap,b.product,total104 o h f z p,total105 o h f z p,b.g106cap,total108 o h f z p⟩
 | uDgb => change uDgbData _ _ _;exact ⟨b.g115cap,total116 o h f z p,b.g117cap,total119 o h f z p⟩
 | uDgc => change uDgcData _ _ _;exact ⟨b.g115cap,total116 o h f z p,b.g117cap,total119 o h f z p⟩
 | uDgd => change uDgdData _ _ _;exact ⟨b.g115cap,b.g122cap,total119 o h f z p⟩
 | uDge => change uDgeData _ _ _;exact ⟨b.g115cap,b.g122cap,total119 o h f z p⟩
 | uDgf => change uDgfData _ _ _;exact ⟨total124 o h f z p,total126 o h f z p⟩
 | uDf4 => exact b
 | uDf5 => change uDf5Data _ _ _;exact ⟨total138 o h f z p⟩
 | uDf7 => exact b
 | uDf8 => exact b
 | uDf9 => exact b
 | uDgA => exact b
 | uDgB => change uDgBData _ _ _;exact ⟨b.g161cap,total162 o h f z p⟩
 | uDgG => exact b
 | uDgI => exact b
 | uDgK => exact b
 | uDgN => exact b
 | uDgO => exact b
 | uDgU => change uDgUData _ _ _;exact ⟨b.g180cap,b.g181cap,b.g182cap,total183 o h f z p⟩
 | uDgV => change uDgVData _ _ _;exact ⟨b.g184cap,b.g185cap,total186 o h f z p⟩
 | uDf3 => exact b
 | uDgM => change uDgMData _ _ _;exact ⟨b.g174cap,b.g203cap,b.leading,b.g207cap,total208 o h f z p,b.g172cap⟩
 | uDgL => exact b
 | uDf1 => exact b
 | uDf2 => exact b
 | uDfx => change uDfxData _ _ _;exact ⟨total17 o h f z p,b.g230cap,b.g231cap,fun i hi => (b.q22 i hi).finish (p i hi) (o.atSite i hi)⟩
 | uDfy => change uDfyData _ _ _;exact ⟨total30 o h f z p,b.g235cap,total17 o h f z p,fun i hi => (b.q23 i hi).finish (p i hi) (o.atSite i hi),fun i hi => (b.q24 i hi).finish (p i hi) (o.atSite i hi)⟩
 | uDgg => exact b
 | uDf6 => change uDf6Data _ _ _;exact ⟨fun i hi => (b.q26 i hi).finish (p i hi) (o.atSite i hi)⟩
 | uDgC => change uDgCData _ _ _;exact ⟨b.g243cap,b.g244cap,fun i hi => (b.q27 i hi).finish (p i hi) (o.atSite i hi)⟩
 | uDgD => change uDgDData _ _ _;exact ⟨b.g247cap,b.g248cap,total249 o h f z p,b.g146cap⟩
 | uDgE => change uDgEData _ _ _;exact ⟨b.g251cap,b.g252cap,b.g253cap,fun i hi => (b.q29 i hi).finish (p i hi) (o.atSite i hi)⟩
 | uDgF => exact b
 | uDgH => change uDgHData _ _ _;exact ⟨b.g264cap,b.g256cap,b.g257cap,b.g258cap,b.g259cap,fun i hi => (b.q31 i hi).finish (p i hi) (o.atSite i hi)⟩
 | uDgJ => exact b
 | uDgP => exact b
 | uDgQ => change uDgQData _ _ _;exact ⟨b.g272cap,b.g273cap,b.g274cap,b.g207cap,total208 o h f z p,fun i hi => (b.q34 i hi).finish (p i hi) (o.atSite i hi)⟩
 | uDgR => exact b
 | uDgS => exact b
 | uDgT => change uDgTData _ _ _;exact ⟨b.g281cap,b.g282cap,b.g278cap,b.poles,fun i hi => (b.q39 i hi).finish (p i hi) (o.atSite i hi)⟩
 | uDgh => exact b
def Choice (A:Finset ι) (u : ι->Raw) (b : ι->Extra) (x:Point) (paid:Prop) (c:Tag) (flag:Bool):=
 if c=.ha/\flag=false then Prices x paid .uDgh
 else if c=.hb then Prices x paid .uDgi
 else if c=.qb then Prices x paid .uDgf
 else if c=.np then Prices x paid .uDf5
 else ∃ r:Route,tag r=c/\Pending A (views u b) x r/\Prices x paid r
theorem completeSelection {c:Tag} {u : ι->Raw} {b : ι->Extra} {paid:Prop} {flag:Bool}
 (s:Sums c A u x) (h:Caps c x) (f:Frame x) (z:c.zero=true->Zero x)
 (w : ∀ i ∈ A,Scored c (views u b i)) (pick:Choice A u b x paid c flag) :
 Selected A u b x paid c flag:=by
 unfold Choice at pick
 unfold Selected
 split
 ·rename_i eq
  rw [if_pos eq] at pick
  exact pick
 ·rename_i ne
  rw [if_neg ne] at pick
  have ready : ∃ r:Route,tag r=c/\Pending A (views u b) x r/\Prices x paid r:=by
   split at pick
   ·rename_i e;subst c;exact ⟨.uDgi,rfl,True.intro,pick⟩
   split at pick
   ·rename_i e;subst c;exact ⟨.uDgf,rfl,True.intro,pick⟩
   split at pick
   ·rename_i e;subst c;exact ⟨.uDf5,rfl,True.intro,pick⟩
   exact pick
  obtain ⟨r,rfl,rest,p⟩:=ready
  exact ⟨r,rfl,completeBranch r (s.orders b) h f z w rest,p⟩
structure AtGrade (c : Tag) (flag active flat pure fine even deeper top : Bool)
 (tier:wdb) (s:Site) (p:ℤ):Prop where
 prior:Prior c (2*s.K-4*s.H) s.L s.S s.a s.d s.j s.i s.b s.aa p s.R s.H s.T s.v
 grades:wil c flag active flat pure fine even deeper top tier (2*s.K-4*s.H) s.L s.S
  s.a s.d s.j (s.a%2) s.i s.b s.aa p s.R s.H s.T s.v s.w s.fee s.Pay s.E s.sec
 wide : ∀ n,wep n c flag active flat pure fine even deeper top tier->
  0<=ufq n (2*s.K-4*s.H) s.L s.S s.a s.d s.j (s.a%2) s.i s.b s.aa p s.R s.H s.T s.v s.w s.fee s.Pay s.E s.sec
 pc:c.zero=false->p=s.d+2*s.C
 eq:c.zero=true->s.aa=s.bb
 pl:Place c s
 ord:ulN c flag active (2*s.K) s.j s.L s.a s.g s.aa s.R s.T s.v s.w s.fee
 ratio:(c=.nq\/c=.nr)->uwk flat pure fine s.R s.T s.Pay
 layer:fine=true->if deeper then (s.R-s.T)%32=0/\
  (if top then (s.R-s.T)%64=0 else s.R-s.T-(s.R-s.T)%64<=s.Pay)
  else s.R-s.T-(s.R-s.T)%32<=s.Pay
 more:if even then (s.G-s.bb)%2=0/\s.G%2=0 else s.G-(s.G-s.bb)%2<=s.sec/\s.G-s.G%2<=s.sec
 site:even=true->utv tier s.G s.bb s.sec
 contract:(c=.nq\/c=.nr)->flat=true->wn8 even pure fine tier s.G s.bb s.sec s.R s.T s.U
structure Bounds (c : Tag) (flag : Bool) (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 distance:2*((x.e-2*x.o)/2)=x.e-2*x.o
 height:(x.fo-x.d)/2<=x.u
 fee:x.costF=cap63 c flag x.b ((x.e-2*x.o)/2)
 limit:x.limit=c.limit x.b ((x.e-2*x.o)/2) (x.firstMax-x.y)
 slit:c=.qa->(∑ i ∈ A,(v i).w)<=max (x.a+2*x.r-x.k/2) (x.firstMax-x.y+x.r-((x.e-2*x.o)/2))
 total:c.zero=false->0<=6*(x.k-4*x.v)-2*(1048576+x.o-x.e)-6*x.Zz+x.a+3*x.d-x.z+22*x.p+3*x.P
 leading:c.zero=false->let a:=x.a+x.h+2*x.fo;let b:=3*x.j+4*x.y;let d:=2*x.j+2*x.P
  (a=b/\d<=a)\/(b=d/\a<=b)\/(a=d/\b<=a)
 poles:c.zero=false->let a:=1048576+2*x.o+x.d-x.fo-x.e;let b:=1048576-2*x.r+2*x.y+x.d-x.P
  a<=2*x.Zz\/b<=2*x.Zz\/a=b
structure Batch (c : Tag) (flag active flat pure fine even deeper top : Bool) (tier : wdb)
 (A:Finset ι) (v : ι->Site) (x:Point):Prop where
 atSite : ∀ i ∈ A,∃ p,AtGrade c flag active flat pure fine even deeper top tier (v i) p
 o:Orders c A v x
 f:Frame x
 ch:Charges A v x
 caps:Caps c x
 zero:c.zero=true->Zero x
 bound:Bounds c flag A v x
variable {flag active flat pure fine even deeper top : Bool} {tier : wdb}
theorem Raw.atGrade {u:Raw} {b:Extra} {c:Tag}
 {flag active flat pure fine even deeper top:Bool} {tier:wdb}
 (val:u.Valid c) (ev:u.Evidence c) (loc:Locator (u.view b))
 (pr:Prior c (u.det-4*u.H) u.L (max 0 (-u.U)) u.a u.d u.j u.i u.b u.aa u.P u.R u.H u.T u.v)
 (gd:c.zero=false->u.d+2*min u.g u.G<=u.P)
 (ord:ulN c flag active u.det u.j u.L u.a u.g u.aa u.R u.T u.v u.w u.fee)
 (ratio:u2s c flat u.R u.T b.Pay/\
  ((c=.nq\/c=.nr)->uwk flat pure fine u.R u.T b.Pay))
 (layer:fine=true->if deeper then (u.R-u.T)%32=0/\
  (if top then (u.R-u.T)%64=0 else u.R-u.T-(u.R-u.T)%64<=b.Pay)
  else u.R-u.T-(u.R-u.T)%32<=b.Pay)
 (more:(u.G=0\/u.bb=0)/\(if even then (u.G-u.bb)%2=0/\u.G%2=0
  else u.G-(u.G-u.bb)%2<=b.sec/\u.G-u.G%2<=b.sec))
 (site:even=true->utv tier u.G u.bb b.sec)
 (contract:(c=.nq\/c=.nr)->flat=true->wn8 even pure fine tier u.G u.bb b.sec u.R u.T u.U)
 (g:u.grades b c flag active flat pure fine even deeper top tier) :
 AtGrade c flag active flat pure fine even deeper top tier (u.view b) u.P:=by
 obtain ⟨pl,k,pc⟩:=Raw.place val b
 obtain ⟨_,_,_,t⟩:=val
 have det:ulN c flag active (u.det-4*u.H+4*u.H) u.j u.L u.a u.g u.aa u.R u.T u.v u.w u.fee:=by
  rw [sub_add_cancel];exact ord
 have exc0:0<=u.E:=loc.nonneg
 have exc1 (e:u.e=1) (i:u.i=0) (h:u.H=0) (a:0<u.a):1<=u.E:=by
  have hn:u.E≠0:=fun z => (ne_of_gt a) (loc.grid ⟨e,i,h,z⟩)
  clear * - hn exc0;omega
 refine ⟨?_,?_,?_,fun h => (pc h).symm,fun h => (t.ze h).2.2.2.2.2,pl,
  ?_,ratio.2,layer,more.2,site,contract⟩
 ·rw [k];exact pr
 ·rw [k];exact g
 ·intro n gate
  rw [k]
  exact uBcB gate t pr det ev.small ev.pair gd more.1 ev.loc exc0 exc1 rfl ev.joint ev.polar
   ratio.2 layer more.2 site contract g
 ·rw [k];exact ord
private theorem routef1 (a:Batch .four true active flat pure fine even deeper top tier A v x)
 (test:x.b-4*((x.e-2*x.o)/2)+28<=0) :
 Pending A v x .uDf1:=by
 refine ⟨?_,?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g224 (v i)<=(-8)*(v i).T+(4)*(v i).v+(16)*(v i).fee:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.grades.g63
   simp only [ufP,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g224
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.T
  have b2:=a.o.V
  have b3:=a.o.fee
  have b4:=a.f.cost
  have b5:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b5
  have b6:=a.f.firstCap
  have b7:=a.bound.fee
  simp only [cap63,ite_true,ite_false,Bool.false_eq_true] at b7
  have b8:=(a.zero rfl).odd
  have b9:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9 test;omega
 ·have step (i : ι) (hi:i ∈ A):g225 (v i)<=(-24)*(v i).T+(12)*(v i).v+(68)*(v i).fee:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.grades.g71 true
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g225
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.T
  have b2:=a.o.V
  have b3:=a.o.fee
  have b4:=a.f.cost
  have b5:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b5
  have b6:=a.f.firstCap
  have b7:=a.bound.fee
  simp only [cap63,ite_true,ite_false,Bool.false_eq_true] at b7
  have b8:=(a.zero rfl).odd
  have b9:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9 test;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.eq rfl
  have h:=w.grades.g66
  simp only [ufb,grade,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g226
  clear * - e h;omega
 ·intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·obtain ⟨_,z,_⟩:=w.pl.cell
   obtain ⟨x₁,y₁,u₁,z₁,ex,ey,_,_,_,_,pick⟩:=z.raw.atPlace
   have ly:=w.pl.ly
   have h:=pick.old rfl
   simp only [Tag.route,ucs.Route.point] at h
   clear * - h ly ex ey;omega
  ·obtain ⟨_,z,_⟩:=w.pl.cell
   obtain ⟨x₁,y₁,u₁,z₁,ex,ey,_,_,_,_,pick⟩:=z.raw.atPlace
   have ly:=w.pl.ly
   have h:=pick.old rfl
   simp only [Tag.route,ucs.Route.point] at h
   clear * - h ly ex ey;omega
  ·obtain ⟨_,z,_⟩:=w.pl.cell
   obtain ⟨x₁,y₁,u₁,z₁,ex,ey,_,_,_,_,pick⟩:=z.raw.atPlace
   have ly:=w.pl.ly
   have h:=pick.old rfl
   simp only [Tag.route,ucs.Route.point] at h
   clear * - h ly ex ey;omega
  ·obtain ⟨_,z,_⟩:=w.pl.cell
   obtain ⟨x₁,y₁,u₁,z₁,ex,ey,_,_,_,_,pick⟩:=z.raw.atPlace
   have ly:=w.pl.ly
   have h:=pick.old rfl
   simp only [Tag.route,ucs.Route.point] at h
   clear * - h ly ex ey;omega
  ·obtain ⟨x₁,y₁,u₁,z₁,ex,ey,eu,ez,t⟩:=w.ord
   simp only [unC,ujk,ite_true,ite_false,Bool.false_eq_true] at t
   clear * - t ex eu ez;omega
  ·obtain ⟨x₁,y₁,u₁,z₁,ex,ey,eu,ez,t⟩:=w.ord
   simp only [unC,ujk,ite_true,ite_false,Bool.false_eq_true] at t
   clear * - t ex eu ez;omega
  ·have e:=w.eq rfl
   have h:=w.grades.g66
   simp only [ufb,grade,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
  ·have e:=w.eq rfl
   obtain ⟨_,sc,ey⟩:=(w.prior.2 rfl).2
   have h:=(sc true).1
   simp only [Tag.route,ucs.score,ucs.uey,ucs.ufZ,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
  ·have e:=w.eq rfl
   obtain ⟨_,sc,ey⟩:=(w.prior.2 rfl).2
   have h:=(sc true).2
   simp only [Tag.route,ucs.score,ucs.uey,ucs.ufZ,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
private theorem routef2 (a:Batch .four true active flat pure fine even deeper top tier A v x)
 (test:0 < x.b-4*((x.e-2*x.o)/2)+28) :
 Pending A v x .uDf2:=by
 refine ⟨?_,?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g228 (v i)<=(-1)*(v i).j+(-2)*(v i).aa+(-6)*(v i).T+(-1)*(v i).L+(2)*(v i).v+(8)*(v i).fee:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.grades.g63
   simp only [ufP,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g228
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.first
  have b2:=a.o.den
  have b3:=a.o.T
  have b4:=a.o.sumL
  have b5:=a.o.V
  have b6:=a.o.fee
  have b7:=a.f.cost
  have b8:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b8
  have b9:=a.f.firstCap
  have b10:=a.bound.fee
  simp only [cap63,ite_true,ite_false,Bool.false_eq_true] at b10
  have b11:=a.f.first
  have b12:=a.bound.distance
  have b13:=(a.zero rfl).odd
  have b14:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 test;omega
 ·have step (i : ι) (hi:i ∈ A):g229 (v i)<=(-34)*(v i).j+(-68)*(v i).aa+(-164)*(v i).T+(-34)*(v i).L+(48)*(v i).v+(272)*(v i).fee:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.grades.g71 true
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g229
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.first
  have b2:=a.o.den
  have b3:=a.o.T
  have b4:=a.o.sumL
  have b5:=a.o.V
  have b6:=a.o.fee
  have b7:=a.f.cost
  have b8:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b8
  have b9:=a.f.firstCap
  have b10:=a.bound.fee
  simp only [cap63,ite_true,ite_false,Bool.false_eq_true] at b10
  have b11:=a.f.first
  have b12:=a.bound.distance
  have b13:=(a.zero rfl).odd
  have b14:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 test;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.eq rfl
  have h:=w.grades.g66
  simp only [ufb,grade,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g226
  clear * - e h;omega
 ·intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·obtain ⟨_,z,_⟩:=w.pl.cell
   obtain ⟨x₁,y₁,u₁,z₁,ex,ey,_,_,_,_,pick⟩:=z.raw.atPlace
   have ly:=w.pl.ly
   have h:=pick.old rfl
   simp only [Tag.route,ucs.Route.point] at h
   clear * - h ly ex ey;omega
  ·obtain ⟨_,z,_⟩:=w.pl.cell
   obtain ⟨x₁,y₁,u₁,z₁,ex,ey,_,_,_,_,pick⟩:=z.raw.atPlace
   have ly:=w.pl.ly
   have h:=pick.old rfl
   simp only [Tag.route,ucs.Route.point] at h
   clear * - h ly ex ey;omega
  ·obtain ⟨_,z,_⟩:=w.pl.cell
   obtain ⟨x₁,y₁,u₁,z₁,ex,ey,_,_,_,_,pick⟩:=z.raw.atPlace
   have ly:=w.pl.ly
   have h:=pick.old rfl
   simp only [Tag.route,ucs.Route.point] at h
   clear * - h ly ex ey;omega
  ·obtain ⟨_,z,_⟩:=w.pl.cell
   obtain ⟨x₁,y₁,u₁,z₁,ex,ey,_,_,_,_,pick⟩:=z.raw.atPlace
   have ly:=w.pl.ly
   have h:=pick.old rfl
   simp only [Tag.route,ucs.Route.point] at h
   clear * - h ly ex ey;omega
  ·obtain ⟨x₁,y₁,u₁,z₁,ex,ey,eu,ez,t⟩:=w.ord
   simp only [unC,ujk,ite_true,ite_false,Bool.false_eq_true] at t
   clear * - t ex eu ez;omega
  ·obtain ⟨x₁,y₁,u₁,z₁,ex,ey,eu,ez,t⟩:=w.ord
   simp only [unC,ujk,ite_true,ite_false,Bool.false_eq_true] at t
   clear * - t ex eu ez;omega
  ·have e:=w.eq rfl
   have h:=w.grades.g66
   simp only [ufb,grade,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
  ·have e:=w.eq rfl
   obtain ⟨_,sc,ey⟩:=(w.prior.2 rfl).2
   have h:=(sc true).1
   simp only [Tag.route,ucs.score,ucs.uey,ucs.ufZ,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
  ·have e:=w.eq rfl
   obtain ⟨_,sc,ey⟩:=(w.prior.2 rfl).2
   have h:=(sc true).2
   simp only [Tag.route,ucs.score,ucs.uey,ucs.ufZ,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
private theorem routef3 (a:Batch .four false active flat pure fine even deeper top tier A v x) :
 Pending A v x .uDf3:=by
 refine ⟨?_,?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g189 (v i)<=(-24)*(v i).T+(12)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.grades.g71 true
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g189
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.T
  have b2:=a.o.V
  have b3:=a.f.cost
  have b4:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b4
  have b5:=a.f.firstCap
  have b6:=(a.zero rfl).odd
  have b7:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7;omega
 ·have step (i : ι) (hi:i ∈ A):g190 (v i)<=(-8)*(v i).T+(4)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.wide .fourth2_0 .fourth2_0
   simp only [ufq] at h
   unfold g190
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.T
  have b2:=a.o.V
  have b3:=a.f.cost
  have b4:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b4
  have b5:=a.f.firstCap
  have b6:=(a.zero rfl).odd
  have b7:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.eq rfl
  have h:=w.grades.g65
  simp only [ufK,grade,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g191
  clear * - e h;omega
 ·have step (i : ι) (hi:i ∈ A):g194 (v i)<=(-8)*(v i).T+(4)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   obtain ⟨_,sc,ey⟩:=(w.prior.2 rfl).2
   have h:=ey (by intro eq;cases eq)
   simp only [Tag.route,ucs.score,ucs.uey,ucs.ufZ,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g194
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.T
  have b2:=a.o.V
  have b3:=a.f.cost
  have b4:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b4
  have b5:=a.f.firstCap
  have b6:=(a.zero rfl).odd
  have b7:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7;omega
private theorem routefw (a:Batch .eight flag false flat pure fine even deeper top tier A v x) :
 Pending A v x .uDfw:=by
 refine ⟨?_,?_,?_⟩
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.eq rfl
  have h:=w.grades.g71 true
  simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g18
  clear * - e h;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.eq rfl
  have h:=w.wide .eighth520Parity .eighth520Parity
  simp only [ufq] at h
  unfold g20
  clear * - e h;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.eq rfl
  obtain ⟨_,sc,ey⟩:=(w.prior.2 rfl).2
  have h:=(sc true).1
  simp only [Tag.route,ucs.score,ucs.uey,ucs.ufZ,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g26
  clear * - e h;omega
private theorem routefx (a:Batch .eight false true flat pure fine even deeper top tier A v x) :
 Pending A v x .uDfx:=by
 refine ⟨?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g230 (v i)<=(2)*(v i).w:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.wide .eighth521_0 .eighth521_0
   simp only [ufq] at h
   unfold g230
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.W
  have b2:=a.bound.limit
  simp only [Tag.limit] at b2
  have b3:=(a.zero rfl).odd
  have b4:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4;omega
 ·have step (i : ι) (hi:i ∈ A):g231 (v i)<=(v i).w:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.grades.g64
   simp only [ufT,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g231
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.W
  have b2:=a.bound.limit
  simp only [Tag.limit] at b2
  have b3:=(a.zero rfl).odd
  have b4:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4;omega
 ·intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  refine ⟨?_,?_,?_,?_⟩
  ·obtain ⟨_,z,_⟩:=w.pl.cell
   obtain ⟨x₁,y₁,u₁,z₁,ex,ey,_,_,_,_,pick⟩:=z.raw.atPlace
   have ly:=w.pl.ly
   have h:=pick.old rfl
   simp only [Tag.route,ucs.Route.point] at h
   clear * - h ly ex ey;omega
  ·obtain ⟨x₁,y₁,u₁,z₁,ex,ey,eu,ez,t⟩:=w.ord
   simp only [unC,ujk,ite_true,ite_false,Bool.false_eq_true] at t
   clear * - t ex eu ez;omega
  ·obtain ⟨x₁,y₁,u₁,z₁,ex,ey,eu,ez,t⟩:=w.ord
   simp only [unC,ujk,ite_true,ite_false,Bool.false_eq_true] at t
   clear * - t ex eu ez;omega
  ·have e:=w.eq rfl
   obtain ⟨_,sc,ey⟩:=(w.prior.2 rfl).2
   have h:=(sc false).1
   simp only [Tag.route,ucs.score,ucs.uey,ucs.ufZ,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
private theorem routefy (a:Batch .eight true true flat pure fine even deeper top tier A v x) :
 Pending A v x .uDfy:=by
 refine ⟨?_,?_,?_⟩
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.eq rfl
  have h:=w.grades.g64
  simp only [ufT,grade,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g235
  clear * - e h;omega
 ·intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  refine ⟨?_,?_,?_,?_,?_⟩
  ·obtain ⟨_,z,_⟩:=w.pl.cell
   obtain ⟨x₁,y₁,u₁,z₁,ex,ey,_,_,_,_,pick⟩:=z.raw.atPlace
   have ly:=w.pl.ly
   have h:=pick.old rfl
   simp only [Tag.route,ucs.Route.point] at h
   clear * - h ly ex ey;omega
  ·obtain ⟨_,z,_⟩:=w.pl.cell
   obtain ⟨x₁,y₁,u₁,z₁,ex,ey,_,_,_,_,pick⟩:=z.raw.atPlace
   have ly:=w.pl.ly
   have h:=pick.old rfl
   simp only [Tag.route,ucs.Route.point] at h
   clear * - h ly ex ey;omega
  ·obtain ⟨_,z,_⟩:=w.pl.cell
   obtain ⟨x₁,y₁,u₁,z₁,ex,ey,_,_,_,_,pick⟩:=z.raw.atPlace
   have ly:=w.pl.ly
   have h:=pick.old rfl
   simp only [Tag.route,ucs.Route.point] at h
   clear * - h ly ex ey;omega
  ·obtain ⟨_,z,_⟩:=w.pl.cell
   obtain ⟨x₁,y₁,u₁,z₁,ex,ey,_,_,_,_,pick⟩:=z.raw.atPlace
   have ly:=w.pl.ly
   have h:=pick.old rfl
   simp only [Tag.route,ucs.Route.point] at h
   clear * - h ly ex ey;omega
  ·have e:=w.eq rfl
   obtain ⟨_,sc,ey⟩:=(w.prior.2 rfl).2
   have h:=(sc true).1
   simp only [Tag.route,ucs.score,ucs.uey,ucs.ufZ,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
 ·intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  refine ⟨?_,?_,?_,?_,?_⟩
  ·obtain ⟨_,z,_⟩:=w.pl.cell
   obtain ⟨x₁,y₁,u₁,z₁,ex,ey,_,_,_,_,pick⟩:=z.raw.atPlace
   have ly:=w.pl.ly
   have h:=pick.old rfl
   simp only [Tag.route,ucs.Route.point] at h
   clear * - h ly ex ey;omega
  ·obtain ⟨_,z,_⟩:=w.pl.cell
   obtain ⟨x₁,y₁,u₁,z₁,ex,ey,_,_,_,_,pick⟩:=z.raw.atPlace
   have ly:=w.pl.ly
   have h:=pick.old rfl
   simp only [Tag.route,ucs.Route.point] at h
   clear * - h ly ex ey;omega
  ·obtain ⟨x₁,y₁,u₁,z₁,ex,ey,eu,ez,t⟩:=w.ord
   simp only [unC,ujk,ite_true,ite_false,Bool.false_eq_true] at t
   clear * - t ex eu ez;omega
  ·obtain ⟨_,z,_⟩:=w.pl.cell
   obtain ⟨x₁,y₁,u₁,z₁,ex,ey,_,_,_,_,pick⟩:=z.raw.atPlace
   have ly:=w.pl.ly
   have h:=pick.old rfl
   simp only [Tag.route,ucs.Route.point] at h
   clear * - h ly ex ey;omega
  ·have e:=w.eq rfl
   obtain ⟨_,sc,ey⟩:=(w.prior.2 rfl).2
   have h:=(sc false).1
   simp only [Tag.route,ucs.score,ucs.uey,ucs.ufZ,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
private theorem routegg (a:Batch .ha true active flat pure fine even deeper top tier A v x) :
 Pending A v x .uDgg:=by
 refine ⟨?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g237 (v i)<=(4)*(v i).fee:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.grades.g63
   simp only [ufP,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g237
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.fee
  have b2:=a.bound.fee
  simp only [cap63,ite_true,ite_false,Bool.false_eq_true] at b2
  have b3:=(a.zero rfl).odd
  have b4:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4;omega
 ·have step (i : ι) (hi:i ∈ A):g238 (v i)<=(v i).v+(v i).fee:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.wide .root410_0 .root410_0
   simp only [ufq] at h
   unfold g238
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.V
  have b2:=a.o.fee
  have b3:=a.f.cost
  have b4:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b4
  have b5:=a.f.firstCap
  have b6:=a.bound.fee
  simp only [cap63,ite_true,ite_false,Bool.false_eq_true] at b6
  have b7:=(a.zero rfl).odd
  have b8:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8;omega
private theorem routegj (a:Batch .tilt flag active flat pure fine even deeper top tier A v x) :
 Pending A v x .uDgj:=by
 refine ⟨?_⟩
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.eq rfl
  obtain ⟨_,sc,ey⟩:=(w.prior.2 rfl).2
  have h:=(sc false).1
  simp only [Tag.route,ucs.score,ucs.uey,ucs.ufZ,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g56
  clear * - e h;omega
private theorem routefz (a:Batch .ea flag active flat pure fine even deeper top tier A v x) :
 Pending A v x .uDfz:=by
 refine ⟨?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g68 (v i)<=(-56)*(v i).T+(56)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   obtain ⟨_,sc,ey⟩:=(w.prior.2 rfl).2
   have h:=ey (by intro eq;cases eq)
   simp only [Tag.route,ucs.score,ucs.uey,ucs.ufZ,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g68
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.T
  have b2:=a.o.V
  have b3:=a.f.cost
  have b4:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b4
  have b5:=a.f.firstCap
  have b6:=(a.zero rfl).odd
  have b7:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7;omega
 ·have step (i : ι) (hi:i ∈ A):g69 (v i)<=(-4)*(v i).j+(-16)*(v i).T+(-4)*(v i).L+(8)*(v i).v+(16)*(v i).w+(-8)*(v i).aa:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.grades.g64
   simp only [ufT,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g69
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.first
  have b2:=a.o.T
  have b3:=a.o.sumL
  have b4:=a.o.V
  have b5:=a.o.W
  have b6:=a.o.den
  have b7:=a.f.cost
  have b8:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b8
  have b9:=a.f.firstCap
  have b10:=a.bound.limit
  simp only [Tag.limit] at b10
  have b11:=a.f.first
  have b12:=a.bound.distance
  have b13:=(a.zero rfl).odd
  have b14:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14;omega
 ·have step (i : ι) (hi:i ∈ A):g70 (v i)<=(-4)*(v i).j+(-16)*(v i).T+(-4)*(v i).L+(8)*(v i).v+(16)*(v i).w+(-8)*(v i).aa:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.grades.g69
   simp only [ufi,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g70
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.first
  have b2:=a.o.T
  have b3:=a.o.sumL
  have b4:=a.o.V
  have b5:=a.o.W
  have b6:=a.o.den
  have b7:=a.f.cost
  have b8:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b8
  have b9:=a.f.firstCap
  have b10:=a.bound.limit
  simp only [Tag.limit] at b10
  have b11:=a.f.first
  have b12:=a.bound.distance
  have b13:=(a.zero rfl).odd
  have b14:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14;omega
private theorem routef0 (a:Batch .eb flag active flat pure fine even deeper top tier A v x) :
 Pending A v x .uDf0:=by
 refine ⟨?_⟩
 ·have step (i : ι) (hi:i ∈ A):g76 (v i)<=(-8)*(v i).T+(8)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.wide .even1_0 .even1_0
   simp only [ufq] at h
   unfold g76
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.T
  have b2:=a.o.V
  have b3:=a.f.cost
  have b4:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b4
  have b5:=a.f.firstCap
  have b6:=(a.zero rfl).odd
  have b7:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7;omega
private theorem routegW (a:Batch .pa false active flat pure fine even deeper top tier A v x) :
 Pending A v x .uDgW:=by
 refine ⟨?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g82 (v i)<=(-8)*(v i).T+(4)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   obtain ⟨_,sc,ey⟩:=(w.prior.2 rfl).2
   have h:=(sc true).1
   simp only [Tag.route,ucs.score,ucs.uey,ucs.ufZ,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g82
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.T
  have b2:=a.o.V
  have b3:=a.f.cost
  have b4:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b4
  have b5:=a.f.firstCap
  have b6:=(a.zero rfl).odd
  have b7:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7;omega
 ·have step (i : ι) (hi:i ∈ A):g83 (v i)<=(-40)*(v i).T+(20)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.grades.g69
   simp only [ufi,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g83
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.T
  have b2:=a.o.V
  have b3:=a.f.cost
  have b4:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b4
  have b5:=a.f.firstCap
  have b6:=(a.zero rfl).odd
  have b7:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7;omega
 ·have step (i : ι) (hi:i ∈ A):g85 (v i)<=(-8)*(v i).T+(4)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.wide .c75gW .c75gW
   simp only [ufq] at h
   unfold g85
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.T
  have b2:=a.o.V
  have b3:=a.f.cost
  have b4:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b4
  have b5:=a.f.firstCap
  have b6:=(a.zero rfl).odd
  have b7:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7;omega
private theorem routegX (a:Batch .pa true active flat pure fine even deeper top tier A v x)
 (test:x.b-4*((x.e-2*x.o)/2)<=0) :
 Pending A v x .uDgX:=by
 refine ⟨?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g90 (v i)<=(-8)*(v i).T+(4)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   obtain ⟨_,sc,ey⟩:=(w.prior.2 rfl).2
   have h:=(sc true).2
   simp only [Tag.route,ucs.score,ucs.uey,ucs.ufZ,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g90
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.T
  have b2:=a.o.V
  have b3:=a.f.cost
  have b4:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b4
  have b5:=a.f.firstCap
  have b6:=(a.zero rfl).odd
  have b7:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7;omega
 ·have step (i : ι) (hi:i ∈ A):g91 (v i)<=(-8)*(v i).T+(4)*(v i).v+(4)*(v i).fee:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.grades.g69
   simp only [ufi,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g91
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.T
  have b2:=a.o.V
  have b3:=a.o.fee
  have b4:=a.f.cost
  have b5:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b5
  have b6:=a.f.firstCap
  have b7:=a.bound.fee
  simp only [cap63,ite_true,ite_false,Bool.false_eq_true] at b7
  have b8:=(a.zero rfl).odd
  have b9:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9 test;omega
private theorem routegY (a:Batch .pa true active flat pure fine even deeper top tier A v x)
 (test:0 < x.b-4*((x.e-2*x.o)/2)) :
 Pending A v x .uDgY:=by
 refine ⟨?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g94 (v i)<=(-8)*(v i).T+(4)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   obtain ⟨_,sc,ey⟩:=(w.prior.2 rfl).2
   have h:=(sc false).1
   simp only [Tag.route,ucs.score,ucs.uey,ucs.ufZ,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g94
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.T
  have b2:=a.o.V
  have b3:=a.f.cost
  have b4:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b4
  have b5:=a.f.firstCap
  have b6:=(a.zero rfl).odd
  have b7:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7;omega
 ·have step (i : ι) (hi:i ∈ A):g95 (v i)<=(-1)*(v i).j+(-2)*(v i).aa+(-6)*(v i).T+(-1)*(v i).L+(2)*(v i).v+(2)*(v i).fee:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.grades.g69
   simp only [ufi,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g95
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.first
  have b2:=a.o.den
  have b3:=a.o.T
  have b4:=a.o.sumL
  have b5:=a.o.V
  have b6:=a.o.fee
  have b7:=a.f.cost
  have b8:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b8
  have b9:=a.f.firstCap
  have b10:=a.bound.fee
  simp only [cap63,ite_true,ite_false,Bool.false_eq_true] at b10
  have b11:=a.f.first
  have b12:=a.bound.distance
  have b13:=(a.zero rfl).odd
  have b14:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 test;omega
 ·have step (i : ι) (hi:i ∈ A):g90 (v i)<=(-8)*(v i).T+(4)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   obtain ⟨_,sc,ey⟩:=(w.prior.2 rfl).2
   have h:=(sc true).2
   simp only [Tag.route,ucs.score,ucs.uey,ucs.ufZ,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g90
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.T
  have b2:=a.o.V
  have b3:=a.f.cost
  have b4:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b4
  have b5:=a.f.firstCap
  have b6:=(a.zero rfl).odd
  have b7:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7;omega
private theorem routegZ (a:Batch .pb flag active flat pure fine even deeper top tier A v x)
 (test:524288+x.o-x.j<=x.k+2*(x.p-x.v)) :
 Pending A v x .uDgZ:=by
 refine ⟨?_,?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g97 (v i)<=(-8)*(v i).T+(4)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   obtain ⟨_,sc,ey⟩:=(w.prior.2 rfl).2
   have h:=ey (by intro eq;cases eq)
   simp only [Tag.route,ucs.score,ucs.uey,ucs.ufZ,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g97
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.T
  have b2:=a.o.V
  have b3:=a.f.cost
  have b4:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b4
  have b5:=a.f.firstCap
  have b6:=(a.zero rfl).odd
  have b7:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7;omega
 ·unfold g100
  have b0:=a.o.slots
  have b1:=a.o.triple
  have b2:=a.o.sumK2
  have b3:=a.o.den
  have b4:=a.o.R
  have b5:=a.o.T
  have b6:=a.f.first
  simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at *
  clear * - b0 b1 b2 b3 b4 b5 b6 test;omega
 ·have step (i : ι) (hi:i ∈ A):g101 (v i)<=(-8)*(v i).T+(4)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.wide .extra76gZ .extra76gZ
   simp only [ufq] at h
   unfold g101
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.T
  have b2:=a.o.V
  have b3:=a.f.cost
  have b4:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b4
  have b5:=a.f.firstCap
  have b6:=(a.zero rfl).odd
  have b7:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.eq rfl
  have h:=w.wide .extra76gZ .extra76gZ
  simp only [ufq] at h
  unfold g106
  clear * - e h;omega
private theorem routega (a:Batch .pb flag active flat pure fine even deeper top tier A v x)
 (test:x.costV<=2*(x.r-524288)+(x.firstMax-x.y))
 (prod:524288+x.o-x.j<=x.k+2*(x.p-x.v)\/1048576<=4*(x.p-x.v)+x.k+2*(x.r+x.j+x.u-x.y)) :
 Pending A v x .uDga:=by
 refine ⟨?_,?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g111 (v i)<=(-24)*(v i).T+(12)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.grades.g70
   simp only [ufL,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g111
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.T
  have b2:=a.o.V
  have b3:=a.f.cost
  have b4:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b4
  have b5:=a.f.firstCap
  have b6:=(a.zero rfl).odd
  have b7:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7 test;omega
 ·have step (i : ι) (hi:i ∈ A):g112 (v i)<=(-28)*(v i).T+(14)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.grades.g71 true
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g112
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.T
  have b2:=a.o.V
  have b3:=a.f.cost
  have b4:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b4
  have b5:=a.f.firstCap
  have b6:=(a.zero rfl).odd
  have b7:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7 test;omega
 ·exact prod
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.eq rfl
  have h:=w.wide .extra76gZ .extra76gZ
  simp only [ufq] at h
  unfold g106
  clear * - e h;omega
private theorem routegb (a:Batch .qa flag active false pure fine even deeper top tier A v x)
 (test:(∑ i ∈ A,(v i).w)<=x.a+2*x.r-x.k/2) :
 Pending A v x .uDgb:=by
 refine ⟨?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g115 (v i)<=(2)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   obtain ⟨_,sc,ey⟩:=(w.prior.2 rfl).2
   have h:=(sc true).1
   simp only [Tag.route,ucs.score,ucs.uey,ucs.ufZ,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g115
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.V
  have b2:=a.f.cost
  have b3:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b3
  have b4:=a.f.firstCap
  have b5:=(a.zero rfl).odd
  have b6:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6;omega
 ·have step (i : ι) (hi:i ∈ A):g117 (v i)<=(2*(v i).K)+(-2)*(v i).a+(-4)*(v i).R+(2)*(v i).w:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.grades.g60
   simp only [grade,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g117
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.sumK2
  simp only [<- Finset.mul_sum] at b1
  have b2:=a.o.leading
  have b3:=a.o.R
  have b4:=a.o.W
  have b5:=a.bound.limit
  simp only [Tag.limit] at b5
  have b6:=(a.zero rfl).odd
  have b7:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7 test;omega
private theorem routegc (a:Batch .qa flag active true pure fine even deeper top tier A v x)
 (test:(∑ i ∈ A,(v i).w)<=x.a+2*x.r-x.k/2) :
 Pending A v x .uDgc:=by
 refine ⟨?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g115 (v i)<=(2)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   obtain ⟨_,sc,ey⟩:=(w.prior.2 rfl).2
   have h:=(sc true).1
   simp only [Tag.route,ucs.score,ucs.uey,ucs.ufZ,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g115
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.V
  have b2:=a.f.cost
  have b3:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b3
  have b4:=a.f.firstCap
  have b5:=(a.zero rfl).odd
  have b6:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6;omega
 ·have step (i : ι) (hi:i ∈ A):g117 (v i)<=(2*(v i).K)+(-2)*(v i).a+(-4)*(v i).R+(2)*(v i).w:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.grades.g60
   simp only [grade,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g117
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.sumK2
  simp only [<- Finset.mul_sum] at b1
  have b2:=a.o.leading
  have b3:=a.o.R
  have b4:=a.o.W
  have b5:=a.bound.limit
  simp only [Tag.limit] at b5
  have b6:=(a.zero rfl).odd
  have b7:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7 test;omega
private theorem routegd (a:Batch .qa flag active false pure fine even deeper top tier A v x)
 (test:(∑ i ∈ A,(v i).w)<=x.firstMax-x.y+x.r-((x.e-2*x.o)/2)) :
 Pending A v x .uDgd:=by
 refine ⟨?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g115 (v i)<=(2)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   obtain ⟨_,sc,ey⟩:=(w.prior.2 rfl).2
   have h:=(sc true).1
   simp only [Tag.route,ucs.score,ucs.uey,ucs.ufZ,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g115
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.V
  have b2:=a.f.cost
  have b3:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b3
  have b4:=a.f.firstCap
  have b5:=(a.zero rfl).odd
  have b6:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6;omega
 ·have step (i : ι) (hi:i ∈ A):g122 (v i)<=(-1)*(v i).j+(-2)*(v i).T+(-1)*(v i).L+(2)*(v i).w+(-2)*(v i).aa:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.grades.g60
   simp only [grade,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g122
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.first
  have b2:=a.o.T
  have b3:=a.o.sumL
  have b4:=a.o.W
  have b5:=a.o.den
  have b6:=a.bound.limit
  simp only [Tag.limit] at b6
  have b7:=a.f.first
  have b8:=a.bound.distance
  have b9:=(a.zero rfl).odd
  have b10:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 test;omega
private theorem routege (a:Batch .qa flag active true pure fine even deeper top tier A v x)
 (test:(∑ i ∈ A,(v i).w)<=x.firstMax-x.y+x.r-((x.e-2*x.o)/2)) :
 Pending A v x .uDge:=by
 refine ⟨?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g115 (v i)<=(2)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   obtain ⟨_,sc,ey⟩:=(w.prior.2 rfl).2
   have h:=(sc true).1
   simp only [Tag.route,ucs.score,ucs.uey,ucs.ufZ,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g115
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.V
  have b2:=a.f.cost
  have b3:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b3
  have b4:=a.f.firstCap
  have b5:=(a.zero rfl).odd
  have b6:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6;omega
 ·have step (i : ι) (hi:i ∈ A):g122 (v i)<=(-1)*(v i).j+(-2)*(v i).T+(-1)*(v i).L+(2)*(v i).w+(-2)*(v i).aa:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.grades.g60
   simp only [grade,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g122
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.first
  have b2:=a.o.T
  have b3:=a.o.sumL
  have b4:=a.o.W
  have b5:=a.o.den
  have b6:=a.bound.limit
  simp only [Tag.limit] at b6
  have b7:=a.f.first
  have b8:=a.bound.distance
  have b9:=(a.zero rfl).odd
  have b10:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 test;omega
private theorem routef4 (a:Batch .lg flag active flat pure fine even deeper top tier A v x) :
 Pending A v x .uDf4:=by
 refine ⟨?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g129 (v i)<=(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   obtain ⟨_,sc,ey⟩:=(w.prior.2 rfl).2
   have h:=(sc false).1
   simp only [Tag.route,ucs.score,ucs.uey,ucs.ufZ,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g129
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.V
  have b2:=a.f.cost
  have b3:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b3
  have b4:=a.f.firstCap
  have b5:=(a.zero rfl).odd
  have b6:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6;omega
 ·have step (i : ι) (hi:i ∈ A):g130 (v i)<=(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.wide .logarithm0_0 .logarithm0_0
   simp only [ufq] at h
   unfold g130
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.V
  have b2:=a.f.cost
  have b3:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b3
  have b4:=a.f.firstCap
  have b5:=(a.zero rfl).odd
  have b6:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6;omega
 ·have step (i : ι) (hi:i ∈ A):g131 (v i)<=(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.eq rfl
   have h:=w.wide .extra76f4 .extra76f4
   simp only [ufq] at h
   unfold g131
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.V
  have b2:=a.f.cost
  have b3:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b3
  have b4:=a.f.firstCap
  have b5:=(a.zero rfl).odd
  have b6:=(a.zero rfl).sameHeight
  clear * - b b1 b2 b3 b4 b5 b6;omega
private theorem routegV (a:Batch .ns flag active flat pure fine even deeper top tier A v x) :
 Pending A v x .uDgV:=by
 refine ⟨?_,?_⟩
 ·unfold g184
  have b0:=a.o.slots
  have b1:=a.o.triple
  have b2:=a.o.sumK2
  have b3:=a.o.leading
  have b4:=a.o.second
  have b5:=a.o.parity
  have b6:=a.o.sumL
  have b7:=a.o.pole
  have b8:=a.o.cross rfl
  have b9:=a.bound.total rfl
  simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at *
  clear * - b0 b1 b2 b3 b4 b5 b6 b7 b8 b9;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.pc rfl
  have h:=w.grades.g71 true
  simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g185
  clear * - e h;omega
private theorem routef6 (a:Batch .nq flag active false pure fine even deeper top tier A v x) :
 Pending A v x .uDf6:=by
 refine ⟨?_⟩
 ·intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  refine ⟨?_,?_⟩
  ·exact (w.ratio (Or.inl rfl)).1
  ·have e:=w.pc rfl
   have h:=w.grades.g68
   simp only [ufQ,grade,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
private theorem routef7 (a:Batch .nq flag active true true true false deeper top tier A v x) :
 Pending A v x .uDf7:=by
 refine ⟨?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g143 (v i)<=(-46)*(v i).bb+(5)*(v i).w+(23)*(v i).sec:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g71 true
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g143
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.odd
  have b2:=a.o.W
  have b3:=a.ch.sec
  have b4:=a.bound.height
  have b5:=a.bound.limit
  simp only [Tag.limit] at b5
  clear * - b b1 b2 b3 b4 b5;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.pc rfl
  have h:=w.grades.g70
  simp only [ufL,grade,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g146
  clear * - e h;omega
private theorem routef9 (a:Batch .nq flag active true true true true true false .two A v x) :
 Pending A v x .uDf9:=by
 refine ⟨?_⟩
 ·have step (i : ι) (hi:i ∈ A):g155 (v i)<=(-48)*(v i).bb+(2)*(v i).w+(24)*(v i).sec:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .extra76f9 .extra76f9
   simp only [ufq] at h
   unfold g155
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.odd
  have b2:=a.o.W
  have b3:=a.ch.sec
  have b4:=a.bound.height
  have b5:=a.bound.limit
  simp only [Tag.limit] at b5
  clear * - b b1 b2 b3 b4 b5;omega
private theorem routef8 (a:Batch .nq flag active true true true true true false tier A v x) (lv:utO tier) :
 Pending A v x .uDf8:=by
 refine ⟨?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g150 (v i)<=(8)*(v i).w:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g71 false
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g150
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.W
  have b2:=a.bound.limit
  simp only [Tag.limit] at b2
  clear * - b b1 b2;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.pc rfl
  have h:=w.wide .c75f8 (.c75f8 lv)
  simp only [ufq] at h
  unfold g151
  clear * - e h;omega
 ·have step (i : ι) (hi:i ∈ A):g152 (v i)<=(2)*(v i).w:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .extra76f8 (.extra76f8 lv)
   simp only [ufq] at h
   unfold g152
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.W
  have b2:=a.bound.limit
  simp only [Tag.limit] at b2
  clear * - b b1 b2;omega
private theorem routegB (a:Batch .nq flag active true true true true true true .two A v x) :
 Pending A v x .uDgB:=by
 refine ⟨?_⟩
 ·have step (i : ι) (hi:i ∈ A):g161 (v i)<=(-76)*(v i).bb+(38)*(v i).sec:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .c75gB .c75gB
   simp only [ufq] at h
   unfold g161
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.odd
  have b2:=a.ch.sec
  have b3:=a.bound.height
  clear * - b b1 b2 b3;omega
private theorem routegA (a:Batch .nq flag active true true true true true true tier A v x) (lv:utO tier) :
 Pending A v x .uDgA:=by
 refine ⟨?_,?_,?_⟩
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.pc rfl
  have h:=w.wide .c75gA (.c75gA lv)
  simp only [ufq] at h
  unfold g158
  clear * - e h;omega
 ·have step (i : ι) (hi:i ∈ A):g152 (v i)<=(2)*(v i).w:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .extra76f8 (.extra76gA lv)
   simp only [ufq] at h
   unfold g152
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.W
  have b2:=a.bound.limit
  simp only [Tag.limit] at b2
  clear * - b b1 b2;omega
 ·have step (i : ι) (hi:i ∈ A):g159 (v i)<=(8)*(v i).w:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .nq2_tpl_g4_0 (.nq2_tpl_g4_0 lv)
   simp only [ufq] at h
   unfold g159
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.W
  have b2:=a.bound.limit
  simp only [Tag.limit] at b2
  clear * - b b1 b2;omega
private theorem routegD (a:Batch .nq flag active true true true true false top .two A v x) :
 Pending A v x .uDgD:=by
 refine ⟨?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g247 (v i)<=(-12)*(v i).bb+(6)*(v i).sec:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .nq3_s2_1 .nq3_s2_1
   simp only [ufq] at h
   unfold g247
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.odd
  have b2:=a.ch.sec
  have b3:=a.bound.height
  clear * - b b1 b2 b3;omega
 ·have step (i : ι) (hi:i ∈ A):g248 (v i)<=(-12)*(v i).bb+(4)*(v i).w+(6)*(v i).sec:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .extra76gD .extra76gD
   simp only [ufq] at h
   unfold g248
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.odd
  have b2:=a.o.W
  have b3:=a.ch.sec
  have b4:=a.bound.height
  have b5:=a.bound.limit
  simp only [Tag.limit] at b5
  clear * - b b1 b2 b3 b4 b5;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.pc rfl
  have h:=w.grades.g70
  simp only [ufL,grade,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g146
  clear * - e h;omega
private theorem routegC (a:Batch .nq flag active true true true true false top tier A v x) (lv:utO tier) :
 Pending A v x .uDgC:=by
 refine ⟨?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g243 (v i)<=(v i).w:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .c75gC (.c75gC lv)
   simp only [ufq] at h
   unfold g243
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.W
  have b2:=a.bound.limit
  simp only [Tag.limit] at b2
  clear * - b b1 b2;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.pc rfl
  have h:=w.wide .extra76gC (.extra76gC lv)
  simp only [ufq] at h
  unfold g244
  clear * - e h;omega
 ·intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  refine ⟨?_,?_,?_,?_⟩
  ·have e:=w.pc rfl
   have h:=w.grades.g68
   simp only [ufQ,grade,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
  ·have e:=w.pc rfl
   have h:=w.wide .c75gC (.c75gC lv)
   simp only [ufq] at h
   clear * - e h;omega
  ·have e:=w.pc rfl
   have h:=w.wide .extra76gC (.extra76gC lv)
   simp only [ufq] at h
   clear * - e h;omega
  ·have e:=w.pc rfl
   have h:=w.grades.g70
   simp only [ufL,grade,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
private theorem routegE (a:Batch .nq flag active true true false false deeper top tier A v x) :
 Pending A v x .uDgE:=by
 refine ⟨?_,?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g251 (v i)<=(28)*(v i).w+(4)*(v i).Pay:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g71 true
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g251
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.W
  have b2:=a.ch.paid
  have b3:=a.bound.limit
  simp only [Tag.limit] at b3
  clear * - b b1 b2 b3;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.pc rfl
  have h:=w.wide .c75gE .c75gE
  simp only [ufq] at h
  unfold g252
  clear * - e h;omega
 ·have step (i : ι) (hi:i ∈ A):g253 (v i)<=(-12)*(v i).bb+(6)*(v i).sec:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .nq4_1 .nq4_1
   simp only [ufq] at h
   unfold g253
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.odd
  have b2:=a.ch.sec
  have b3:=a.bound.height
  clear * - b b1 b2 b3;omega
 ·intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  refine ⟨?_,?_,?_,?_,?_⟩
  ·exact (w.ratio (Or.inl rfl)).1.2
  ·exact w.more.2
  ·exact (w.contract (Or.inl rfl) rfl).2.2.2.1
  ·have e:=w.pc rfl
   have h:=w.grades.g68
   simp only [ufQ,grade,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
  ·have e:=w.pc rfl
   have h:=w.wide .nq4_2 .nq4_2
   simp only [ufq] at h
   clear * - e h;omega
private theorem routegG (a:Batch .nq flag active true true false true deeper top .two A v x) :
 Pending A v x .uDgG:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g163 (v i)<=(8)*(v i).w+(4)*(v i).Pay:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .nq5_s2_1 .nq5_s2_1
   simp only [ufq] at h
   unfold g163
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.W
  have b2:=a.ch.paid
  have b3:=a.bound.limit
  simp only [Tag.limit] at b3
  clear * - b b1 b2 b3;omega
 ·have step (i : ι) (hi:i ∈ A):g164 (v i)<=(2)*(v i).w:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .nq5_s2_3 .nq5_s2_3
   simp only [ufq] at h
   unfold g164
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.W
  have b2:=a.bound.limit
  simp only [Tag.limit] at b2
  clear * - b b1 b2;omega
 ·have step (i : ι) (hi:i ∈ A):g165 (v i)<=(2)*(v i).w:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .c75gG .c75gG
   simp only [ufq] at h
   unfold g165
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.W
  have b2:=a.bound.limit
  simp only [Tag.limit] at b2
  clear * - b b1 b2;omega
 ·have step (i : ι) (hi:i ∈ A):g166 (v i)<=(4)*(v i).Pay:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g69
   simp only [ufi,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g166
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.ch.paid
  clear * - b b1;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.pc rfl
  have h:=w.grades.g70
  simp only [ufL,grade,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g167
  clear * - e h;omega
private theorem routegH (a:Batch .nq flag active true true false true deeper top .four A v x) :
 Pending A v x .uDgH:=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g264 (v i)<=(4)*(v i).Pay:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .nq5_s4_1 .nq5_s4_1
   simp only [ufq] at h
   unfold g264
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.ch.paid
  clear * - b b1;omega
 ·have step (i : ι) (hi:i ∈ A):g256 (v i)<=(v i).w:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .nq5_s4_2 .nq5_s4_2
   simp only [ufq] at h
   unfold g256
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.W
  have b2:=a.bound.limit
  simp only [Tag.limit] at b2
  clear * - b b1 b2;omega
 ·have step (i : ι) (hi:i ∈ A):g257 (v i)<=(16)*(v i).w+(4)*(v i).Pay:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g69
   simp only [ufi,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g257
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.W
  have b2:=a.ch.paid
  have b3:=a.bound.limit
  simp only [Tag.limit] at b3
  clear * - b b1 b2 b3;omega
 ·have step (i : ι) (hi:i ∈ A):g258 (v i)<=(v i).w:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .b76gF .b76gH
   simp only [ufq] at h
   unfold g258
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.W
  have b2:=a.bound.limit
  simp only [Tag.limit] at b2
  clear * - b b1 b2;omega
 ·have step (i : ι) (hi:i ∈ A):g259 (v i)<=(240)*(v i).w+(36)*(v i).Pay:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g71 true
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g259
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.W
  have b2:=a.ch.paid
  have b3:=a.bound.limit
  simp only [Tag.limit] at b3
  clear * - b b1 b2 b3;omega
 ·intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  refine ⟨?_,?_,?_,?_,?_⟩
  ·have h:=w.site rfl
   simp only [utv] at h
   clear * - h;omega
  ·have e:=w.pc rfl
   have h:=w.grades.g68
   simp only [ufQ,grade,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
  ·have e:=w.pc rfl
   have h:=w.wide .b76gF .b76gH
   simp only [ufq] at h
   clear * - e h;omega
  ·have e:=w.pc rfl
   have h:=w.wide .nq5_s4_2 .nq5_s4_2
   simp only [ufq] at h
   clear * - e h;omega
  ·have e:=w.pc rfl
   have h:=w.grades.g70
   simp only [ufL,grade,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
private theorem routegF (a:Batch .nq flag active true true false true deeper top tier A v x) (lv:uzm tier) :
 Pending A v x .uDgF:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g255 (v i)<=(32)*(v i).w:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g68
   simp only [ufQ,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g255
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.W
  have b2:=a.bound.limit
  simp only [Tag.limit] at b2
  clear * - b b1 b2;omega
 ·have step (i : ι) (hi:i ∈ A):g169 (v i)<=(4)*(v i).Pay:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .nq5_g8_1 (.nq5_g8_1 lv)
   simp only [ufq] at h
   unfold g169
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.ch.paid
  clear * - b b1;omega
 ·have step (i : ι) (hi:i ∈ A):g256 (v i)<=(v i).w:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .nq5_g8_2 (.nq5_g8_2 lv)
   simp only [ufq] at h
   unfold g256
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.W
  have b2:=a.bound.limit
  simp only [Tag.limit] at b2
  clear * - b b1 b2;omega
 ·have step (i : ι) (hi:i ∈ A):g257 (v i)<=(16)*(v i).w+(4)*(v i).Pay:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g69
   simp only [ufi,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g257
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.W
  have b2:=a.ch.paid
  have b3:=a.bound.limit
  simp only [Tag.limit] at b3
  clear * - b b1 b2 b3;omega
 ·have step (i : ι) (hi:i ∈ A):g258 (v i)<=(v i).w:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .b76gF (.b76gF lv)
   simp only [ufq] at h
   unfold g258
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.W
  have b2:=a.bound.limit
  simp only [Tag.limit] at b2
  clear * - b b1 b2;omega
 ·have step (i : ι) (hi:i ∈ A):g259 (v i)<=(240)*(v i).w+(36)*(v i).Pay:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g71 true
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g259
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.W
  have b2:=a.ch.paid
  have b3:=a.bound.limit
  simp only [Tag.limit] at b3
  clear * - b b1 b2 b3;omega
 ·exact a.bound.poles rfl
 ·intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  refine ⟨?_,?_,?_,?_⟩
  ·exact (w.ratio (Or.inl rfl)).1.2
  ·exact (w.ratio (Or.inl rfl)).2 rfl rfl
  ·have h:=w.site rfl
   clear * - h lv
   cases tier <;> simp only [utO,uzm,utv] at * <;> omega
  ·have e:=w.pc rfl
   have h:=w.wide .nq5_g8_1 (.nq5_g8_1 lv)
   simp only [ufq] at h
   clear * - e h;omega
private theorem routegJ (a:Batch .nq flag active true false fine false deeper top tier A v x) :
 Pending A v x .uDgJ:=by
 refine ⟨?_,?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g168 (v i)<=(28)*(v i).w+(4)*(v i).Pay:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g68
   simp only [ufQ,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g168
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.W
  have b2:=a.ch.paid
  have b3:=a.bound.limit
  simp only [Tag.limit] at b3
  clear * - b b1 b2 b3;omega
 ·have step (i : ι) (hi:i ∈ A):g253 (v i)<=(-12)*(v i).bb+(6)*(v i).sec:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .nq6_s1_0 .nq6_s1_0
   simp only [ufq] at h
   unfold g253
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.odd
  have b2:=a.ch.sec
  have b3:=a.bound.height
  clear * - b b1 b2 b3;omega
 ·have step (i : ι) (hi:i ∈ A):g266 (v i)<=(-4)*(v i).bb+(2)*(v i).sec:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .c75gJ .c75gJ
   simp only [ufq] at h
   unfold g266
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.odd
  have b2:=a.ch.sec
  have b3:=a.bound.height
  clear * - b b1 b2 b3;omega
 ·intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  refine ⟨?_⟩
  ·exact (w.ratio (Or.inl rfl)).1.1
private theorem routegI (a:Batch .nq flag active true false fine true deeper top tier A v x) :
 Pending A v x .uDgI:=by
 refine ⟨?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g168 (v i)<=(28)*(v i).w+(4)*(v i).Pay:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g68
   simp only [ufQ,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g168
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.W
  have b2:=a.ch.paid
  have b3:=a.bound.limit
  simp only [Tag.limit] at b3
  clear * - b b1 b2 b3;omega
 ·have step (i : ι) (hi:i ∈ A):g169 (v i)<=(4)*(v i).Pay:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .nq6_g2_1 .nq6_g2_1
   simp only [ufq] at h
   unfold g169
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.ch.paid
  clear * - b b1;omega
private theorem routegK (a:Batch .nr flag active true true true false deeper top tier A v x) :
 Pending A v x .uDgK:=by
 refine ⟨?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g171 (v i)<=(-1)*(v i).a+(-1)*(v i).h+(2)*(v i).j+(4)*(v i).aa+(-24)*(v i).bb+(4)*(v i).v+(12)*(v i).sec:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g71 true
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g171
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.odd
  have b6:=a.o.V
  have b7:=a.ch.sec
  have b8:=a.bound.height
  have b9:=a.f.cost
  have b10:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b10
  have b11:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.pc rfl
  have h:=w.grades.g70
  simp only [ufL,grade,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g172
  clear * - e h;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.pc rfl
  have h:=w.grades.g71 false
  simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g173
  clear * - e h;omega
private theorem routegL (a:Batch .nr flag active true true true true false top tier A v x) :
 Pending A v x .uDgL:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g219 (v i)<=(-19)*(v i).a+(-19)*(v i).h+(38)*(v i).j+(76)*(v i).aa+(76)*(v i).v+(80)*(v i).Pay:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g71 true
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g219
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.V
  have b6:=a.ch.paid
  have b7:=a.f.cost
  have b8:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b8
  have b9:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9;omega
 ·have step (i : ι) (hi:i ∈ A):g220 (v i)<=(-12)*(v i).a+(-12)*(v i).h+(24)*(v i).j+(48)*(v i).aa+(12)*(v i).Pay+(48)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .b76gL .b76gL
   simp only [ufq] at h
   unfold g220
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.V
  have b6:=a.ch.paid
  have b7:=a.f.cost
  have b8:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b8
  have b9:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.pc rfl
  have h:=w.grades.g68
  simp only [ufQ,grade,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g207
  clear * - e h;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.pc rfl
  have h:=w.grades.g71 false
  simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g173
  clear * - e h;omega
 ·exact a.bound.poles rfl
private theorem routegMtwo (a:Batch .nr flag active true true true true true false .two A v x) :
 Pending A v x .uDgM:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g174 (v i)<=(-5)*(v i).a+(-5)*(v i).h+(10)*(v i).j+(20)*(v i).aa+(20)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g71 false
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g174
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.V
  have b6:=a.f.cost
  have b7:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b7
  have b8:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8;omega
 ·have step (i : ι) (hi:i ∈ A):g203 (v i)<=(-6)*(v i).bb+(3)*(v i).sec:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g71 true
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g203
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.odd
  have b2:=a.ch.sec
  have b3:=a.bound.height
  clear * - b b1 b2 b3;omega
 ·exact a.bound.leading rfl
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.pc rfl
  have h:=w.grades.g68
  simp only [ufQ,grade,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g207
  clear * - e h;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.pc rfl
  have h:=w.grades.g70
  simp only [ufL,grade,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g172
  clear * - e h;omega
private theorem routegMfour (a:Batch .nr flag active true true true true true false .four A v x) :
 Pending A v x .uDgM:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g174 (v i)<=(-5)*(v i).a+(-5)*(v i).h+(10)*(v i).j+(20)*(v i).aa+(20)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g71 false
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g174
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.V
  have b6:=a.f.cost
  have b7:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b7
  have b8:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8;omega
 ·have step (i : ι) (hi:i ∈ A):g203 (v i)<=(-6)*(v i).bb+(3)*(v i).sec:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g71 true
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g203
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.odd
  have b2:=a.ch.sec
  have b3:=a.bound.height
  clear * - b b1 b2 b3;omega
 ·exact a.bound.leading rfl
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.pc rfl
  have h:=w.grades.g68
  simp only [ufQ,grade,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g207
  clear * - e h;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.pc rfl
  have h:=w.grades.g70
  simp only [ufL,grade,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g172
  clear * - e h;omega
private theorem routegN (a:Batch .nr flag active true true true true true false .eight A v x) :
 Pending A v x .uDgN:=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g174 (v i)<=(-5)*(v i).a+(-5)*(v i).h+(10)*(v i).j+(20)*(v i).aa+(20)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g71 false
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g174
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.V
  have b6:=a.f.cost
  have b7:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b7
  have b8:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8;omega
 ·have step (i : ι) (hi:i ∈ A):g175 (v i)<=(-83)*(v i).a+(-83)*(v i).h+(166)*(v i).j+(332)*(v i).aa+(-544)*(v i).bb+(332)*(v i).v+(272)*(v i).sec:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g71 true
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g175
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.odd
  have b6:=a.o.V
  have b7:=a.ch.sec
  have b8:=a.bound.height
  have b9:=a.f.cost
  have b10:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b10
  have b11:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11;omega
 ·have step (i : ι) (hi:i ∈ A):g176 (v i)<=(-1)*(v i).a+(-1)*(v i).h+(4)*(v i).aa+(-8)*(v i).bb+(2)*(v i).j+(4)*(v i).v+(4)*(v i).sec:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .nr3_1 .nr3_1
   simp only [ufq] at h
   unfold g176
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.den
  have b4:=a.o.odd
  have b5:=a.o.first
  have b6:=a.o.V
  have b7:=a.ch.sec
  have b8:=a.bound.height
  have b9:=a.f.cost
  have b10:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b10
  have b11:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11;omega
 ·have step (i : ι) (hi:i ∈ A):g177 (v i)<=(-3)*(v i).a+(-3)*(v i).h+(6)*(v i).j+(12)*(v i).aa+(-40)*(v i).bb+(12)*(v i).v+(20)*(v i).sec:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .c75gN .c75gN
   simp only [ufq] at h
   unfold g177
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.odd
  have b6:=a.o.V
  have b7:=a.ch.sec
  have b8:=a.bound.height
  have b9:=a.f.cost
  have b10:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b10
  have b11:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.pc rfl
  have h:=w.wide .extra76gN .extra76gN
  simp only [ufq] at h
  unfold g178
  clear * - e h;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.pc rfl
  have h:=w.grades.g70
  simp only [ufL,grade,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g172
  clear * - e h;omega
private theorem routegO (a:Batch .nr flag active true true true true true false .full A v x) :
 Pending A v x .uDgO:=by
 refine ⟨?_⟩
 ·have step (i : ι) (hi:i ∈ A):g179 (v i)<=(-1)*(v i).a+(-1)*(v i).h+(2)*(v i).j+(4)*(v i).aa+(4)*(v i).v+(64)*(v i).Pay:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .c75gO .c75gO
   simp only [ufq] at h
   unfold g179
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.V
  have b6:=a.ch.paid
  have b7:=a.f.cost
  have b8:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b8
  have b9:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9;omega
private theorem routegP (a:Batch .nr flag active true true true true true true tier A v x) :
 Pending A v x .uDgP:=by
 refine ⟨?_,?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g268 (v i)<=(-80046557)*(v i).a+(-80046557)*(v i).h+(160093114)*(v i).j+(320186228)*(v i).aa+(320186228)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g71 true
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g268
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.V
  have b6:=a.f.cost
  have b7:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b7
  have b8:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.pc rfl
  have h:=w.grades.g68
  simp only [ufQ,grade,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g207
  clear * - e h;omega
 ·exact a.bound.poles rfl
 ·intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  refine ⟨?_,?_,?_⟩
  ·exact (w.layer rfl).2
  ·exact w.more.2
  ·have e:=w.pc rfl
   have h:=w.wide .c75gP .c75gP
   simp only [ufq] at h
   clear * - e h;omega
private theorem routegQ (a:Batch .nr flag active true true false true deeper top tier A v x) (lv:utO tier) :
 Pending A v x .uDgQ:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g272 (v i)<=(-1)*(v i).a+(-1)*(v i).h+(2)*(v i).j+(4)*(v i).aa+(4)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g70
   simp only [ufL,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g272
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.V
  have b6:=a.f.cost
  have b7:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b7
  have b8:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8;omega
 ·have step (i : ι) (hi:i ∈ A):g273 (v i)<=(-3)*(v i).a+(-3)*(v i).h+(6)*(v i).j+(12)*(v i).aa+(12)*(v i).v+(12)*(v i).Pay:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g71 false
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g273
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.V
  have b6:=a.ch.paid
  have b7:=a.f.cost
  have b8:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b8
  have b9:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9;omega
 ·have step (i : ι) (hi:i ∈ A):g274 (v i)<=(4)*(v i).Pay:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .c75gQ (.c75gQ lv)
   simp only [ufq] at h
   unfold g274
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.ch.paid
  clear * - b b1;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.pc rfl
  have h:=w.grades.g68
  simp only [ufQ,grade,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g207
  clear * - e h;omega
 ·intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·exact (w.ratio (Or.inr rfl)).1.2
  ·exact (w.ratio (Or.inr rfl)).2 rfl rfl
  ·have h:=w.site rfl
   clear * - h lv
   cases tier <;> simp only [utO,uzm,utv] at * <;> omega
  ·have e:=w.pc rfl
   have h:=w.grades.g60
   simp only [grade,grade,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
  ·have e:=w.pc rfl
   have h:=w.grades.g61
   simp only [ue7,grade,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
  ·have e:=w.pc rfl
   have h:=w.grades.g68
   simp only [ufQ,grade,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
  ·have e:=w.pc rfl
   have h:=w.wide .c75gQ (.c75gQ lv)
   simp only [ufq] at h
   clear * - e h;omega
  ·have e:=w.pc rfl
   have h:=w.wide .nr6_g4_0 (.nr6_g4_0 lv)
   simp only [ufq] at h
   clear * - e h;omega
  ·have e:=w.pc rfl
   have h:=w.grades.g67
   simp only [ufH,grade,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
  ·have e:=w.pc rfl
   have h:=w.grades.g70
   simp only [ufL,grade,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
  ·have e:=w.pc rfl
   have h:=w.grades.g71 false
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
private theorem routegR (a:Batch .nr flag active true true false false deeper top tier A v x) :
 Pending A v x .uDgR:=by
 refine ⟨?_,?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g272 (v i)<=(-1)*(v i).a+(-1)*(v i).h+(2)*(v i).j+(4)*(v i).aa+(4)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g70
   simp only [ufL,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g272
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.V
  have b6:=a.f.cost
  have b7:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b7
  have b8:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8;omega
 ·have step (i : ι) (hi:i ∈ A):g273 (v i)<=(-3)*(v i).a+(-3)*(v i).h+(6)*(v i).j+(12)*(v i).aa+(12)*(v i).v+(12)*(v i).Pay:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g71 false
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g273
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.V
  have b6:=a.ch.paid
  have b7:=a.f.cost
  have b8:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b8
  have b9:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9;omega
 ·exact a.bound.poles rfl
 ·intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  ·exact (w.ratio (Or.inr rfl)).1.2
  ·exact w.more.2
  ·exact w.more.1
  ·exact (w.contract (Or.inr rfl) rfl).2.1
  ·exact (w.contract (Or.inr rfl) rfl).2.2.2.1
  ·rw [w.pl.pole]
   exact (w.contract (Or.inr rfl) rfl).2.2.2.2
private theorem routegS (a:Batch .nr flag active true true false true deeper top .two A v x) :
 Pending A v x .uDgS:=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g278 (v i)<=(-1)*(v i).a+(-1)*(v i).h+(2)*(v i).j+(4)*(v i).aa+(4)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g68
   simp only [ufQ,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g278
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.V
  have b6:=a.f.cost
  have b7:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b7
  have b8:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8;omega
 ·have step (i : ι) (hi:i ∈ A):g273 (v i)<=(-3)*(v i).a+(-3)*(v i).h+(6)*(v i).j+(12)*(v i).aa+(12)*(v i).v+(12)*(v i).Pay:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g71 false
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g273
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.V
  have b6:=a.ch.paid
  have b7:=a.f.cost
  have b8:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b8
  have b9:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9;omega
 ·have step (i : ι) (hi:i ∈ A):g279 (v i)<=(-1)*(v i).a+(-1)*(v i).h+(2)*(v i).j+(4)*(v i).aa+(-16)*(v i).bb+(4)*(v i).v+(8)*(v i).sec:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.wide .c75gS .c75gS
   simp only [ufq] at h
   unfold g279
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.odd
  have b6:=a.o.V
  have b7:=a.ch.sec
  have b8:=a.bound.height
  have b9:=a.f.cost
  have b10:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b10
  have b11:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11;omega
 ·have step (i : ι) (hi:i ∈ A):g272 (v i)<=(-1)*(v i).a+(-1)*(v i).h+(2)*(v i).j+(4)*(v i).aa+(4)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g70
   simp only [ufL,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g272
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.V
  have b6:=a.f.cost
  have b7:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b7
  have b8:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8;omega
 ·apply Finset.sum_nonpos
  intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  have e:=w.pc rfl
  have h:=w.grades.g61
  simp only [ue7,grade,Bool.false_eq_true,ite_true,ite_false] at h
  unfold g280
  clear * - e h;omega
 ·exact a.bound.poles rfl
private theorem routegT (a:Batch .nr flag active true false fine even deeper top tier A v x) :
 Pending A v x .uDgT:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g281 (v i)<=(-5)*(v i).a+(-5)*(v i).h+(10)*(v i).j+(20)*(v i).aa+(20)*(v i).v+(8)*(v i).Pay:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g70
   simp only [ufL,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g281
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.V
  have b6:=a.ch.paid
  have b7:=a.f.cost
  have b8:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b8
  have b9:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9;omega
 ·have step (i : ι) (hi:i ∈ A):g282 (v i)<=(-3)*(v i).a+(-3)*(v i).h+(6)*(v i).j+(12)*(v i).aa+(12)*(v i).v+(12)*(v i).Pay:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g71 true
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g282
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.V
  have b6:=a.ch.paid
  have b7:=a.f.cost
  have b8:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b8
  have b9:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8 b9;omega
 ·have step (i : ι) (hi:i ∈ A):g278 (v i)<=(-1)*(v i).a+(-1)*(v i).h+(2)*(v i).j+(4)*(v i).aa+(4)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g68
   simp only [ufQ,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g278
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.V
  have b6:=a.f.cost
  have b7:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b7
  have b8:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8;omega
 ·exact a.bound.poles rfl
 ·intro i hi
  obtain ⟨p,w⟩:=a.atSite i hi
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·exact (w.ratio (Or.inr rfl)).1.1
  ·exact (w.ratio (Or.inr rfl)).1.2
  ·have e:=w.pc rfl
   have h:=w.grades.g60
   simp only [grade,grade,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
  ·have e:=w.pc rfl
   have h:=w.grades.g61
   simp only [ue7,grade,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
  ·have e:=w.pc rfl
   have h:=w.grades.g68
   simp only [ufQ,grade,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
  ·have e:=w.pc rfl
   have h:=w.grades.g67
   simp only [ufH,grade,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
  ·have e:=w.pc rfl
   have h:=w.grades.g70
   simp only [ufL,grade,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
  ·have e:=w.pc rfl
   have h:=w.grades.g71 true
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   clear * - e h;omega
private theorem routegU (a:Batch .nr flag active false pure fine even deeper top tier A v x) :
 Pending A v x .uDgU:=by
 refine ⟨?_,?_,?_⟩
 ·have step (i : ι) (hi:i ∈ A):g180 (v i)<=(-1)*(v i).a+(-1)*(v i).h+(2)*(v i).j+(4)*(v i).aa+(4)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g61
   simp only [ue7,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g180
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.V
  have b6:=a.f.cost
  have b7:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b7
  have b8:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8;omega
 ·have step (i : ι) (hi:i ∈ A):g181 (v i)<=(-1)*(v i).a+(-1)*(v i).h+(2)*(v i).j+(4)*(v i).aa+(4)*(v i).v:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g70
   simp only [ufL,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g181
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.o.leading
  have b2:=a.o.middle
  have b3:=a.o.first
  have b4:=a.o.den
  have b5:=a.o.V
  have b6:=a.f.cost
  have b7:=a.caps.top
  simp only [Tag.route,ucs.Route.cap] at b7
  have b8:=a.f.firstCap
  clear * - b b1 b2 b3 b4 b5 b6 b7 b8;omega
 ·have step (i : ι) (hi:i ∈ A):g182 (v i)<=(4)*(v i).Pay:=by
   obtain ⟨p,w⟩:=a.atSite i hi
   have e:=w.pc rfl
   have h:=w.grades.g71 false
   simp only [ufY,grade,Bool.false_eq_true,ite_true,ite_false] at h
   unfold g182
   clear * - e h;omega
  have b:=Finset.sum_le_sum step
  try simp only [Finset.sum_add_distrib,<- Finset.mul_sum] at b
  have b1:=a.ch.paid
  clear * - b b1;omega
private theorem routePrices {paid:Prop} (rows : ∀ t,¬ Miss x t->paid) (r:ujG.Wall77.Route) :
 Prices x paid r:=by
 cases r <;> simp only [Prices] <;> repeat' first | apply And.intro | exact rows _
private theorem productChoice (a:Batch .pb flag active flat pure fine even deeper top tier A v x)
 (test : ¬ 524288+x.o-x.j<=x.k+2*(x.p-x.v)) :
 x.costV<=2*(x.r-524288)+(x.firstMax-x.y)/\
 (524288+x.o-x.j<=x.k+2*(x.p-x.v)\/1048576<=4*(x.p-x.v)+x.k+2*(x.r+x.j+x.u-x.y)):=by
 have b (i : ι) (hi:i ∈ A) :
  0<=2*(v i).K-4*(v i).H+2*(v i).j+4*(v i).i-2*(v i).T+2*(v i).v:=by
  obtain ⟨_,w⟩:=a.atSite i hi
  have h:=w.grades.g66b
  simp only [ufp] at h
  clear * - h;omega
 have g:=Finset.sum_nonneg b
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,<- Finset.mul_sum] at g
 have kk:=a.o.sumK2
 rw [<- Finset.mul_sum] at kk
 have o:=a.f.first
 have j:=a.o.first
 have h:=a.o.triple
 have t:=a.o.T
 have s:=a.o.slots
 have v₀:=a.o.V
 have m:=(a.zero rfl).sameHeight
 have d:=a.caps.product rfl
 clear * - test g kk o j h t s v₀ m d
 omega
theorem Batch.choose {c:Tag} {u : ι->Raw} {b : ι->Extra} {paid:Prop}
 (a:Batch c flag active flat pure fine even deeper top tier A (views u b) x)
 (rows : ∀ t,¬ Miss x t->paid) :
 Choice A u b x paid c flag:=by
 have p:=routePrices rows
 cases c
 all_goals simp only [Choice,reduceCtorEq,false_and,true_and,ite_false,ite_true]
 case ha =>
  cases flag <;> simp only [reduceCtorEq,ite_false,ite_true]
  ·exact p .uDgh
  ·exact ⟨.uDgg,rfl,routegg a,p _⟩
 case hb => exact p .uDgi
 case qb => exact p .uDgf
 case np => exact p .uDf5
 case four =>
  cases flag
  ·exact ⟨.uDf3,rfl,routef3 a,p _⟩
  rcases le_or_gt (x.b-4*((x.e-2*x.o)/2)+28) 0 with h|h
  ·exact ⟨.uDf1,rfl,routef1 a h,p _⟩
  ·exact ⟨.uDf2,rfl,routef2 a h,p _⟩
 case eight =>
  cases active
  ·exact ⟨.uDfw,rfl,routefw a,p _⟩
  cases flag
  ·exact ⟨.uDfx,rfl,routefx a,p _⟩
  ·exact ⟨.uDfy,rfl,routefy a,p _⟩
 case pa =>
  cases flag
  ·exact ⟨.uDgW,rfl,routegW a,p _⟩
  rcases le_or_gt (x.b-4*((x.e-2*x.o)/2)) 0 with h|h
  ·exact ⟨.uDgX,rfl,routegX a h,p _⟩
  ·exact ⟨.uDgY,rfl,routegY a h,p _⟩
 case pb =>
  by_cases h:524288+x.o-x.j<=x.k+2*(x.p-x.v)
  ·exact ⟨.uDgZ,rfl,routegZ a h,p _⟩
  obtain ⟨v,q⟩:=productChoice a h
  exact ⟨.uDga,rfl,routega a v q,p _⟩
 case qa =>
  rcases le_max_iff.mp (a.bound.slit rfl) with h|h
  ·cases flat
   ·exact ⟨.uDgb,rfl,routegb a h,p _⟩
   ·exact ⟨.uDgc,rfl,routegc a h,p _⟩
  ·cases flat
   ·exact ⟨.uDgd,rfl,routegd a h,p _⟩
   ·exact ⟨.uDge,rfl,routege a h,p _⟩
 case ea => exact ⟨.uDfz,rfl,routefz a,p _⟩
 case eb => exact ⟨.uDf0,rfl,routef0 a,p _⟩
 case tilt => exact ⟨.uDgj,rfl,routegj a,p _⟩
 case lg => exact ⟨.uDf4,rfl,routef4 a,p _⟩
 case ns => exact ⟨.uDgV,rfl,routegV a,p _⟩
 case nq =>
  cases flat
  ·exact ⟨.uDf6,rfl,routef6 a,p _⟩
  cases pure
  ·cases even
   ·exact ⟨.uDgJ,rfl,routegJ a,p _⟩
   ·exact ⟨.uDgI,rfl,routegI a,p _⟩
  cases fine
  ·cases even
   ·exact ⟨.uDgE,rfl,routegE a,p _⟩
   cases tier
   ·exact ⟨.uDgG,rfl,routegG a,p _⟩
   ·exact ⟨.uDgH,rfl,routegH a,p _⟩
   all_goals exact ⟨.uDgF,rfl,routegF a True.intro,p _⟩
  cases even
  ·exact ⟨.uDf7,rfl,routef7 a,p _⟩
  cases deeper
  ·cases tier
   ·exact ⟨.uDgD,rfl,routegD a,p _⟩
   all_goals exact ⟨.uDgC,rfl,routegC a True.intro,p _⟩
  cases top
  ·cases tier
   ·exact ⟨.uDf9,rfl,routef9 a,p _⟩
   all_goals exact ⟨.uDf8,rfl,routef8 a True.intro,p _⟩
  ·cases tier
   ·exact ⟨.uDgB,rfl,routegB a,p _⟩
   all_goals exact ⟨.uDgA,rfl,routegA a True.intro,p _⟩
 case nr =>
  cases flat
  ·exact ⟨.uDgU,rfl,routegU a,p _⟩
  cases pure
  ·exact ⟨.uDgT,rfl,routegT a,p _⟩
  cases fine
  ·cases even
   ·exact ⟨.uDgR,rfl,routegR a,p _⟩
   cases tier
   ·exact ⟨.uDgS,rfl,routegS a,p _⟩
   all_goals exact ⟨.uDgQ,rfl,routegQ a True.intro,p _⟩
  cases even
  ·exact ⟨.uDgK,rfl,routegK a,p _⟩
  cases deeper
  ·exact ⟨.uDgL,rfl,routegL a,p _⟩
  cases top
  ·cases tier
   ·exact ⟨.uDgM,rfl,routegMtwo a,p _⟩
   ·exact ⟨.uDgM,rfl,routegMfour a,p _⟩
   ·exact ⟨.uDgN,rfl,routegN a,p _⟩
   ·exact ⟨.uDgO,rfl,routegO a,p _⟩
  ·exact ⟨.uDgP,rfl,routegP a,p _⟩
end ubQ.Cp60.Collect77
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60.Collect77
section
open Polynomial ubl ubY ucB ucP ujA
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open Wall77 (Site)
open ujG.Wall77 (Point Route)
open P6NewSharp77 (Inputs)
set_option maxHeartbeats 5500000
set_option maxRecDepth 18000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom
def grid:I ↪ L:=
 ⟨fun i => jK (BinaryIRSProfile.domain i),(jK).injective.comp BinaryIRSProfile.domain.injective⟩
private theorem grid_mem (s:Finset I) (i:I) (x:L) (hx:x=grid i) :
 x ∈ s.map grid ↔ i ∈ s:=by rw [hx,Finset.mem_map' grid]
private theorem gateWeight (b:Inputs):b.hE.natDegree+5242874<=b.f.WF:=by
 let a:=uiU.cf b.f.F 1 4
 have an:a≠0:=by
  unfold a uiU.cf
  rw [<- b.f.quartic,coeff_natDegree]
  apply leadingCoeff_ne_zero.mpr
  intro z
  have hd:=b.f.quartic
  rw [z,natDegree_zero] at hd
  exact (by decide:(0:ℕ)≠4) hd
 have h:b.hE.natDegree<=a.natDegree:=natDegree_le_of_dvd (b.gate.all 4) an
 have e:a.natDegree+4*1048575+1048574<=b.f.WF:=
  (ubi.ug4 _ _ _).mp b.f.fw.le 1 4 a.natDegree
   (by change a.coeff _≠0;rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr an)
 omega
variable {D : ubN} {s : ubh D} {p q : K[X]} {R T : E}
variable (A : NativeAlphaData s p q R T)
variable (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
def raw (r:K[X]) (v w bonus:G) (m:L->ℤ) (x:L):Raw:=
 ⟨ord x (ext A.layer.next),ord x (ext (planeMap A.G)),
  ord x (ext (planeMap (D.gj 2))),ord x (ext (planeMap (D.gj 1))),
  ord x (ext (planeMap A.Y)),m x,ord x (ext (udG p q r)),-ord x (ext (ud5 s q r)),
  ord x (ext R),ord x (ext T),ord x (ext (planeMap (A.secondG B))),
  ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))),ord x (ext B.next),
  ord x (ext (A.secondPhi B)),ord x (ext (planeMap B.den)),ucY D x,
  ord x (ext (planeMap Ndom)),uem D x,udQ D x,ord x (ext (planeMap A.layer.den)),
  ord x (ext A.P),ord x v,ord x w,ord x bonus,ucs.uwp D x⟩
def point (b:Inputs) (r:K[X]) (c:Tag) (v:G) (flag:Bool) (x25:ℤ):Point:=
 let bound:=NativeAlphaData.bound4 D s
 let y:ℤ:=A.layer.den.natDegree
 ⟨(D.W_F:ℤ)-5242874,↑(D.n0+D.n1),D.n3,(uby.denominator (D.gj 2)).natDegree,
  D.n0,D.n1,(D.gj 2).natDegree,((D.gj 1).natDegree:ℤ)-2097152,
  spatialDegree (udG p q r),spatialDegree (planeMap q*ud5 s q r),
  max 0 (spatialDegree (planeValue s)-wY),spatialDegree (rationalOdd (udN D)),
  spatialDegree R,spatialDegree A.layer.next,y,(max B.num.natDegree B.den.natDegree:ℤ),
  spatialDegree B.next,spatialDegree A.P,spatialDegree (rationalOdd A.layer.next),
  bound,A.secondPhiPoleDegree B,ucu.nativeExceptional D,height A+y,
  c.route.cap ((bound-2097152)/2+2*spatialDegree T) (height A) (spatialDegree R),
  spatialDegree v,c.limit bound (distance A) (height A),cap63 c flag bound (distance A),
  (ucb.udc b.f).card,x25,b.hE.natDegree⟩
def offCount (S:Finset L) (u:L->Raw):=
 ∑ x ∈ S,exterior ((u x).view ⟨0,0⟩)
private theorem gridOrders (b:Inputs) {z:K} (dz:ucb.NativeAt b.f z (b.P z) (b.Az z))
 (eq:dz.D=D) (bn:D.gj 1≠0) (x:L) (a:Site)
 (ix:a.i=ucY D x) (ex:a.E=ucs.uwp D x) (hx:a.H=udQ D x)
 (en:a.e=ord x (ext (planeMap Ndom))) (lead:a.a=ord x (ext (planeMap (D.gj 2))))
 (mid:a.h=ord x (ext (planeMap (D.gj 1)))-a.e) :
 Locator a/\thin a<=if x ∈ (ucb.udc b.f).map grid then 1 else 0:=by
 subst D
 by_cases n : ∃ i:I,x=jK (BinaryIRSProfile.domain i)
 ·obtain ⟨i,hi⟩:=n
  have hm:=grid_mem (ucb.udc b.f) i x hi
  have he:a.e=1:=en.trans (ulo x ⟨i,hi⟩)
  have ik:a.i=if dz.D.k i<2 then 1 else 0:=by
   rw [ix,ucY,show uxJ dz.D=(Finset.univ.filter fun j => dz.D.k j<2).map grid from rfl]
   simp only [grid_mem _ i x hi,Finset.mem_filter,Finset.mem_univ,true_and]
  have tk:=hx.trans (upg _ i x hi)
  have ek:a.E=if i ∈ ujU dz.D then 1 else 0:=by
   rw [ex,ucs.uwp,show ucs.jTQ dz.D=(ujU dz.D).map grid from rfl]
   simp only [grid_mem _ i x hi]
  have cap:dz.D.k i<=3:=by rw [dz.orders];exact b.kcap i
  rw [hi,ucj,<- eq_rootMultiplicity_map (jK).injective] at lead mid
  have triple (h:a.H=1):a.a=1/\a.h>=2:=by
   have ht:dz.D.k i=3:=by split at tk <;> omega
   have ll:=(u2c i ht (dz.primitiveFibre i)).2.2.2
   have ml:=(le_rootMultiplicity_iff bn).mpr (uBAT i ht)
   clear * - lead mid he ll ml
   omega
  by_cases j:i ∈ ujU dz.D
  ·rw [if_pos j] at ek
   obtain ⟨k,root⟩:=(Finset.mem_filter.mp j).2
   have l:=(rootMultiplicity_pos dz.D.ucc).mpr
    (show (dz.D.gj 2).IsRoot (BinaryIRSProfile.domain i) from root)
   have pos:1<=a.a:=by clear * - lead l;omega
   simp only [k,show ¬(2:ℕ)<2 by decide,show (2:ℕ)≠3 by decide,if_false] at ik tk
   refine ⟨⟨by omega,by omega,triple,fun _ => pos,by omega⟩,?_⟩
   unfold thin
   split
   ·rename_i hit
    have mem:i ∈ ucb.udc b.f:=by
     by_cases high:2<=(dz.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)
     ·rw [urY] at j
      exact ucb.uAzv dz i (by rw [<- dz.orders];exact k)
       ((dz.slopeFibre i).mp (Finset.mem_filter.mp j).2.2) high
     have mb:2<=(dz.D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i):=by
      have h:=upT (D:=dz.D) i (by omega)
      have:=(rootMultiplicity_pos bn).mpr (show (dz.D.gj 1).IsRoot _ from h)
      clear * - mid he hit lead l high this;omega
     exact ucb.uAzx dz i k bn l mb
    rw [if_pos (hm.mpr mem)]
   ·split <;> omega
  ·rw [if_neg j] at ek
   have plain:a.e=1/\a.i=0/\a.H=0/\a.E=0->a.a=0:=by
    intro low
    have k:dz.D.k i=2:=by clear * - low ik tk cap;split_ifs at * <;> omega
    have miss : ¬ (dz.D.gj 2).IsRoot (BinaryIRSProfile.domain i):=
     fun h => j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,h⟩)
    rw [lead,rootMultiplicity_eq_zero miss,Nat.cast_zero]
   refine ⟨⟨by omega,?_,triple,by omega,plain⟩,?_⟩
   ·clear * - ik ek tk he;split_ifs at * <;> omega
   ·unfold thin;split_ifs <;> omega
 ·have away (s:Finset I):x ∉ s.map grid:=by
   intro h
   obtain ⟨i,_,e⟩:=Finset.mem_map.mp h
   exact n ⟨i,e.symm⟩
  have he:=en.trans (usX x n)
  have ai:a.i=0:=ix.trans (if_neg (away _))
  have at3:a.H=0:=hx.trans (if_neg (away _))
  have ae:a.E=0:=ex.trans (if_neg (away _))
  refine ⟨⟨by omega,by omega,by omega,by omega,by omega⟩,?_⟩
  unfold thin;split_ifs <;> omega
private theorem nz62 (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
def supp (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem u3G (u:E) (un:u≠0) (s:Finset L) (h:supp (ext u)⊆s):
 (∑ x∈s,ord x (ext u))=spatialDegree u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
def supports (r:K[X]) (v w bonus:G):List (Finset L):=
 [supp (ext (udG p q r)),
  supp (ext (ud5 s q r)),
  supp (ext B.next),
  supp (ext A.P),
  supp (ext (planeMap (D.gj 2))),
  supp (ext (planeMap (D.gj 1))),
  supp (ext (planeMap Ndom)),
  (ratModel (ext (A.secondPhi B))).denom.roots.toFinset,
  uil D,
  uxJ D,
  ui8 D,
  ucs.jTQ D,
  ((D.gj 2).map jK).roots.toFinset,
  supp (ext A.layer.next),
  supp (ext (planeMap A.layer.den)),
  supp (ext (planeMap B.den)),
  supp v,
  supp (ext R),
  supp (ext T),
  supp w,
  supp bonus]
def support (r:K[X]) (v w bonus:G):Finset L:=
 cover (supports A B r v w bonus)
private theorem sumPoly (a:K[X]) (n:a≠0) (S:Finset L) (h:supp (ext (planeMap a)) ⊆ S) :
 (∑ i ∈ S,ord i (ext (planeMap a)))=(a.natDegree:ℤ):=by
 have l:=u3G _ (nz62 _ n) _ h
 rwa [spatialDegree_algebraMap] at l
private theorem sumField (a:G) (S:Finset L) (h:supp a ⊆ S) :
 (∑ i ∈ S,ord i a)=spatialDegree a:=
 ujp a S (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)
private theorem domNe:Ndom≠0:=by
 intro h
 have e:=udu
 rw [h,natDegree_zero] at e
 omega
private theorem sumNative (b:Inputs) (r:K[X]) {c:Tag} {v w bonus:G} {flag:Bool}
 (m:L->ℤ) (pass:Pass A r c v w)
 (fee:spatialDegree bonus<=cap63 c flag (NativeAlphaData.bound4 D s) (distance A))
 (cap : ∀ i,D.k i≤3) (bn:D.gj 1≠0)
 (kn:udG p q r≠0) (un:ud5 s q r≠0) (Rn:R≠0) (Tn:T≠0)
 (tr:spatialDegree R=spatialDegree T+524288)
 (loss:1048576+spatialDegree (rationalOdd (udN D))-
  spatialDegree (planeMap q*ud5 s q r)=-spatialDegree (ud5 s q r))
 (od:spatialDegree (rationalOdd A.layer.next)=spatialDegree B.next+2*(B.den.natDegree:ℤ))
 (ok : ∀ x,(raw A B r v w bonus m x).Valid c) (x25:ℤ)
 (S:Finset L) (sub0:support A B r v w bonus ⊆ S) :
 Sums c S (raw A B r v w bonus m) (point A B b r c v flag x25):=by
 have sub : ∀ t ∈ supports A B r v w bonus,t ⊆ S:=
  fun _ h => (covered (l:=supports A B r v w bonus) h).trans sub0
 simp only [supports,List.forall_mem_cons] at sub
 obtain ⟨ck,cu,cf,cp,ca,cb,cm,ct,cc,ci,co,ce,cg,cl,cd,cd2,cv,cr,ctt,cw,cfee,_⟩:=sub
 have ds:=sumPoly _ B.den_ne S cd2
 have ts:=u3G _ Tn _ ctt
 have us:=u3G _ un _ cu
 have tsΦ:=uxK _ S ct
 have ex:(ucs.jTQ D).card=ucu.nativeExceptional D:=by
  unfold ucs.jTQ ucu.nativeExceptional
  rw [Finset.card_map,urY]
 refine ⟨fun i _ => ok i,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals simp only [raw,point]
 ·exact u3G _ kn S ck
 ·exact uo9 D cap S cc
 ·unfold ucY
  exact (onSupport _ S ci).trans (congrArg (Nat.cast:ℕ->ℤ) (uDdj D))
 ·exact urE D S co
 ·exact sumPoly _ D.ucc S ca
 ·simpa only [sub_add_cancel] using sumPoly _ bn S cb
 ·simpa only [udu,Nat.cast_ofNat] using sumPoly _ domNe S cm
 ·rw [unq jK (D.gj 2) D.ucc S cg,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ucj];omega
 ·exact u3G _ A.layer.next_ne S cl
 ·exact u3G _ B.next_ne S cf
 ·exact sumPoly _ A.layer.den_ne S cd
 ·rw [<- ds] at od
  exact od
 ·intro h
  exact u3G _ (fun e => Bool.false_ne_true (h.symm.trans (pass.same.mpr e))) S cp
 ·have f (i:L):max 0 (-ord i (ext (A.secondPhi B)))=
   ((-ord i (ext (A.secondPhi B))).toNat:ℤ):=by omega
  simp only [f,<- Nat.cast_sum]
  exact congrArg (Nat.cast:ℕ->ℤ) tsΦ
 ·simp only [neg_neg]
  exact us.trans (by clear * - loss;omega)
 ·exact u3G _ Rn S cr
 ·rw [<- ts] at tr
  exact tr
 ·exact sumField v S cv
 ·exact (sumField w S cw).le.trans pass.lc
 ·exact (sumField bonus S cfee).le.trans fee
 ·unfold ucs.uwp
  exact (onSupport _ S ce).trans (congrArg (Nat.cast:ℕ->ℤ) ex)
def payments (p q:G) (i:L):Extra:=⟨ord i p,ord i q⟩
def enlarged (S:Finset L) (p q:G):=S ∪ (supp p ∪ supp q)
/-- One simultaneous choice of the ratio and second-denominator tiers.
All local grades and congruences use those same choices. -/
def Layers (c:Tag) (flag active:Bool) (S:Finset L) (u:L->Raw) (p q:G):Prop:=
 ∃ (flat pure fine deeper top even:Bool) (tier:wdb),
  (∀ i,u2s c flat (u i).R (u i).T (ord i p)/\
   ((c=.nq\/c=.nr)->uwk flat pure fine (u i).R (u i).T (ord i p)))/\
  (fine=true->∀ i,if deeper then ((u i).R-(u i).T)%32=0/\
   (if top then ((u i).R-(u i).T)%64=0 else (u i).R-(u i).T-((u i).R-(u i).T)%64<=ord i p)
   else (u i).R-(u i).T-((u i).R-(u i).T)%32<=ord i p)/\
  (∀ i,let g:=(u i).G
   let z:=(u i).bb
   ((g=0\/z=0)/\(if even then (g-z)%2=0/\g%2=0 else g-(g-z)%2<=ord i q/\g-g%2<=ord i q))/\
   (even=true->utv tier g z (ord i q)))/\
  ((c=.nq\/c=.nr)->flat=true->∀ i,wn8 even pure fine tier (u i).G (u i).bb
   (ord i q) (u i).R (u i).T (u i).U)/\
  (∀ i ∈ S,(u i).grades (payments p q i) c flag active flat pure fine even deeper top tier)
theorem Layers.scored {c:Tag} {flag active:Bool} {S:Finset L} {u:L->Raw} {p q:G}
 (l:Layers c flag active S u p q) (val : ∀ i,(u i).Valid c) :
 ∀ i ∈ S,Scored c (views u (payments p q) i):=by
 obtain ⟨_,_,_,_,_,_,_,_,_,_,_,gs⟩:=l
 exact fun i hi => Raw.scored (u:=u i) (b:=payments p q i) (val i) (gs i hi)
private theorem sumCharges {c:Tag} {u:L->Raw} {x:Point} {S:Finset L} {p q:G}
 (s:Sums c (enlarged S p q) u x)
 (bound:4*(spatialDegree p+x.r)<=x.b)
 (cost:spatialDegree q<=x.u+(x.fo-x.d)/2) :
 Charges (enlarged S p q) (views u (payments p q)) x:=by
 have bp:=sumField p (enlarged S p q) (Finset.subset_union_left.trans Finset.subset_union_right)
 have bq:=sumField q (enlarged S p q) (Finset.subset_union_right.trans Finset.subset_union_right)
 have odd:=s.odd
 constructor
 ·simp only [views,Raw.view,payments,bp]
  exact bound
 ·simp only [views,Raw.view,payments,bq]
  clear * - odd cost;omega
private theorem separate {u v:E} (hn:u+v≠0) :
 (u≠0/\spatialDegree (u+v)<=spatialDegree u)\/
 (v≠0/\spatialDegree (u+v)<=spatialDegree v):=by
 by_cases a:u=0
 ·subst u;rw [zero_add] at hn ⊢;exact .inr ⟨hn,le_rfl⟩
 by_cases d:v=0
 ·subst v;rw [add_zero];exact .inl ⟨a,le_rfl⟩
 exact (le_max_iff.mp (ukm hn)).imp (fun h => ⟨a,h⟩) (fun h => ⟨d,h⟩)
private theorem distanceBound {R T Φ : E} {d n ν : K[X]} {γ : K} {cap e o:ℤ}
 (dn:d≠0) (tn:T≠0) (pn : Φ≠0)
 (form : Φ=planeMap d*R+planeMap (ν*d+C γ*n)*T)
 (sum:R+planeMap ν*T=0\/4*spatialDegree (R+planeMap ν*T)<=cap-2097152)
 (tr:spatialDegree R=spatialDegree T+524288)
 (eq:2*(spatialDegree Φ-(d.natDegree:ℤ)+524288)=e-2*o) :
 2*e<=cap+4*o\/e<=2*(o+spatialDegree R+((max n.natDegree d.natDegree:ℤ)-d.natDegree)):=by
 have fm : Φ=planeMap d*(R+planeMap ν*T)+planeMap (C γ*n)*T:=by
  rw [form,map_add,map_mul planeMap ν d]
  ring
 have n0:=fm ▸ pn
 rcases separate n0 with ⟨an,ad⟩ | ⟨bn,bd⟩
 ·have rn:=right_ne_zero_of_mul an
  have b:=sum.resolve_left rn
  rw [<- fm,uc8 (nz62 _ dn) rn,spatialDegree_algebraMap] at ad
  left
  clear * - b ad eq;omega
 ·have kn:=left_ne_zero_of_mul bn
  rw [<- fm,uc8 kn tn,spatialDegree_algebraMap] at bd
  have h:(C γ*n).natDegree<=(C γ).natDegree+n.natDegree:=natDegree_mul_le
  rw [natDegree_C,zero_add] at h
  right
  clear * - bd eq tr h;omega
private theorem outside (r:K[X]) (qn:q≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative) (kn:udG p q r≠0)
 (x:L) (u:Raw) {c:Tag} (h:u.Valid c)
 (hq:ord x (ext (planeMap q))=u.j+2*u.g)
 (e:u.e=ord x (ext (planeMap Ndom))) (a:u.a=ord x (ext (planeMap (D.gj 2))))
 (mid:u.middle=ord x (ext (planeMap (D.gj 1)))) (det:u.det=ord x (ext (udG p q r)))
 (en:u.e=0) (an:u.a=1) (mn:0<u.middle-u.e):x ∈ uiU.spots D:=by
 have zero:=e.symm.trans en
 have away : ¬∃ i:I,x=jK (BinaryIRSProfile.domain i):=
  fun hit => zero_ne_one (zero.symm.trans (ulo x hit))
 have res:=Raw.off h en an (by clear * - en mn;omega)
 have vk:=res.1
 have vq:0<ord x (ext (planeMap q)):=by
  obtain ⟨_,_,_,t⟩:=h
  rw [hq,<- t.data.wronskian]
  exact res.2 _ _ _ t
 have lead:=a.symm.trans an
 rw [ucj] at lead vq mid
 have nz (p:K[X]) (n:p≠0):p.map jK≠0:=
  (Polynomial.map_ne_zero_iff (jK).injective).mpr n
 obtain ⟨az,ad⟩:=simpleRoot x _ (nz _ D.ucc) (by exact_mod_cast lead)
 have bz:((D.gj 1).map jK).eval x=0:=by
  have pm:0<((D.gj 1).map jK).rootMultiplicity x:=by clear * - mid en mn;omega
  have non:(D.gj 1).map jK≠0:=by
   intro z;rw [z,rootMultiplicity_zero] at pm;omega
  exact (rootMultiplicity_pos non).mp pm
 have qz:(q.map jK).eval x=0:=(rootMultiplicity_pos (nz q qn)).mp (by exact_mod_cast vq)
 have nn:=(_root_.map_ne_zero ext).mpr (nz62 _ domNe)
 have eq:ext (planeMap (p^2+q*r))=ext (udG p q r)*(ext (planeMap Ndom))^2:=by
  unfold udG
  rw [map_div₀,map_pow,div_mul_cancel₀ _ (pow_ne_zero _ nn)]
  simp only [map_add,map_pow,map_mul]
 have pos:0<ord x (ext (planeMap (p^2+q*r))):=by
  rw [eq,ord_mul x ((_root_.map_ne_zero ext).mpr kn) (pow_ne_zero _ nn),
   ord_pow x nn,zero,<- det]
  simpa using vk
 rw [ucj] at pos
 have cz:=bottomRoot jK x _ _ p q r az ad p2 qz (by exact_mod_cast pos)
 exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots (nz _ D.ucc)).mpr az),
  away,ad,bz,cz⟩
private theorem nativeRoots (b:Inputs) {z:K} (dz:ucb.NativeAt b.f z (b.P z) (b.Az z))
 (eq:dz.D=D) (hz:z ∈ b.S) (caught:uiU.Caught BinaryIRSProfile.domain b.f.F b.hE z)
 (r:K[X]) {c:Tag} {v w bonus:G} {flag:Bool} (m:L->ℤ)
 (bn:D.gj 1≠0) (qn:q≠0) (p2:p^2=(D.gj 2*D.gj 0).derivative) (kn:udG p q r≠0)
 (ok : ∀ i,(raw A B r v w bonus m i).Valid c)
 (wr : ∀ i,ord i (ext (planeMap q))=(raw A B r v w bonus m i).j+2*(raw A B r v w bonus m i).g)
 (S:Finset L) (extra:L->Extra) :
 Roots S (views (raw A B r v w bonus m) extra)
  (point A B b r c v flag (offCount S (raw A B r v w bonus m))):=by
 let u:=raw A B r v w bonus m
 let f:=views u extra
 have g (i:L):Locator (f i)/\thin (f i)<=if i ∈ (ucb.udc b.f).map grid then 1 else 0:=by
  apply gridOrders b dz eq bn i (f i) <;> simp only [f,u,views,Raw.view,raw]
 have wt:D.W_F=b.f.WF:=eq ▸ dz.weight
 have bound:(uiU.spots D).card<=b.hE.natDegree:=eq ▸ uiU.qaC dz (b.safe z hz) caught
 refine ⟨fun i _ => (g i).1,?_,rfl,?_,?_⟩
 ·have h:=countBound (U:=(ucb.udc b.f).map grid) (S:=S) (fun i => thin (f i)) fun i _ => (g i).2
  rw [Finset.card_map] at h
  exact h
 ·apply le_trans _ (Int.ofNat_le.mpr bound)
  apply countBound
  intro i _
  unfold exterior
  split
  ·rename_i hit
   have h:=outside r qn p2 kn i (u i) (ok i) (wr i) rfl rfl rfl rfl hit.1 hit.2.1 hit.2.2
   rw [if_pos h]
  ·split <;> omega
 ·change (b.hE.natDegree:ℤ)<=(D.W_F:ℤ)-5242874
  have:=gateWeight b
  clear * - this wt;omega
private theorem degreeTies {u v w:E} (un:u≠0) (vn:v≠0) (wn:w≠0) (eq:u+v=w) :
 let a:=spatialDegree u
 let b:=spatialDegree v
 let d:=spatialDegree w
 (a=b/\d<=a)\/(b=d/\a<=b)\/(a=d/\b<=a):=by
 subst w
 rcases lt_trichotomy (spatialDegree u) (spatialDegree v) with h|h|h
 ·exact .inr (.inl ⟨(usV un vn h).2.symm,h.le⟩)
 ·have q:=ukm wn
  rw [h,max_self,<- h] at q
  exact .inl ⟨h,q⟩
 ·rw [add_comm]
  exact .inr (.inr ⟨(usV vn un h).2.symm,h.le⟩)
private theorem leadingDegrees {u y v z η : K[X]} {a h j d fo P:ℤ}
 (yn:y≠0) (zn:z≠0) (cn:u*z+v*y≠0)
 (fn:alphaY η u y≠0) (gn:alphaY η v z≠0)
 (first:a+h=2*j+((alphaY η u y).natDegree:ℤ))
 (next:j=2*d+((alphaY η v z).natDegree:ℤ))
 (odd:fo=d+2*(z.natDegree:ℤ))
 (cross:P=d+2*((u*z+v*y).natDegree:ℤ)) :
 let b:=3*j+4*(y.natDegree:ℤ)
 let e:=a+h+2*fo
 let t:=2*j+2*P
 (e=b/\t<=e)\/(b=t/\e<=b)\/(e=t/\b<=e):=by
 have eq:alphaY η u y*z^4+alphaY η v z*y^4=(u*z+v*y)^4:=by
  rw [show (u*z+v*y)^4=(u*z)^4+(v*y)^4 from add_pow_char_pow _ _ 2 2,mul_pow,mul_pow]
  unfold alphaY
  linear_combination (y^4*z^4*(Polynomial.X+η^2*Polynomial.X^2))*CharTwo.two_eq_zero (R:=K[X])
 have map:=congrArg planeMap eq
 rw [map_add,map_mul,map_mul,map_pow,map_pow,map_pow] at map
 have nz:=nz62 _ zn
 have ny:=nz62 _ yn
 have nf:=nz62 _ fn
 have ng:=nz62 _ gn
 have nc:=nz62 _ cn
 have h₀:=degreeTies (mul_ne_zero nf (pow_ne_zero 4 nz))
  (mul_ne_zero ng (pow_ne_zero 4 ny)) (pow_ne_zero 4 nc) map
 simp only [uc8 nf (pow_ne_zero 4 nz),uc8 ng (pow_ne_zero 4 ny),udA nz,udA ny,udA nc,
  spatialDegree_algebraMap] at h₀
 clear * - first next odd cross h₀
 omega
private theorem poleDegrees {y z c:K[X]} {γ : K} {V W g f R T:E}
 {e o d fo P r Zz:ℤ} (yn:y≠0) (zn:z≠0) (cn:c≠0) (gn : γ≠0)
 (vn:V≠0) (wn:W≠0) (tn:T≠0)
 (e₁ : V=planeMap y*R+g*T) (e₂ : W=planeMap z*R+f*T)
 (ec:planeMap (C γ*c)=g*planeMap z+f*planeMap y)
 (tr:r=spatialDegree T+524288)
 (de:2*(spatialDegree V-y.natDegree+524288)=e-2*o)
 (odd:fo=d+2*(z.natDegree:ℤ)) (cross:P=d+2*(c.natDegree:ℤ))
 (lo : -spatialDegree W<=Zz) :
 let a:=1048576+2*o+d-fo-e
 let b:=1048576-2*r+2*(y.natDegree:ℤ)+d-P
 a<=2*Zz\/b<=2*Zz\/a=b:=by
 have eq:planeMap z*V+planeMap (C γ*c)*T=planeMap y*W:=by
  rw [e₁,e₂,ec]
  linear_combination (g*planeMap z*T)*CharTwo.two_eq_zero (R:=E)
 have nz:=mul_ne_zero (nz62 _ yn) wn
 rw [<- eq] at nz
 have q:=ukm nz
 rw [eq,uc8 (nz62 _ yn) wn,uc8 (nz62 _ zn) vn,
  uc8 (nz62 _ (mul_ne_zero (C_ne_zero.mpr gn) cn)) tn,spatialDegree_algebraMap,
  spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_mul (C_ne_zero.mpr gn) cn,
  natDegree_C,zero_add] at q
 clear * - tr de odd cross lo q
 omega
theorem Layers.choose {c:Tag} {flag active:Bool} {S:Finset L} {u:L->Raw} {p q:G}
 {x:Point} {paid:Prop} (l:Layers c flag active S u p q)
 (s:Sums c S u x) (f:Frame x) (caps:Caps c x) (z:c.zero=true->Zero x)
 (ch:Charges S (views u (payments p q)) x) (bounds:Bounds c flag S (views u (payments p q)) x)
 (ev : ∀ i,(u i).Evidence c) (loc : ∀ i ∈ S,Locator (views u (payments p q) i))
 (prior : ∀ i,Prior c ((u i).det-4*(u i).H) (u i).L (max 0 (-(u i).U))
  (u i).a (u i).d (u i).j (u i).i (u i).b (u i).aa (u i).P (u i).R (u i).H (u i).T (u i).v)
 (gd : ∀ i,c.zero=false->(u i).d+2*min (u i).g (u i).G ≤ (u i).P)
 (ord : ∀ i,ulN c flag active (u i).det (u i).j (u i).L (u i).a (u i).g (u i).aa
  (u i).R (u i).T (u i).v (u i).w (u i).fee)
 (rows : ∀ t,¬ Miss x t->paid) :
 Choice S u (payments p q) x paid c flag:=by
 obtain ⟨fl,pu,fi,de,to₀,evn,ti,rat,lay,sec,contract,gs⟩:=l
 have ready:Batch c flag active fl pu fi evn de to₀ ti S (views u (payments p q)) x:=by
  refine ⟨?_,s.orders _,f,ch,caps,z,bounds⟩
  intro i hi
  exact ⟨(u i).P,Raw.atGrade (u:=u i) (b:=payments p q i)
   (s.valid i hi) (ev i) (loc i hi) (prior i) (gd i) (ord i) (rat i)
   (fun h => lay h i) (sec i).1 (sec i).2 (fun hc ft => contract hc ft i) (gs i hi)⟩
 exact ready.choose rows
/-- At infinity the two fourth powers and the cross have a common maximum.
The second identity compares the two numerators after clearing denominators. -/
private theorem crossBounds {r:K[X]} {c:Tag} {v:G} {flag:Bool} {b:Inputs} {t:ℤ}
 (bn:D.gj 1≠0) (pn:A.P≠0) (vn:A.phi≠0) (wn:A.secondPhi B≠0) (tn:T≠0)
 (tr:spatialDegree R=spatialDegree T+524288)
 (de:2*distance A=spatialDegree (planeMap q*ud5 s q r)-2*spatialDegree (rationalOdd (udN D)))
 (lo : -spatialDegree (A.secondPhi B)<=(A.secondPhiPoleDegree B:ℤ)) :
 let x:=point A B b r c v flag t
 let a:=x.a+x.h+2*x.fo
 let m:=3*x.j+4*x.y
 let n:=2*x.j+2*x.P
 let i:=1048576+2*x.o+x.d-x.fo-x.e
 let j:=1048576-2*x.r+2*x.y+x.d-x.P
 ((a=m/\n<=a)\/(m=n/\a<=m)\/(a=n/\m<=a))/\(i<=2*x.Zz\/j<=2*x.Zz\/i=j):=by
 have cn:A.cross B≠0:=by
  intro h;apply pn;rw [A.cross_eq B,h,map_zero,zero_pow (by decide),mul_zero]
 have ca:=nz62 _ cn
 have cross:=congrArg spatialDegree (A.cross_eq B)
 rw [uc8 B.next_ne (pow_ne_zero _ ca),udA ca,spatialDegree_algebraMap] at cross
 have odd:=congrArg spatialDegree B.odd_eq
 have dn:=nz62 _ B.den_ne
 rw [uc8 B.next_ne (pow_ne_zero _ dn),udA dn,spatialDegree_algebraMap] at odd
 change spatialDegree A.P=spatialDegree B.next+2*((A.cross B).natDegree:ℤ) at cross
 change spatialDegree (rationalOdd A.layer.next)=spatialDegree B.next+2*(B.den.natDegree:ℤ) at odd
 constructor
 ·have fn:A.Y≠0:=(uic (c:=C A.eta) A.layer.coprime).ne_zero
  have gn:=(uic (c:=C A.eta) B.coprime).ne_zero
  have fac:udN D=A.layer.next^2*planeMap A.Y:=A.layer.factor
  have first:=congrArg spatialDegree fac
  unfold udN at first
  rw [ufz (nz62 _ (mul_ne_zero D.ucc bn)) (nz62 _ domNe),
   uc8 (pow_ne_zero 2 A.layer.next_ne) (nz62 _ fn),udA A.layer.next_ne,
   spatialDegree_algebraMap,natDegree_mul D.ucc bn,spatialDegree_algebraMap,udu,spatialDegree_algebraMap] at first
  have next:=congrArg spatialDegree B.factor
  rw [uc8 (pow_ne_zero 2 B.next_ne) (nz62 _ gn),udA B.next_ne,spatialDegree_algebraMap] at next
  apply leadingDegrees (u:=A.layer.num) (v:=B.num) (η:=C A.eta)
   (a:=((D.gj 2).natDegree:ℤ)) (h:=((D.gj 1).natDegree-2097152:ℤ))
   A.layer.den_ne B.den_ne cn fn gn _ next odd cross
  unfold NativeAlphaData.Y at first
  clear * - first;omega
 ·have ec:=congrArg planeMap (A.uAEZ B)
  rw [map_add,map_mul planeMap A.G,map_mul planeMap (A.secondG B)] at ec
  exact poleDegrees A.layer.den_ne B.den_ne cn A.gamma_ne vn wn tn
   (g:=planeMap A.G) (f:=planeMap (A.secondG B)) (R:=R) rfl rfl ec tr de odd cross lo
private theorem nativeBounds (b:Inputs) (r:K[X]) {c:Tag} {v w bonus:G} {flag:Bool}
 (m:L->ℤ) (pay second:G) (cp:Pass A r c v w)
 (bn:D.gj 1≠0) (vn:A.phi≠0) (wn:A.secondPhi B≠0) (tn:T≠0)
 (tr:spatialDegree R=spatialDegree T+524288)
 (de:2*distance A=spatialDegree (planeMap q*ud5 s q r)-2*spatialDegree (rationalOdd (udN D)))
 (lo : -spatialDegree (A.secondPhi B)<=(A.secondPhiPoleDegree B:ℤ))
 (total:A.P≠0->0<=6*(spatialDegree (udG p q r)-4*(D.n3:ℤ))-2*(1048576+
  spatialDegree (rationalOdd (udN D))-spatialDegree (planeMap q*ud5 s q r))-
  6*(A.secondPhiPoleDegree B:ℤ)+(D.gj 2).natDegree+3*spatialDegree B.next-
  (uby.denominator (D.gj 2)).natDegree+22*((D.n0+D.n1:ℕ):ℤ)+3*spatialDegree A.P) :
 let u:=raw A B r v w bonus m
 let S:=enlarged (support A B r v w bonus) pay second
 Bounds c flag S (views u (payments pay second)) (point A B b r c v flag (offCount S u)):=by
 let u:=raw A B r v w bonus m
 let S:=enlarged (support A B r v w bonus) pay second
 let x:=point A B b r c v flag (offCount S u)
 have dist:2*distance A=x.e-2*x.o:=de
 have half:(x.e-2*x.o)/2=distance A:=by clear * - dist;omega
 have odd:=congrArg spatialDegree B.odd_eq
 have dn:=nz62 _ B.den_ne
 rw [uc8 B.next_ne (pow_ne_zero _ dn),udA dn,spatialDegree_algebraMap] at odd
 have pn (h:c.zero=false):A.P≠0:=fun hp => Bool.false_ne_true (h.symm.trans (cp.same.mpr hp))
 have inf (h:c.zero=false):=crossBounds A B (c:=c) (b:=b) (v:=v) (flag:=flag) (t:=offCount S u)
  bn (pn h) vn wn tn tr de lo
 change Bounds c flag S (views u (payments pay second)) x
 refine ⟨by rw [half];exact dist,?_,?_,?_,?_,fun h => total (pn h),fun h => (inf h).1,fun h => (inf h).2⟩
 ·change (spatialDegree (rationalOdd A.layer.next)-spatialDegree B.next)/2<=
   (max B.num.natDegree B.den.natDegree:ℤ)
  clear * - odd;omega
 ·rw [half];rfl
 ·rw [half]
  change _=c.limit _ _ (height A+(A.layer.den.natDegree:ℤ)-A.layer.den.natDegree)
  rw [add_sub_cancel_right];rfl
 ·rintro rfl
  have sub0:support A B r v w bonus ⊆ S:=Finset.subset_union_left
  have sub : ∀ t ∈ supports A B r v w bonus,t ⊆ S:=
   fun _ h => (covered (l:=supports A B r v w bonus) h).trans sub0
  simp only [supports,List.forall_mem_cons] at sub
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cw,_,_⟩:=sub
  have cut:=cp.lc72
  simp only [slit72] at cut
  rw [half]
  change (∑ i ∈ S,ord i w)<=max _ (height A+(A.layer.den.natDegree:ℤ)-
   A.layer.den.natDegree+spatialDegree R-distance A)
  rw [sumField w S cw,add_sub_cancel_right]
  exact cut.trans (min_le_right _ _)
end
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60.Collect77
namespace ProximityPrize.SubmissionBinaryLower.ubQ.NativeAlphaData
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 850000
local notation "K" =>BinaryIRSProfile.Field
local notation "E" =>FractionRing K[X]
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
private theorem VWz (v:K[X]) (vn:v≠0):planeMap v≠0:=
 fun z=>vn ((IsFractionRing.injective K[X] E) (by simpa using z))
theorem uDcq (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (bn:D.gj 1≠0) (hp:A.P=0):
 ((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree-2097152:ℤ)=
  3*spatialDegree A.layer.next-2*spatialDegree B.next:=by
 obtain ⟨k,kn,_,_,_,hy,_⟩:=A.u1t B hp
 have mn:Ndom≠0:=by
  intro z;have h:=udu;rw[z,natDegree_zero] at h;omega
 have yn:planeMap A.Y≠0:=
  VWz _ (uic (c:=C A.eta) A.layer.coprime).ne_zero
 have fn:udN D=A.layer.next^2*planeMap A.Y:=A.layer.factor
 have degree:=congrArg spatialDegree fn
 unfold udN at degree
 rw[ufz (VWz _ (mul_ne_zero D.ucc bn)) (VWz _ mn),
  uc8 (pow_ne_zero 2 A.layer.next_ne) yn,udA A.layer.next_ne,
  spatialDegree_algebraMap,natDegree_mul D.ucc bn,spatialDegree_algebraMap,udu] at degree
 have snd:=B.factor
 rw[hy,map_mul,map_pow] at snd
 have sec:=congrArg spatialDegree snd
 have cn:=VWz _ (C_ne_zero.mpr kn)
 rw[uc8 (pow_ne_zero 2 B.next_ne) (mul_ne_zero (pow_ne_zero 4 cn) yn),
  uc8 (pow_ne_zero 4 cn) yn,udA B.next_ne,
  udA cn,spatialDegree_algebraMap,natDegree_C] at sec
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.NativeAlphaData
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Cp60.Collect77
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 6000000
open scoped Classical
set_option maxRecDepth 32000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "E" =>FractionRing K[X]
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
/-- Collect the native companion at a member of the family. The conclusion
uses the family budget shared by the sharp and the previously priced tickets. -/
theorem uCZy {D:ubN}
 (s:ubh D) (p0:s.P0≠0)
 (p q r:K[X]) (qn:q≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative)
 (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (On:rationalOdd (udN D)≠0)
 (R T:E) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
  (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
 (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (Φn:A.secondPhi B≠0)
 (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<529399)
 (gateI:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334037001+1053*(D.n3:ℤ))
 (tight:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0+D.n1:ℕ):ℤ)<=322017000+1145*(D.n3:ℤ))
 (b:P6NewSharp77.Inputs) {z₀ : K} (hz:z₀ ∈ b.S)
 (d:ucb.NativeAt b.f z₀ (b.P z₀) (b.Az z₀)) (same:d.D=D)
 (stable:(uby.denominator (D.gj 2)).natDegree=b.d.natDegree)
 (caught:uiU.Caught BinaryIRSProfile.domain b.f.F b.hE z₀)
 (prices:Cp60.Collect77.AllPrices b):b.Paid:=by
 have cap (i:I):D.k i<=3:=by rw [<- same,d.orders];exact b.kcap i
 have primitive (i:I):D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0:=by
  rw [<- same];exact d.primitiveFibre i
 have counts:=ucg.ueQ d b.kcap
 have weight:D.W_F=b.f.WF:=same ▸ d.weight
 have cn0:D.n0=ucg.count b.f.k 0:=same ▸ counts.1
 have cn1:D.n1=ucg.count b.f.k 1:=same ▸ counts.2.1
 have cn3:D.n3=ucg.count b.f.k 3:=same ▸ counts.2.2.2
 have exc:ucu.nativeExceptional D=ucu.exceptionalCount b.f:=by
  rw [<- same,<- ucu.uss d]
 have thinCap:(ucb.udc b.f).card<=ucu.nativeExceptional D:=by
  rw [exc,<- uu8.ud4];exact Finset.card_le_card (uu8.uoc _)
 have charge:(ucu.nativeExceptional D:ℤ)+3*D.n3<=285962:=by
  rw [exc,<- uu8.ud4,cn3]
  have h:=b.window.charge
  change (uu8.excTwo b.f).card+3*ucg.count b.f.k 3<285963 at h
  clear * - h;omega
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let a:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let Kd:=udG p q r
 let k:=spatialDegree Kd
 let E₀:=planeMap q*ud5 s q r
 let e:=spatialDegree E₀
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 let φ:=spatialDegree (rationalOdd (udN D))
 let ρ:=spatialDegree R
 let d₁:=spatialDegree A.layer.next
 let dy:ℤ:=A.layer.den.natDegree
 let dz:ℤ:=max B.num.natDegree B.den.natDegree
 let d₂:=spatialDegree B.next
 let dp:=spatialDegree A.P
 let fo:=spatialDegree (rationalOdd A.layer.next)
 let pole:ℤ:=A.secondPhiPoleDegree B
 let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
 have bn:D.gj 1≠0:=fun z=>p0 (uAVd s z)
 have w0:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  change 5242875<=D.W_F+1 at h
  omega
 have w:(wY:ℤ)=1048575:=by decide
 have qdeg:=utm bn q qn q2 width On
 have uN:=ukT s p0 q r q2 r2
 have kN:Kd≠0:=ukF s p q r p2 q2 r2
 have EN:E₀≠0:=mul_ne_zero (nz _ qn) uN
 have phiCap:2*φ+ε+3<=2*t:=by
  have u:=u2V s 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold t
  clear * - u qdeg w;omega
 have kcap:k+ε+5<=2*t:=by
  have h:=u4z s kN p2 q2 r2
  change k+ε+5<=2*((D.W_F:ℤ)+1-5242875) at h
  unfold t
  clear * - h;omega
 have fdeg:φ=d₁+2*dy:=by
  have eq:=congrArg spatialDegree A.layer.odd_eq
  have dn:=nz _ A.layer.den_ne
  rw[uc8 A.layer.next_ne (pow_ne_zero _ dn),udA dn,spatialDegree_algebraMap] at eq
  exact eq
 have aCap:a<=t:=by
  have e:=D.uh3 2
  change (D.gj 2).natDegree<=D.W_F+1-5242875 at e
  unfold a t
  clear * - e w0;omega
 have hCap:h+2<=t:=by
  have e:=D.uh3 1
  change (D.gj 1).natDegree<=D.W_F+1-3145725 at e
  unfold h t
  clear * - e w0;omega
 have ⟨Rn,Rlo⟩:=uAii s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
 have Rlo':524288+4*(D.n3:ℤ)<=ρ+k+3*l:=Rlo
 have poleLower: -spatialDegree (A.secondPhi B)<=pole:=by
  let Φ:=extend (algebraMap K (AlgebraicClosure K)) (A.secondPhi B)
  rw[<-uec (algebraMap K (AlgebraicClosure K)) _ Φn]
  change -(((ratModel Φ).num.natDegree:ℤ)-(ratModel Φ).denom.natDegree)<=
   ((ratModel Φ).denom.natDegree:ℤ)
  have n0:0<=((ratModel Φ).num.natDegree:ℤ):=by positivity
  clear * - n0;omega
 have poleBudget:2097152-NativeAlphaData.bound4 D s-4*dz<=4*pole:=by
  have h:=A.uDKh B Tn Φn norm
  change 2097152-NativeAlphaData.bound4 D s-4*dz<=-4*spatialDegree (A.secondPhi B) at h
  clear * - h poleLower;omega
 have wjj:4*dz+2*d₂<=d₁:=A.uDKe B
 have loss:(1048576+φ)-e=-spatialDegree (ud5 s q r):=by
  unfold e E₀
  rw[uc8 (nz _ qn) uN,spatialDegree_algebraMap,qdeg]
  ring
 have polar:(e<=k\/e<=2*a+4*ρ)/\(2*a+4*ρ<=k\/2*a+4*ρ<=e)/\(k<=e\/k<=2*a+4*ρ):=by
  let b:=planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4
  have cn':=nz _ (C_ne_zero.mpr ue4.2.1)
  have an:=nz _ D.ucc
  have rel:E₀=Kd+b:=utn s p q r p2 q2 r2 R T norm
  have bdeg:spatialDegree b=2*a+4*ρ:=by
   unfold b
   rw[uc8 (mul_ne_zero cn' (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
    uc8 cn' (pow_ne_zero _ an),udA an,udA Rn,
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
   push_cast
   simp only[a,ρ,zero_add]
  have hd:=ukm (rel ▸ EN)
  rw[<-rel,bdeg] at hd
  have bn':b≠0:=mul_ne_zero (mul_ne_zero cn' (pow_ne_zero 2 an)) (pow_ne_zero 4 Rn)
  have rev:b=E₀+Kd:=by
   rw[rel,add_comm Kd b,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have hr:=ukm (rev ▸ bn')
  rw[<-rev,bdeg] at hr
  have back:Kd=E₀+b:=by rw [rel,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have hk:=ukm (back ▸ kN)
  rw [<- back,bdeg] at hk
  exact ⟨le_max_iff.mp hd,(le_max_iff.mp hr).symm,le_max_iff.mp hk⟩
 have comp:=uAGp s q r qn uN qdeg (uAGm s r r2)
 have zCap:z<=a:=by
  obtain ⟨g,gn,_,fact⟩:=udk.u6m (D.gj 2) D.ucc
  have hdn:uby.denominator (D.gj 2)≠0:=
   fun h=>D.ucc (by simpa [h] using fact.symm)
  have hd:=congrArg Polynomial.natDegree fact
  rw[Polynomial.natDegree_mul gn hdn] at hd
  unfold z
  unfold a
  omega
 have qcap:2*φ+1<=a+h:=by
  have dep:(D.gj 2*D.gj 1).derivative≠0:=by rw[<-q2];exact pow_ne_zero _ qn
  have deg:=natDegree_derivative_lt (fun z=>dep (derivative_of_natDegree_zero z))
  rw[<-q2,natDegree_pow,natDegree_mul D.ucc bn] at deg
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold a h
  clear * - qdeg deg;omega
 have od:=congrArg spatialDegree B.odd_eq
 have dn:=nz _ B.den_ne
 rw[uc8 B.next_ne (pow_ne_zero _ dn),udA dn,spatialDegree_algebraMap] at od
 change fo=d₂+2*(B.den.natDegree:ℤ) at od
 have den:d₂<=fo:=by clear * - od;omega
 have large:NativeAlphaData.bound4 D s-2097152<4*ρ:=by
  change max (t-a-4) (max (4*ε-4) (h-a+2*ε-2))-2097152<4*ρ
  have an:0<=a:=by unfold a;positivity
  have ln:0<=l:=by unfold l;positivity
  have en:0<=ε:=le_max_left _ _
  have v0:0<=(D.n3:ℤ):=by positivity
  change 1000*t+1360*l<334037001+1053*(D.n3:ℤ) at gateI
  have t0:0<=t:=by unfold t;clear*-w0;omega
  exact bigBound t a h ε D.n3 k ρ l kcap Rlo' gateI an ln en v0 hCap t0
 obtain ⟨ts,ru⟩:=A.uBgi B Rn Tn Φn norm large
 have tr:=Cp60.FOq A Rn Tn norm large ts
 obtain ⟨c,V,W,cp⟩:=Cp60.native A p0 qn r p2 q2 r2 Rn Tn norm tr bn width
 have total:=ucs.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive c.route V (cp.old B)
 obtain ⟨flag,active,bonus,non,bd,ul⟩:=cp.bonus
 let L₀:=AlgebraicClosure K
 have cells (i:L₀) : ∃ m:ℤ,
  (raw A B r V W bonus (fun _ => m) i).Valid c/\
  (raw A B r V W bonus (fun _ => m) i).Evidence c/\
  ord i (extend (algebraMap K L₀) (planeMap q))=
   (raw A B r V W bonus (fun _ => m) i).j+2*(raw A B r V W bonus (fun _ => m) i).g:=by
  obtain ⟨e,m,π,h,small,pair,pol,tri,joint,cell⟩:=Cp60.VgJ A B p0 bn qn r p2 q2 r2 Rn Tn Φn
   norm (A.uln B bn width).1 (A.uABu bn width).1 cap primitive i cp
  subst e
  have pn (hc:c.zero=false):A.P≠0:=fun hp => Bool.false_ne_true (hc.symm.trans (cp.same.mpr hp))
  refine ⟨m,?_,?_,?_⟩
  ·simp only [raw,Raw.Valid]
   exact ⟨ord i (extend (algebraMap K L₀) A.Q),ord i (extend (algebraMap K L₀) (planeMap q)),π,cell⟩
  ·simp only [raw]
   constructor <;> dsimp only
   ·exact pol
   ·exact ⟨tri.1,tri.2.1,fun hc => tri.2.2 (pn hc)⟩
   ·exact fun hc => joint (pn hc)
   ·exact small
   ·exact pair
  ·simp only [raw]
   exact cell.data.wronskian
 choose m valid ev wr using cells
 let u:=raw A B r V W bonus m
 obtain ⟨flat,pure,fine,deeper,top,pay,_,bound,atPay,layer⟩:=Cp60.uDIH A cp Rn Tn norm
 obtain ⟨even,tier,second,_,cost,contact,atSec⟩:=Cp60.uDKa A B (A.uln B bn width).1
 let S:=enlarged (Cp60.Collect77.support A B r V W bonus) pay second
 let x:=point A B b r c V flag (offCount S u)
 have sums:Sums c S u x:=sumNative A B b r m cp bd cap bn kN uN Rn Tn tr loss od valid _ S Finset.subset_union_left
 have ch:Charges S (views u (payments pay second)) x:=by
  apply sumCharges sums
  ·change 4*(spatialDegree pay+spatialDegree R)<=NativeAlphaData.bound4 D s
   clear * - tr bound;omega
  ·change spatialDegree second<=dz+(fo-d₂)/2
   change spatialDegree second<=dz+B.den.natDegree at cost
   clear * - od cost;omega
 have roots : ∀ extra:L₀->Extra,Roots S (views u extra) x:=
  nativeRoots A B b d same hz caught r m bn qn p2 kN valid wr S
 have pre (i:L₀):Cp60.Prior c ((u i).det-4*(u i).H) (u i).L (max 0 (-(u i).U))
  (u i).a (u i).d (u i).j (u i).i (u i).b (u i).aa (u i).P (u i).R (u i).H (u i).T (u i).v:=by
  dsimp only [u,raw]
  exact Cp60.prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive i cp
 have layers:Layers c flag active S u pay second:=by
  refine ⟨flat,pure,fine,deeper,top,even,tier,atPay,layer,atSec,?_,?_⟩
  ·intro tg ft i
   let j₀:=algebraMap K L₀
   have eqΦ : extend j₀ (A.secondPhi B)=
    extend j₀ (planeMap B.den)*extend j₀ R+extend j₀ (planeMap (A.secondG B))*extend j₀ T:=by
    simp only [NativeAlphaData.secondPhi,map_add,map_mul]
   have nzΦ:=(_root_.map_ne_zero (extend j₀)).mpr Φn
   rw [eqΦ] at nzΦ
   dsimp only [u,raw]
   rw [eqΦ]
   exact Cp60.uCHX (pay:=pay) ((_root_.map_ne_zero (extend j₀)).mpr Rn)
    ((_root_.map_ne_zero (extend j₀)).mpr Tn) nzΦ contact
    (fun y => by have h:=(atPay y).2 tg;rw [ft] at h;exact h) i
  ·intro i _
   have li:Locator ((u i).view (payments pay second i)):=
    (gridOrders b d same bn i ((u i).view (payments pay second i))
     (by simp only [u,raw,Raw.view]) (by simp only [u,raw,Raw.view])
     (by simp only [u,raw,Raw.view]) (by simp only [u,raw,Raw.view])
     (by simp only [u,raw,Raw.view]) (by simp only [u,raw,Raw.view])).1
   refine Raw.localGrades (u:=u i) (b:=payments pay second i) (flag:=flag) (active:=active)
    (flat:=flat) (pure:=pure) (fine:=fine) (even:=even) (deeper:=deeper) (top:=top) (tier:=tier)
    (valid i) (ev i) li
    (pre i) ?_
    (ul i) (atPay i) (fun h => layer h i) (atSec i).1 (atSec i).2
   exact fun n => Cp60.FeO A B i (fun hp => Bool.false_ne_true (n.symm.trans (cp.same.mpr hp)))
 have split:=poleSplit _ _ _ _ _ _ _ _ od poleLower (A.uDdZ B Rn Tn Φn norm large)
 have wt:t+5242874<=5669630:=by
  have wh:=b.window.weightCap
  unfold t;clear * - weight wh;omega
 have dist:2*e<=NativeAlphaData.bound4 D s+4*φ\/e<=2*(φ+ρ+Cp60.height A):=
  distanceBound (γ:=A.gamma) (n:=A.layer.num) A.layer.den_ne Tn
   (A.phi_ne r p0 p2 q2 r2 norm) rfl (A.u2l Tn norm).2 tr
   (Cp60.uBly A p0 qn r p2 q2 r2 norm φ fdeg qdeg)
 have finite:1048576+φ-e+2*pole+d₁-2*d₂<=3*k+10*l-12*(D.n3:ℤ)+a-z:=by
  rw [loss]
  exact (uCZg A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive).2.1
 have frame:Frame x:=by
  refine ⟨Int.natCast_nonneg _,Int.natCast_nonneg _,Int.natCast_nonneg _,Int.natCast_nonneg _,
   Int.natCast_nonneg _,Nat.cast_add _ _,wt,charge,tight,
   ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr thinCap⟩,zCap,qcap,Int.natCast_nonneg _,aCap,
   hCap,le_max_left _ _,kcap,phiCap,fdeg,poleBudget,wjj,comp,polar.1,polar.2.1,polar.2.2,
   rfl,A.uBFg bn qn Rn p2 q2 width,Rlo',den,ru,Cp60.uCNg A bn,split,cp.vc,?_,finite⟩
  change 2*e<=NativeAlphaData.bound4 D s+4*φ\/e<=2*(φ+ρ+(Cp60.height A+dy-dy))
  rw [add_sub_cancel_right]
  exact dist
 have caps:Caps c x:=by
  refine ⟨u5M _ A.nextOdd_ne,?_,?_,?_,?_⟩
  ·change c.route.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)
    (Cp60.height A) (spatialDegree R)=
    c.route.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*(spatialDegree R-524288))
     (Cp60.height A+dy-dy) (spatialDegree R)
   rw [add_sub_cancel_right,show spatialDegree R-524288=spatialDegree T by clear * - tr;omega]
  ·intro h
   have hpb:=cp.pb h
   change 2*spatialDegree V<=4*spatialDegree T+max (k-2*(d₁+2*dy)-2*ρ) (2*Cp60.height A) at hpb
   change 2*spatialDegree V<=4*(ρ-524288)+max (k-2*φ-2*ρ) (2*(Cp60.height A+dy-dy))
   rw [<- fdeg] at hpb
   rw [add_sub_cancel_right,show ρ-524288=spatialDegree T by unfold ρ;clear * - tr;omega]
   exact hpb
  ·change c≠.ea->c.limit (NativeAlphaData.bound4 D s) (Cp60.distance A) (Cp60.height A)=
    if c=.eight then Cp60.height A+dy-dy+7 else 0
   rw [add_sub_cancel_right]
   cases c <;> simp [Cp60.Tag.limit]
  ·change c=.eight->Cp60.cap63 c flag (NativeAlphaData.bound4 D s) (Cp60.distance A)=0
   rintro rfl;rfl
 have zero (h:c.zero=true):Cp60.Collect77.Zero x:=by
  have Pzero:=cp.same.mp h
  have inf:=A.uDKg B Pzero Φn bn qn r p2 q2 r2 width norm
  change -2*spatialDegree (A.secondPhi B)=2*(524288+d₁+dy)-e at inf
  refine ⟨?_,A.uDcq B bn Pzero,(A.uAld B Pzero Φn).2.2.2,?_,(total.2 Pzero).2.1⟩
  ·change Cp60.height A+dy=dz
   rw [Cp60.uAzp B Pzero]
   exact sub_add_cancel _ _
  change 2*(524288+d₁+dy)-e<=2*pole
  clear * - inf poleLower;omega
 have cross (h:c.zero=false):Cross x:=by
  have Pn:A.P≠0:=fun hp => Bool.false_ne_true (h.symm.trans (cp.same.mpr hp))
  have deg:2*dp+d₁+1<=a+((D.gj 1).natDegree-2097152:ℤ):=by
   have hh:=A.uAeb bn Pn
   unfold a dp d₁
   clear * - hh;omega
  obtain ⟨_,_,_,small⟩:=u9S.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive Pn
  refine ⟨deg,A.uAec bn qn Pn Rn p2 q2 width On,?_,?_⟩
  ·change 0<=6*(k-4*(D.n3:ℤ))-4*(1048576+φ-e)-2*pole+a+11*d₂-4*d₁-z+28*l-6*D.n1+3*dp
   rw [loss];exact total.1 Pn
  ·change 0<=4*(k-4*(D.n3:ℤ))-(1048576+φ-e)-4*pole+a+3*d₂-d₁-z+14*l+dp
   rw [loss];exact small
 have eq:b.counts=P6NewSharp77.wallCounts x:=by
  simp only [P6NewSharp77.Inputs.counts,P6NewSharp77.wallCounts,x,point,weight,
   cn0,cn1,cn3,stable,exc]
 have rel (i:L₀) (e:Extra):Relations c ((u i).view e):=
  Raw.relations (valid i) (ev i)
   (atSec i).1.1 e
 have prev (i:L₀) (_:i ∈ S) (e:Extra):Previous c ((u i).view e):=
  Raw.previous (valid i) e (rel i e) (pre i)
 have graded:=layers.scored valid
 have extra:A.P≠0->0<=6*(k-4*(D.n3:ℤ))-2*(1048576+φ-e)-6*pole+a+3*d₂-z+22*l+3*dp:=by
  intro pn
  rw [loss]
  obtain ⟨_,_,h,_⟩:=u9S.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive pn
  exact h
 have bounds:Bounds c flag S (views u (payments pay second)) x:=
  nativeBounds A B b r (bonus:=bonus) (flag:=flag) m pay second cp bn
   (A.phi_ne r p0 p2 q2 r2 norm) Φn Tn tr
   (Cp60.uBly A p0 qn r p2 q2 r2 norm φ fdeg qdeg) poleLower extra
 have choice:=layers.choose sums frame caps zero ch bounds ev (roots _).loc pre
  (fun i n => Cp60.FeO A B i (fun hp => Bool.false_ne_true (n.symm.trans (cp.same.mpr hp))))
  ul (prices.atPoint eq)
 exact supply sums frame caps zero cross roots prev ch
  (selectBranch (flag:=flag) (active:=active) sums ul
   (completeSelection sums caps frame zero graded choice))
  (fun no => ⟨P6NewSharp77.newsharp_c2425ea71b.of_unpaid b eq no,
   P6NewSharp77.newsharp_348f13585f.of_unpaid b eq no⟩)
end
end
end ProximityPrize.SubmissionBinaryLower.ubQ
