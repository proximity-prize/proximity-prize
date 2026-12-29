import ProximityPrize.SubmissionBinaryLower.P6Site74Core
import ProximityPrize.SubmissionBinaryLower.P6Site74Q1
import ProximityPrize.SubmissionBinaryLower.P6Site74Q2
import ProximityPrize.SubmissionBinaryLower.P6Site74Q3
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60.Wall77
set_option maxHeartbeats 2400000
/-- Additional locator, flag and grade rows to supply with the native ha cell.
The doubled determinant is 2K, while the point grades use 2K - 4H. -/
structure HaExtras (s : Site) : Prop where
 h2:(s.E>=0)
 h3:(((s.i+s.H)+s.E)<=s.e)
 h4:(s.e<=1)
 h54:((s.H=1)->((s.a=1)/\(s.h>=2)))
 h20:((s.E=1)->(s.a>=1))
 h55:(((s.e=1)/\(s.i=0)/\(s.H=0)/\(s.E=0))->(s.a=0))
 h21:(((s.e=(s.yVal-(4*s.aa)))/\(s.e<=(4*(s.g-s.aa))))\/(((s.yVal-(4*s.aa))=(4*(s.g-s.aa)))/\((s.yVal-(4*s.aa))<=s.e))\/((s.e=(4*(s.g-s.aa)))/\(s.e<=(s.yVal-(4*s.aa)))))
 h58:(s.S=(if ((-s.U)<=0) then 0 else (-s.U):ℤ))
 h61:((-s.i)<=(s.d+2*s.bb))
 h62:((s.m > 0)->((min (if (((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1)<=0) then 0 else ((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1):ℤ) ((s.e+s.j)+2*s.aa))<=((((((2*(s.d+2*s.G))+2*s.aa)+s.a)+s.e)-s.i)-s.m)))
 h27:(2*s.ly=((((s.j+2*s.g)-s.L)-(2*s.a))-(4*s.R)))
 h34:(((((((((15*(2*s.K-(4*s.H)))-(20*s.S))+3*s.a)+6*s.d)+2*s.j)-(s.a%2))+50*s.i)-(2*s.b))>=0)
 h37:(((((s.g-s.aa)-((((s.j+s.g)+s.aa)-s.a)-s.R))+((s.K-s.a)-(2*s.R)))-(2*((((s.K-s.a)-(2*s.R))/2)%2)))<=s.v)
 h71:(((((s.g-s.aa)-((((s.j+s.g)+s.aa)-s.a)-s.R))+s.ly)-(2*((s.ly/2)%2)))<=s.v)
 h38:(((s.g-s.aa)-(2*((((((s.j+s.g)+s.aa)-s.a)-s.R)/2)%2)))<=s.v)
 h39:(((((((((((((((21*(2*s.K-(4*s.H)))-(13*s.L))-(6*s.S))+11*s.a)+24*s.d)-(13*s.j))-(7*(s.a%2)))+70*s.i)+36*s.aa)-(2*s.R))+4*s.H)+2*s.T)+18*s.v)+4*s.w)>=0)
 h40:((((((((((((((46*(2*s.K-(4*s.H)))-(28*s.L))-(20*s.S))+20*s.a)+40*s.d)-(20*s.j))-(8*(s.a%2)))+148*s.i)+74*s.aa)-(8*s.R))+16*s.H)+37*s.v)+16*s.w)>=0)
 h41:((((((((((2*s.K-(4*s.H))-s.L)+s.a)+2*s.d)-s.j)-(s.a%2))+4*s.i)+4*s.aa)+2*s.v)>=0)
 h42:(((((((((2*(2*s.K-(4*s.H)))-(1*s.L))+(1*(s.a%2)))+8*s.i)-(1*s.b))+4*s.aa)+1*s.T)+2*s.v)>=0)
 h43:(((((((((3*(2*s.K-(4*s.H)))-(1*s.L))-(3*s.S))+1*s.a)+2*s.d)+10*s.i)+4*s.aa)+2*s.v)>=0)
 h72:(((((((((1*(2*s.K-(4*s.H)))-(1*s.L))+1*s.a)+6*s.d)-(2*s.j))+7*s.i)+2*s.aa)+1*s.v)>=0)
 h73:(((((((((3*(2*s.K-(4*s.H)))-(5*s.S))+1*s.a)+3*s.d)+1*s.j)+12*s.i)+2*s.aa)+1*s.v)>=0)
 h44:((((((((((((((3*(2*s.K-(4*s.H)))-(5*s.S))+3*s.a)+6*s.d)-(1*s.j))-(4*(s.a%2)))+15*s.i)-(3*s.b))+5*s.aa)-(1*s.R))+7*s.H)+2*s.v)+2*s.w)>=0)
 h45:((((((((((0+(2*(2*s.K-(4*s.H))))+((-1)*s.L))+((-1)*s.S))+(1*(s.a%2)))+7*s.i)+((-2)*s.b))+((-1)*s.R))+2*s.H)+2*s.w)>=0)
 h46:((((((((((25*(2*s.K-(4*s.H)))-(50*s.S))+23*s.a)+42*s.d)+4*s.j)-(23*(s.a%2)))+100*s.i)+74*s.aa)+37*s.v)>=0)
 h74:(((((((((((((10*(2*s.K-(4*s.H)))-(2*s.L))-(10*s.S))+3*s.a)+6*s.d)-(2*s.j))-(s.a%2))+34*s.i)-(2*s.b))+4*s.bb)+2*s.v)+s.H)>=0)
 h75:((((((((((((10*(2*s.K-(4*s.H)))-(7*s.L))-s.S)+4*s.a)+9*s.d)-(7*s.j))-(2*(s.a%2)))+39*s.i)-(6*s.b))+10*s.bb)+5*s.v)>=0)
 h76:(((((((((((3*(2*s.K-(4*s.H)))-s.L)-(3*s.S))+2*s.a)+2*s.d)-(3*(s.a%2)))+13*s.i)-s.b)+6*s.bb)+3*s.v)>=0)
 h77:((((((((((13*(2*s.K-(4*s.H)))-(20*s.S))+6*s.a)+12*s.d)-(4*(s.a%2)))+52*s.i)-(8*s.b))+16*s.bb)+8*s.v)>=0)
theorem haOfCell {s:Site} {p:ℤ}
 (c:Cell .ha s.j s.g s.a s.h s.yVal s.m (2*s.K-4*s.H) (s.d+2*s.G)
  s.L s.R s.T (s.j+2*s.g) s.G s.f s.d s.S
  (max (s.a+3*s.i) (max (4*s.m+4*s.i-s.e) (2*s.m+s.a+2*s.i-s.h)))
  s.bb s.i s.e s.b s.H s.aa p s.v s.w)
 (t:HaExtras s):Q03.Facts s:=by
 have d:=c.data
 have ze:=c.ze rfl
 obtain ⟨x,y,u,z,ex,ey,eu,ez,tr,ts,q⟩:=c.raw.atPlace
 have ax:x=s.K-s.a-2*s.R:=by omega
 have ay:y=s.ly:=by have:=t.h27;omega
 subst x;subst y;subst u;subst z
 have old:=q.old rfl
 have alt:=q.new
 change Half _ _ _ _ _ _/\MixOrd _ _ _ _ _ _ _/\_ at alt
 have mix:=alt.2.1
 exact ⟨by have:=d.site;omega,
  c.bs.1,
  c.bs.2,
  c.h0,
  t.h2,
  t.h3,
  t.h4,
  d.leading,
  d.middle,
  c.g0,
  c.g1,
  c.yr,
  d.denominator,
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
  by rw [<- ze.1,<- ze.2.2.2.2.2];exact c.red,
  c.node,
  t.h54,
  t.h20,
  t.h55,
  t.h21,
  by rw [<- ze.1,<- ze.2.1,<- ze.2.2.2.2.2];exact t.h21,
  d.determinant,
  by have:=d.fourth;omega,
  t.h58,
  by simpa only [sub_eq_add_neg,neg_add] using d.second_companion,
  by have:=d.leading_odd;split_ifs <;> omega,
  by have:=c.sharp;split_ifs <;> omega,
  c.sharper,
  fun h => c.boost h.1 h.2,
  c.tp,
  t.h61,
  t.h62,
  t.h27,
  by unfold Tri at tr;omega,
  by unfold Tri at ts;omega,
  ze.1,
  ze.2.1,
  ze.2.2.1,
  ze.2.2.2.2.1,
  ze.2.2.2.2.2,
  t.h34,
  old.2.1,
  alt.1.a,
  old.2.2.2,
  alt.1.c,
  alt.1.d,
  alt.1.e,
  alt.1.f,
  ⟨mix.u₀,mix.x₀,mix.y₀,mix.u₁,mix.g₀⟩,
  alt.2.2,
  t.h37,
  t.h71,
  t.h38,
  t.h39,
  t.h40,
  t.h41,
  t.h42,
  t.h43,
  t.h72,
  t.h73,
  t.h44,
  t.h45,
  t.h46,
  t.h74,
  t.h75,
  t.h76,
  t.h77⟩
theorem haFirst {s:Site} (h:Q03.Facts s):Q02.Facts s:=
 ⟨h.h0,
  h.h1,
  h.h2,
  h.h3,
  h.h4,
  h.h5,
  h.h6,
  h.h7,
  h.h8,
  h.h9,
  h.h10,
  h.h11,
  h.h12,
  h.h13,
  h.h14,
  h.h15,
  h.h16,
  h.h17,
  h.h18,
  h.h19,
  h.h20,
  h.h21,
  h.h22,
  h.h23,
  h.h24,
  h.h25,
  h.h26,
  h.h27,
  h.h28,
  h.h29,
  h.h30,
  h.h31,
  h.h32,
  h.h33,
  h.h34,
  h.h35,
  h.h36,
  h.h37,
  h.h38,
  h.h39,
  h.h40,
  h.h41,
  h.h42,
  h.h43,
  h.h44,
  h.h45,
  h.h46⟩
theorem haCounts {s:Site} (h:Q03.Facts s) :
 s.a+s.h=4*s.d+3*s.yVal/\
 s.E=(if s.E=1/\(s.a ≠ 1\/s.h ≠ 0) then 1 else 0:ℤ)/\
 3*(s.a%2)<=s.a+2*(s.i+s.H+s.E+(if s.e=0/\s.a=1/\s.h > 0 then 1 else 0:ℤ)):=by
 have r:=h.h11
 have t:=h.h12
 have g:=h.h31
 have y0:=h.h9
 have y1:=h.h10
 exact ⟨by omega,zeroCounts77 (by omega) h.h5 h.h6 h.h47 h.h1 h.h2 h.h3 h.h4 h.h55⟩
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60.Wall77
