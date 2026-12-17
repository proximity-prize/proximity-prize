import ProximityPrize.SubmissionBinaryLower.Sphere51Local
import ProximityPrize.SubmissionBinaryLower.PriceFacts50
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 5100

variable {K r w e v i a H G c L xT u ρ : ℤ}

theorem poleFacts51 (p:Point6435 K r w e v i a H G c L xT) (d:Reserve51 K r w a v i u ρ) :
    0≤u ∧ u≤1 ∧ u+v≤1 ∧ 3*u≤a ∧ u≤K+i ∧ 2*u≤r+i ∧
    v+3*u≤a ∧ e+u≤r+i := by
  obtain ⟨_,_,_,_,he,hi,hv,hr,ha,hK,_,hv1,_,hp⟩:=p
  have va:v≤a:=by
    by_cases h:v=1
    · have:=hv1 h;omega
    omega
  rcases d.pole with h|h <;> omega

theorem poleZero51 (p:Point6435 K r w e v i a H 0 c L xT) (d:Reserve51 K r w a v i u ρ)
    (src:i=1 → e=0) (hv3:v=1 → e=0 ∧ 2≤r ∧ w≤0 ∧ (w<0 → 1-w≤ K)) :
    e+i≤1 ∧ e+2*u+2*v≤r := by
  obtain ⟨_,_,_,_,he,hi,hv,hr,_,_,_,_,_,hp⟩:=p
  have ui:e+i≤1:=by
    by_cases h:i=1
    · have:=src h;omega
    omega
  by_cases h:v=1
  · have:=hv3 h
    rcases d.pole with h|h <;> omega
  rcases d.pole with q|q <;> omega

theorem polePositive51 (d:Reserve51 K r w a v i u ρ) (hr:2≤r):
    5*(8*K-4*w-34-31*i)-40*r+66≤3*ρ := by
  by_cases h:0<8*K-4*w-34-31*i
  · exact d.large h
  have:=d.pos
  omega

theorem poleHeight51 (p:Point6435 K r w e v i a H 0 c L xT) (d:Reserve51 K r w a v i u ρ)
    (hw:w≤r+i) (tq:4*(K-r+w)=H) (high:64≤H) :
    10*H-60*w-104-155*i≤3*ρ := by
  have:=p.hv
  by_cases h:0<8*K-4*w-34-31*i
  · have:=d.large h;omega
  have:=d.pos
  omega

theorem poleLow51 (p:Point6435 K r w e v i a H 0 c L xT) (d:Reserve51 K r w a v i u ρ)
    (hw:w≤r+i) (vrw:e+2*v-i≤r-w) (ui:e+i≤1) (tq:4*(K-r+w)=H) (hh:H=32) :
    72-72*i≤ρ+20*w ∧ 72-72*i+20*e≤ρ+20*r := by
  have:=p.hv
  have:=p.hi
  have:=p.he
  have:=p.hr
  have:=d.pos
  by_cases h:0<8*K-4*w-34-31*i
  · have:=d.large h;omega
  omega

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
