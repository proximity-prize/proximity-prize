import ProximityPrize.SubmissionBinaryLower.P6Bill74x0
import ProximityPrize.SubmissionBinaryLower.P6Bill74x1
import ProximityPrize.SubmissionBinaryLower.P6Bill74x2
import ProximityPrize.SubmissionBinaryLower.P6Bill74x3
import ProximityPrize.SubmissionBinaryLower.P6Bill74x4
import ProximityPrize.SubmissionBinaryLower.P6Bill74x5
import ProximityPrize.SubmissionBinaryLower.P6Bill74x6
import ProximityPrize.SubmissionBinaryLower.P6Bill74x7
import ProximityPrize.SubmissionBinaryLower.P6Bill74x8
import ProximityPrize.SubmissionBinaryLower.P6Bill74x9
import ProximityPrize.SubmissionBinaryLower.P6Bill74x10
import ProximityPrize.SubmissionBinaryLower.P6Bill74x11
import ProximityPrize.SubmissionBinaryLower.P6Bill74x12
import ProximityPrize.SubmissionBinaryLower.P6Bill74x13
import ProximityPrize.SubmissionBinaryLower.P6Bill74x14
import ProximityPrize.SubmissionBinaryLower.P6Bill74x15
import ProximityPrize.SubmissionBinaryLower.P6Bill74x16
import ProximityPrize.SubmissionBinaryLower.P6Bill74x17
import ProximityPrize.SubmissionBinaryLower.P6Bill74x18
import ProximityPrize.SubmissionBinaryLower.P6Bill74x19
import ProximityPrize.SubmissionBinaryLower.P6Bill74x20
import ProximityPrize.SubmissionBinaryLower.P6Bill74x21
import ProximityPrize.SubmissionBinaryLower.P6Bill74x22
import ProximityPrize.SubmissionBinaryLower.P6Bill74x23
import ProximityPrize.SubmissionBinaryLower.P6Bill74x24
import ProximityPrize.SubmissionBinaryLower.P6Bill74x25
import ProximityPrize.SubmissionBinaryLower.P6Bill74x26
import ProximityPrize.SubmissionBinaryLower.P6Bill74x27
import ProximityPrize.SubmissionBinaryLower.P6Bill74x28
import ProximityPrize.SubmissionBinaryLower.P6Bill74x29
import ProximityPrize.SubmissionBinaryLower.P6Bill74x30
import ProximityPrize.SubmissionBinaryLower.P6Bill74x31
import ProximityPrize.SubmissionBinaryLower.P6Site74
import ProximityPrize.SubmissionBinaryLower.P6Global74
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.CompanionHaX68
import ProximityPrize.SubmissionBinaryLower.CompanionCharge69
import ProximityPrize.SubmissionBinaryLower.CompanionCharge67
import ProximityPrize.SubmissionBinaryLower.CompanionFourM68
import ProximityPrize.SubmissionBinaryLower.CompanionEight68
import ProximityPrize.SubmissionBinaryLower.CompanionQa65
import ProximityPrize.SubmissionBinaryLower.CompanionEb65
import ProximityPrize.SubmissionBinaryLower.CompanionFourU63
import ProximityPrize.SubmissionBinaryLower.CompanionNqRoot68
import ProximityPrize.SubmissionBinaryLower.CompanionNqFourthFlat68
import ProximityPrize.SubmissionBinaryLower.CompanionNqFourthRoot68
import ProximityPrize.SubmissionBinaryLower.CompanionNrFlat68
import ProximityPrize.SubmissionBinaryLower.CompanionEa64
import ProximityPrize.SubmissionBinaryLower.CompanionNr66
import ProximityPrize.SubmissionBinaryLower.CompanionNq66
import ProximityPrize.SubmissionBinaryLower.CompanionFourM65
import ProximityPrize.SubmissionBinaryLower.CompanionEightF64
import ProximityPrize.SubmissionBinaryLower.CompanionNrRoot67
import ProximityPrize.SubmissionBinaryLower.CompanionQb63
import ProximityPrize.SubmissionBinaryLower.CompanionNrStep6473
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
def eighthParity76 (k l s a d j z p b R v:ℤ):Prop:=
 0≤16*k-2*l-16*s+6*a+4*d-2*j-10*z+60*p-32*b+4*R+8*v
def urg (t:Route) (k l s a d j z p b y R v B u e o E:ℤ):Prop:=match t with
 | .fourth => (0≤-8388580+36*p+(-4)*o+B+(-48)*v+12*(k+4*v)+4*e ∧ 0≤-4194276+92*p+18*R+(-4)*j+8*d+B+(-12)*v+(-14)*s+(-30)*z+(-54)*b+14*a+20*(k+4*v) ∧ 0≤-25165740+156*p+(-12)*o+4*j+8*d+3*B+(-72)*v+(-4)*s+4*z+(-68)*b+36*(k+4*v)+12*e ∧ 0≤-1048576+5*p+(-1)*o+(-1)*d+(-5)*v+s+(-2)*z+(-1)*b+(k+4*v)+e ∧ (0≤40*p+(-44)*v+(-6)*z+2*a+12*(k+4*v)+4*e+(-4)*o+1*B+ -8388580∨0≤20*p+(-22)*v+(-3)*z+1*a+6*(k+4*v)+1*e+1*B+ -4194276) ∧ 0≤(k+4*v)+(-3)*v+(-1)*s+a+(-2)*z+5*p+(-4)*b+R ∧ 0≤33*p+(-28)*v+(-12)*z+(-1)*b+2*a+7*(k+4*v)+4*e+(-4)*o+(-6)*d+-4194304) ∨
    (0≤-4194276+92*p+18*R+(-4)*j+8*d+B+(-12)*v+(-14)*s+(-30)*z+(-54)*b+14*a+20*(k+4*v) ∧ 0≤-4194276+18*p+B+(-24)*v+6*(k+4*v)+e ∧ 0≤-100662484+624*p+20*o+16*j+32*d+29*B+(-288)*v+(-16)*s+16*z+(-272)*b+144*(k+4*v)+14*e ∧ 0≤-16777188+80*p+(-12)*o+(-16)*d+B+(-80)*v+16*s+(-32)*z+(-16)*b+16*(k+4*v)+14*e ∧ (0≤40*p+(-44)*v+(-6)*z+2*a+12*(k+4*v)+4*e+(-4)*o+1*B+ -8388580∨0≤20*p+(-22)*v+(-3)*z+1*a+6*(k+4*v)+1*e+1*B+ -4194276) ∧ 0≤(k+4*v)+(-3)*v+(-1)*s+a+(-2)*z+5*p+(-4)*b+R ∧ 0≤33*p+(-28)*v+(-12)*z+(-1)*b+2*a+7*(k+4*v)+4*e+(-4)*o+(-6)*d+-4194304) ∨
    (0≤-12582828+76*p+12*R+(-8)*j+24*d+3*B+(-88)*v+(-12)*s+4*z+(-8)*b+12*a+24*(k+4*v) ∧ 0≤-4194276+28*p+4*R+4*d+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v) ∧ 0≤6*p+(-2)*v+(-3)*z+(-4)*b+1*a+1*(k+4*v)+1*R+(-1)*s ∧ 0≤36*p+(-28)*v+(-12)*z+4*a+8*(k+4*v)+2*e+(-2)*o+4*R+2*j+(-4)*d+B+-6291428)
 | .eighth52 => (0≤-3145728+59*p+(-3)*o+2*R+(-5)*j+10*d+(-61)*v+(-16)*s+(-6)*z+(-16)*b+5*a+17*(k+4*v)+3*e ∧ 0≤40*p+8*j+(-12)*d+108*v+(-12)*s+(-12)*z+2*a+9*(k+4*v) ∧ 0≤-2097152+30*p+(-2)*o+2*R+(-3)*j+4*d+(-28)*v+(-6)*s+(-4)*z+(-16)*b+3*a+8*(k+4*v)+2*e ∧ 0≤29*p+2*R+j+(-30)*v+(-10)*s+(-4)*z+(-15)*b+3*a+8*(k+4*v) ∧ eighthParity76 k l s a d j z p b R v ∧ 0≤-1048576+8*(k+4*v)+(-8)*v+(-1)*o+e+(-8)*s+3*a+9*d+(-4)*j+(-5)*z+31*p+(-17)*b+2*R ∧ 0≤a+5*z+(-6)*E+34*p+(-32)*v+(-6)*z+2*a+9*(k+4*v)+2*e+(-2)*o+(-8)*s+-2097152+34*p+(-32)*v+(-6)*z+2*a+9*(k+4*v)+2*e+(-2)*o+(-8)*s+-2097152 ∧ 0≤34*p+(-32)*v+(-6)*z+2*a+9*(k+4*v)+2*e+(-2)*o+(-8)*s+-2097152) ∨
    (0≤-3145728+59*p+(-3)*o+2*R+(-5)*j+10*d+(-61)*v+(-16)*s+(-6)*z+(-16)*b+5*a+17*(k+4*v)+3*e ∧ 0≤-1048576+31*p+(-1)*o+2*R+(-4)*j+9*d+(-8)*v+(-8)*s+(-5)*z+(-17)*b+3*a+8*(k+4*v)+e ∧ 0≤-1048562+4*p+(-1)*o+(-1)*R+2*j+2*y+2*u+(-2)*d+(-4)*v+(-1)*z+(-2)*b+(k+4*v)+e ∧ 0≤2*k-2*l+s-a+d-z+8*p+y+u-R+7 ∧ 0≤20*p+(-20)*v+(-4)*z+(-8)*b+5*(k+4*v)+4*e+(-4)*o+(-2)*R+j+4*y+3*u+-4194283) ∨
    (0≤-1048576+31*p+(-1)*o+2*R+(-4)*j+9*d+(-8)*v+(-8)*s+(-5)*z+(-17)*b+3*a+8*(k+4*v)+e ∧ 0≤-1048576+23*p+(-1)*o+R+(-1)*j+3*d+(-27)*v+(-7)*s+(-1)*z+(-8)*b+2*a+7*(k+4*v)+e ∧ 0≤-2097152+17*p+(-2)*o+R+(-3)*d+(-15)*v+(-1)*s+(-5)*z+(-8)*b+2*a+4*(k+4*v)+2*e ∧ 0≤-1048569+5*p+(-1)*o+(-1)*R+2*j+y+u+(-4)*d+(-8)*v+(-1)*s+z+2*(k+4*v)+e ∧ 0≤7*k-5*l+s+2*a+3*d-5*j-4*z+26*p-8*b+R+4*v ∧ 0≤-1048569+2*(k+4*v)+(-8)*v+(-1)*o+e+(-1)*s+d+6*p+y+(-1)*R+u ∧ 0≤-3145728+17*(k+4*v)+(-61)*v+(-3)*o+3*e+(-16)*s+5*a+10*d+(-5)*j+(-6)*z+59*p+(-16)*b+2*R ∧ 0≤81*p+(-64)*v+(-23)*z+5*a+19*(k+4*v)+4*e+(-4)*o+(-17)*s+-4194304)
 | .root41 => (0≤-29360017+148*p+(-28)*o+(-8)*R+(-20)*j+37*y+37*u+40*d+(-168)*v+(-20)*s+(-8)*z+20*a+46*(k+4*v)+28*e ∧ 0≤-2097152+10*p+(-2)*o+(-8)*v+(-1)*z+(-1)*b+a+2*(k+4*v)+2*e ∧ 0≤-1048573+5*p+(-1)*o+(-1)*j+y+u+2*d+(-4)*v+(-1)*z+(-1)*b+a+(k+4*v)+e ∧ 0≤3*k-2*l+7*d-4*j+5*z+13*p-8*b+2*y-R+2*v+(u-y+3) ∧ 0≤26*p+(-18)*v+7*z+(-14)*b+a+6*(k+4*v)+4*e+(-4)*o+(-10)*j+16*d+-4194304) ∨
    (0≤-1572858+8*p+(-1)*o+R+2*y+2*u+(-8)*v+z+(-1)*b+2*(k+4*v)+e ∧ 0≤111+100*p+4*j+37*y+37*u+42*d+(-100)*v+(-50)*s+(-23)*z+23*a+25*(k+4*v) ∧ 0≤-1048576+7*p+(-1)*o+(-1)*R+(-6)*v+(-1)*s+z+(-2)*b+2*(k+4*v)+e ∧ 0≤10*p+(-12)*v+1*a+3*(k+4*v)+1*e+(-1)*o+2*y+2*u+2*d+(-3)*s+ -1048570 ∧ 0≤23*p+(-16)*v+5*z+(-12)*b+5*(k+4*v)+e+(-1)*o+(-2)*R+y+u+4*d+(-6)*s+-1048573) ∨
    (0≤-1048573+8*p+(-1)*o+(-1)*j+y+u+2*d+(-7)*v+(-1)*s+(-2)*z+(-3)*b+a+2*(k+4*v)+e ∧ 0≤-1048567+12*p+(-1)*o+(-2)*R+2*j+4*y+3*u+2*d+(-3)*v+(-2)*s+(-5)*b+(-1)*a+2*(k+4*v)+e ∧ 0≤2*k-l-s+a+2*d-j-z+7*p-3*b+2*y+(u-y+3))
 | .tilt41 => (0≤-1048576+7*p+(-1)*o+2*d+(-4)*v+(-4)*z+2*a+(k+4*v)+e ∧ 0≤-2097152+10*p+(-2)*o+(-8)*v+(-1)*z+(-2)*b+a+2*(k+4*v)+2*e ∧ 0≤12*p+(-12)*v+(-6)*z+4*a+3*(k+4*v)+2*e+(-2)*o+(-6)*j+12*d+ -2097152)
 | .even => (0≤-12582912+48*p+(-4)*R+8*j+(-8)*y+8*u+(-16)*d+3*B+(-48)*v+16*(k+4*v)+4*e ∧ 0≤-12582912+64*p+(-4)*R+(-8)*j+(-8)*y+8*u+16*d+3*B+(-40)*v+(-8)*z+(-16)*b+8*a+16*(k+4*v)+4*e ∧ 0≤224*p+(-168)*v+(-56)*z+16*a+56*(k+4*v)+8*e+(-8)*o+28*R+32*j+(-72)*d+7*B+-37748736) ∨
    (0≤-4194304+28*p+4*R+4*y+4*d+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v) ∧ 0≤-4194304+24*p+4*R+B+(-32)*v+(-4)*s+4*a+8*(k+4*v))
 | .product => (0≤-18874368+96*p+24*R+12*j+(-8)*d+3*B+(-96)*v+(-4)*z+(-16)*b+8*a+24*(k+4*v) ∧ 0≤-20971520+92*p+20*R+2*j+5*B+(-48)*v+6*s+(-26)*b+12*a+22*(k+4*v) ∧ 0≤4*p+(-4)*v+(-1)*s+(-2)*z+a+(k+4*v) ∧ 0≤28*p+(-32)*v+(-4)*z+4*a+8*(k+4*v)+4*R+1*B+(-4)*s+ -4194304) ∨
    (0≤-6291456+28*p+(-2)*o+2*j+(-2)*d+B+(-18)*v+(-2)*z+(-4)*b+2*a+8*(k+4*v)+2*e ∧ 0≤-18874368+96*p-96*v-4*z-16*b+8*a+24*(k+4*v)+24*R+12*j-8*d+3*B) ∨
    (0≤-3145728+14*p+o+j+(-1)*d+B+(-9)*v+(-1)*z+(-2)*b+a+4*(k+4*v) ∧ 0≤96*p+(-96)*v+(-4)*z+(-16)*b+8*a+24*(k+4*v)+24*R+12*j+(-8)*d+3*B+ -18874368) ∨
    (0≤-2097152+8*p+4*j+B+(-8)*v+2*(k+4*v) ∧ 0≤-29360128+142*p+56*j+14*y+(-70)*d+14*B+(-77)*v+(-42)*z+(-2)*b+14*a+28*(k+4*v) ∧ 0≤-524288+2*p+(-1)*o+j+(-2)*v+(k+4*v) ∧ 0≤-2097152+8*p+4*j+2*y+(-2)*d+B+(-8)*v+2*z+(-2)*b+2*(k+4*v) ∧ 0≤-2097152+8*p-8*v+2*(k+4*v)+4*j+2*y-2*d+1*B ∧ 0≤-7864320+11*(k+4*v)+(-42)*v+3*a+2*d+j+(-2)*z+51*p+(-15)*b+7*R+2*B ∧ 0≤18*p+(-20)*v+(-2)*b+a+5*(k+4*v)+3*R+j+2*y+B+-3670016 ∧ 0≤-4194304+16*p+(-16)*v+4*(k+4*v)+8*j+4*y+(-4)*d+2*B) ∨
    (0≤-2097152+8*p+4*j+B+(-8)*v+2*(k+4*v) ∧ 0≤-29360128+142*p+56*j+14*y+(-70)*d+14*B+(-77)*v+(-42)*z+(-2)*b+14*a+28*(k+4*v) ∧ 0≤-7864320+51*p+7*R+j+2*d+2*B+(-42)*v+(-2)*z+(-15)*b+3*a+11*(k+4*v) ∧ 0≤-7340032+74*p+14*R+10*j+(-12)*y+12*u+(-12)*d+(-55)*v+(-8)*s+(-12)*z+(-18)*b+6*a+14*(k+4*v) ∧ 0≤-7864320+22*p+15*R+13*j+(-13)*y+14*u+(-12)*d+(-15)*v+4*s+2*z+(-6)*b+3*a+5*(k+4*v) ∧ (0≤2*p+(-2)*v+1*(k+4*v)+(-1)*o+1*j+ -524288∨0≤4*p+(-4)*v+1*(k+4*v)+2*R+2*j+(-2)*y+2*u+ -1048576) ∧ 0≤-2097152+8*p-8*v+2*z-2*b+2*(k+4*v)+4*j+2*y-2*d+B ∧ 0≤-2097152+2*(k+4*v)+(-8)*v+(-2)*d+4*j+8*p+2*y+B)
 | .quotient => (0≤-3145728+13*p+(-3)*o+(-2)*R+(-12)*v+(-1)*a+4*(k+4*v)+3*e ∧ 0≤-3145727+13*p+(-3)*o+2*R+(-12)*v+a+3*(k+4*v)+3*e) ∨
    (0≤-3145728+13*p+(-3)*o+(-2)*R+(-12)*v+(-1)*a+4*(k+4*v)+3*e ∧ 0≤-3145727+13*p+(-3)*o+2*R+(-12)*v+a+3*(k+4*v)+3*e) ∨
    (0≤-3145728+13*p+(-1)*o+(-2)*y+2*u+(-12)*v+(-1)*a+4*(k+4*v)+2*e) ∨
    (0≤-3145728+13*p+(-1)*o+(-2)*y+2*u+(-12)*v+(-1)*a+4*(k+4*v)+2*e) ∨
    (0≤-1048576+23*p+(-1)*o+(-2)*R+3*j+4*y+4*u+2*d+(-10)*v+(-4)*s+(-2)*z+(-15)*b+3*(k+4*v)+e)
 | .logarithm => (0≤-1048576+5*p+(-1)*o+j+(-2)*d+(-4)*v+(-1)*z+(k+4*v)+e ∧ 0≤-1048576+5*p-4*v-1*b+1*(k+4*v)+1*e-1*o)

def uAV7 (k l s a d j z p b y R v B h P E u e o fo:ℤ):Prop:=
 (0≤-4194304+16*p+4*R+4*d+4*P+B+(-16)*v+4*(k+4*v)) ∨
    (0≤-3145728+24*p+(-3)*o+(-2)*R+2*j+(-1)*d+3*P+(-26)*v+(-6)*s+7*(k+4*v)+3*e ∧ 0≤-4718592+49*p+(-4)*o+(-1)*R+4*d+4*P+(-48)*v+(-10)*s+(-1)*z+(-8)*b+a+12*(k+4*v)+4*e ∧ 0≤-16777216+88*p+(-4)*o+8*R+8*j+16*P+3*B+(-32)*v+(-8)*z+(-24)*b+8*a+16*(k+4*v)+4*e ∧ 0≤28*p+(-32)*v+(-2)*z+2*a+8*(k+4*v)+3*e+(-3)*o+(-2)*R+1*j+2*d+4*P+(-8)*s+2*E+ -3145728 ∧ 0≤-6291456+57*p-63*v-4*z-b+4*a+16*(k+4*v)+6*e-6*o-4*R+j+6*d+8*P-16*s+E ∧ 0≤4*p+(-4)*v+(-1)*z+a+(k+4*v)+d+P+(-2)*s ∧ 0≤-3145728+7*(k+4*v)+(-28)*v+(-3)*o+3*e+(-6)*s+a+3*d+(-1)*z+25*p+(-1)*b+3*P+(-2)*R) ∨
    (0≤-6291456+24*p+(-6)*o+(-4)*R+(-1)*j+4*y+46*u+13*d+7*P+(-9)*v+(-6)*s+(-5)*z+(-2)*b+6*a+5*(k+4*v)+6*e) ∨
    (0≤-5242880+49*p+(-5)*o+(-8)*R+3*j+6*d+12*P+(-50)*v+(-19)*s+(-7)*z+7*a+14*(k+4*v)+5*e ∧ 0≤-20971520+144*p+(-16)*o+(-16)*R+4*j+16*d+24*P+B+(-120)*v+(-24)*s+(-12)*z+(-16)*b+12*a+32*(k+4*v)+16*e ∧ 0≤18*p+(-20)*v+(-1)*z+1*a+5*(k+4*v)+1*e+(-1)*o+(-1)*j+4*d+2*P+(-6)*s+ -1048576 ∧ 0≤-2097152+12*p-10*v+3*(k+4*v)+1*e-1*o+1*j+1*d+3*P-2*s) ∨
    (0≤-2097152+4*p+(-2)*o+2*j+10*u+(-7)*d+2*P+5*fo+(-2)*z+2*a+2*e ∧ 0≤-5767168+12*p-4*v-2*z+2*a+1*(k+4*v)+4*e-4*o+2*R-2*j+24*u-1*d+6*P+12*fo) ∨
    (0≤-5242880+53*p+(-5)*o+(-8)*R+3*j+7*d+13*P+(-54)*v+(-21)*s+(-7)*z+7*a+15*(k+4*v)+5*e ∧ 0≤152*p+(-152)*v+(-19)*z+(-21)*b+19*a+38*(k+4*v)+1*R+38*d+38*P+(-75)*s ∧ 0≤-2097152+12*p-10*v+3*(k+4*v)+1*e-1*o+1*j+1*d+3*P-2*s) ∨
    (0≤-5242880+49*p+(-5)*o+(-8)*R+3*j+6*d+12*P+(-50)*v+(-19)*s+(-7)*z+7*a+14*(k+4*v)+5*e ∧ 0≤-524288+2*p+2*R+6*u+(-1)*d+3*fo+(-2)*z+2*a ∧ 0≤46*p+(-18)*z+(-2)*b+18*a+2*R+38*u+37*d+48*P+19*fo+(-42)*s) ∨
    (0≤-30408704+351*p+(-25)*o+(-19)*j+49*d+11*P+B+(-416)*v+(-89)*s+(-25)*z+(-32)*b+25*a+104*(k+4*v)+25*e ∧ 0≤-8388608+70*p+(-8)*o+(-12)*R+5*j+10*P+(-51)*v+(-22)*s+(-8)*z+(-13)*b+8*a+21*(k+4*v)+8*e ∧ 0≤-3145728+34*p+(-3)*o+(-3)*R+j+2*d+4*P+(-39)*v+(-11)*s+(-5)*z+(-10)*b+5*a+10*(k+4*v)+3*e ∧ 0≤14*p+(-16)*v+(-1)*z+1*a+4*(k+4*v)+1*e+(-1)*o+(-1)*R+2*d+2*P+(-5)*s+ -1048576 ∧ 0≤0+4*p+2*v-1*z+1*a+3*d+3*P-2*s+2*E ∧ 0≤72*p+(-63)*v+(-13)*z+(-24)*b+13*a+16*(k+4*v)+5*e+(-5)*o+3*R+3*j+16*d+22*P+(-15)*s+E+-10485760) ∨
    (0≤-30408704+351*p+(-25)*o+(-19)*j+49*d+11*P+B+(-416)*v+(-89)*s+(-25)*z+(-32)*b+25*a+104*(k+4*v)+25*e ∧ 0≤-2097152+4*p+(-2)*o+6*u+d+4*P+3*fo+(-2)*z+2*a+2*e ∧ 0≤-4194304+12*p-16*v+4*(k+4*v)+4*e-4*o-4*R+6*u-3*d+3*fo ∧ 0≤8*p+(-1)*z+a+2*e+(-2)*o+(-2)*j+10*u+2*d+3*P+5*fo+-2097152) ∨
    (0≤-37748736+264*p+(-32)*o+(-20)*R+(-4)*j+52*d+44*P+B+(-88)*v+(-44)*s+(-4)*z+(-84)*b+4*a+60*(k+4*v)+32*e ∧ 0≤-2097152+6*p+(-2)*o+6*u+d+4*P+3*fo+(-2)*z+2*a+2*e ∧ 0≤-1048576+3*p+(-1)*o+(-1)*R+2*u+(-1)*d+fo+(-4)*v+(k+4*v)+e ∧ 0≤4*p+(-4)*v+(-1)*z+1*a+1*(k+4*v)+1*d+1*P+(-2)*s ∧ 0≤12*p+(-2)*z+2*a+2*e+(-2)*o+(-2)*j+10*u+3*d+2*P+5*fo+2*E+-2097152) ∨
    (0≤-3145728+25*p+(-3)*o+(-2)*R+3*d+3*P+(-28)*v+(-6)*s+(-1)*z+(-1)*b+a+7*(k+4*v)+3*e ∧ 0≤-22020096+130*p+(-21)*o+(-31)*R+24*j+(-10)*d+38*P+(-131)*v+(-43)*s+(-17)*z+(-8)*b+17*a+38*(k+4*v)+21*e ∧ 0≤-1048576+6*p+(-1)*o+(-1)*R+(-7)*v+(-1)*s+2*(k+4*v)+e ∧ 0≤-4194304+28*p+4*R+4*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v) ∧ 0≤220*p+(-240)*v+(-28)*z+28*a+60*(k+4*v)+20*e+(-20)*o+(-12)*R+(-4)*j+56*d+48*P+1*B+(-68)*s+ -25165824 ∧ 0≤4*k-l-4*s+a+d-z+14*p-4*b+P ∧ 0≤4*(98*k-35*l-113*s+45*a+56*d+25*j-45*z+392*p+106*P-59*R+42*v+28*(R-524288))+9*(B-2097152-4*(R-524288)) ∧ 0≤-4718592+12*(k+4*v)+(-48)*v+(-4)*o+4*e+(-10)*s+a+4*d+(-1)*z+49*p+(-8)*b+4*P+(-1)*R ∧ 0≤-16777216+96*p+(-96)*v+(-16)*z+16*a+24*(k+4*v)+4*e+(-4)*o+12*R+4*j+12*d+20*P+3*B+(-12)*s) ∨
    (0≤-205520896+1568*p+(-140)*o+(-160)*R+100*j+224*d+424*P+9*B+(-1400)*v+(-452)*s+(-180)*z+180*a+392*(k+4*v)+140*e ∧ 0≤-10485760+168*p+(-6)*o+(-2)*R+2*j+26*d+30*P+B+(-152)*v+(-50)*s+(-16)*z+(-34)*b+16*a+38*(k+4*v)+6*e ∧ 0≤-1572864+9*p+(-1)*o+(-1)*R+j+d+3*P+(-6)*v+(-2)*s+E+2*(k+4*v)+e ∧ 0≤19*p+(-18)*v+(-1)*z+1*a+5*(k+4*v)+1*e+(-1)*o+1*R+1*j+2*d+4*P+(-4)*s+ -2621440) ∨
    (0≤-3145728+25*p+(-3)*o+(-2)*R+3*d+3*P+(-28)*v+(-6)*s+(-1)*z+(-1)*b+a+7*(k+4*v)+3*e ∧ 0≤-22020096+130*p+(-21)*o+(-31)*R+24*j+(-10)*d+38*P+(-131)*v+(-43)*s+(-17)*z+(-8)*b+17*a+38*(k+4*v)+21*e ∧ 0≤-4194304+36*p+4*R+4*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+(-8)*b+4*a+8*(k+4*v) ∧ 0≤-1048576+6*p+(-1)*o+(-1)*R+(-7)*v+(-1)*s+2*(k+4*v)+e ∧ 0≤220*p+(-240)*v+(-28)*z+28*a+60*(k+4*v)+20*e+(-20)*o+(-12)*R+(-4)*j+56*d+48*P+1*B+(-68)*s+ -25165824 ∧ 0≤4*k-l-4*s+a+d-z+14*p-4*b+P ∧ 0≤4*(98*k-35*l-113*s+45*a+56*d+25*j-45*z+392*p+106*P-59*R+42*v+28*(R-524288))+9*(B-2097152-4*(R-524288)) ∧ 0≤64*p+(-48)*v+(-8)*z+(-16)*b+8*a+12*(k+4*v)+4*R+4*j+8*d+12*P+B+(-16)*s+-4194304) ∨
    (0≤-20971520+132*p+(-16)*o+(-20)*R+16*j+(-4)*d+28*P+B+(-76)*v+(-24)*s+(-8)*z+(-36)*b+8*a+28*(k+4*v)+16*e ∧ 0≤-4194304+28*p+4*R+4*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v)) ∨
    (0≤-20971520+132*p+(-16)*o+(-20)*R+16*j+(-4)*d+28*P+B+(-76)*v+(-24)*s+(-8)*z+(-36)*b+8*a+28*(k+4*v)+16*e ∧ 0≤-2097152+6*p+(-2)*o+6*u+d+4*P+3*fo+(-2)*z+2*a+2*e ∧ 0≤5*p+(-1)*z+1*a+1*e+(-1)*o+2*u+1*d+2*P+1*fo+ -1048576 ∧ 0≤40*p+(-24)*v+(-12)*b+6*(k+4*v)+4*e+(-4)*o+4*R+(-4)*j+6*u+17*d+12*P+3*fo+(-4)*s+-6291456) ∨
    (0≤-4194304+20*p+(-2)*o+2*R+(-2)*j+4*y+24*u+10*d+2*P+(-2)*v+(-2)*z+(-6)*b+3*a+h+2*(k+4*v)+2*e ∧ 0≤-6291456+38*(k+4*v)+(-152)*v+(-6)*o+6*e+(-44)*s+11*a+22*d+(-6)*j+(-10)*z+131*p+(-15)*b+4*y+6*P+(-1)*R+h) ∨
    (0≤-543162368+8304*p+(-428)*o+96*R+(-378)*j+76*y+1228*d+396*P+20*B+(-9552)*v+(-2428)*s+(-636)*z+(-1160)*b+655*a+19*h+2388*(k+4*v)+428*e ∧ 0≤32*P-8*R+24*(R-524288)+48*a-136*b+96*d+528*p+120*k+16*j-176*s+96*y-48*z+12*(a+h-2*j-4*y)+3*(B-2097152-4*(R-524288)) ∧ 0≤2000*p+(-1968)*v+(-124)*z+(-436)*b+131*a+7*h+492*(k+4*v)+72*e+(-72)*o+28*R+(-14)*j+28*y+236*d+180*P+11*B+(-556)*s+36*E+-121634816 ∧ 0≤-12582912+32*P+3*B+4*R+60*a+(-136)*b+96*d+528*p+120*(k+4*v)+(-480)*v+(-8)*j+(-176)*s+12*h+48*y+(-48)*z) ∨
    (0≤-46137344+936*p+(-44)*o+(-4)*R+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*s+(-72)*z+(-216)*b+77*a+5*h+268*(k+4*v)+44*e ∧ 0≤-1048576+4*p+(-1)*o+(-1)*j+6*u+2*d+(-4)*v+(-1)*z+a+(k+4*v)+e ∧ 0≤12*p+(-4)*v+a+h+2*(k+4*v)+(-2)*R+(-4)*j+4*y+24*d+10*P+(-10)*s) ∨
    (0≤-46137344+936*p+(-44)*o+(-4)*R+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*s+(-72)*z+(-216)*b+77*a+5*h+268*(k+4*v)+44*e ∧ 0≤-1111490560+15156*p+(-1060)*o+(-284)*R+(-786)*j+332*y+544*u+2472*d+548*P+(-17412)*v+(-4344)*s+(-1076)*z+(-1724)*b+1159*a+83*h+4356*(k+4*v)+1060*e ∧ 0≤-2097152+16*p+(-2)*o+(-2)*R+4*y+4*u+4*d+2*P+2*fo+(-12)*v+(-6)*s+4*E+(-2)*z+3*a+h+4*(k+4*v)+2*e ∧ 0≤52*p+(-28)*v+(-4)*z+(-4)*b+7*a+3*h+8*(k+4*v)+4*e+(-4)*o+(-8)*R+(-6)*j+12*y+20*u+26*d+12*P+10*fo+(-20)*s+ -4194304 ∧ 0≤0+4*p-4*v-1*z+1*a+1*(k+4*v)+1*j-1*d+1*P-2*s) ∨
    (0≤-46137344+936*p+(-44)*o+(-4)*R+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*s+(-72)*z+(-216)*b+77*a+5*h+268*(k+4*v)+44*e ∧ 0≤-4194304+74*p+(-4)*o+(-2)*R+(-2)*j+4*y+11*d+3*P+(-84)*v+(-24)*s+(-4)*z+(-8)*b+5*a+h+21*(k+4*v)+4*e ∧ 0≤-4194304+56*p+4*R+12*d+12*P+B+(-48)*v+(-16)*s+(-12)*z+12*a+12*(k+4*v) ∧ 0≤824*p+(-832)*v+(-100)*z+(-100)*b+101*a+1*h+208*(k+4*v)+64*R+30*j+4*y+140*d+196*P+16*B+(-280)*s+ -67108864) ∨
    (0≤-2360084711604224+50321516179*p+(-2250752174)*o+(-148966949)*R+(-2152912586)*j+320186228*y+8691034426*d+4065023026*P+(-57173819856)*v+(-17382068852)*s+(-4456381378)*z+(-7066027454)*b+4536427935*a+80046557*h+14293454964*(k+4*v)+2250752174*e ∧ 0≤138*p+(-139)*v+(-17)*z+(-21)*b+17*a+35*(k+4*v)+1*R+(-1)*j+34*d+32*P+(-67)*s ∧ 0≤184*p+(-176)*v+(-16)*z+(-124)*b+23*a+7*h+44*(k+4*v)+(-8)*R+(-6)*j+28*y+64*d+52*P+(-104)*s ∧ 0≤1200*p+(-1184)*v+(-96)*z+(-248)*b+97*a+h+296*(k+4*v)+20*e+(-20)*o+(-22)*j+4*y+244*d+188*P+(-480)*s+36*E+-20971520 ∧ 0≤4*p+(-4)*v+(-1)*z+a+(k+4*v)+d+P+(-2)*s ∧ 0≤360*p+(-352)*v+(-20)*z+33*a+13*h+88*(k+4*v)+(-8)*R+(-18)*j+52*y+100*d+60*P+(-176)*s) ∨
    (0≤-6291456+131*p+(-6)*o+(-1)*R+(-6)*j+4*y+22*d+6*P+(-152)*v+(-44)*s+(-10)*z+(-15)*b+11*a+h+38*(k+4*v)+6*e ∧ 0≤-29360128+320*p+(-16)*o+4*R+(-2)*j+12*y+32*d+16*P+3*B+(-144)*v+(-52)*s+(-16)*z+(-100)*b+19*a+3*h+68*(k+4*v)+16*e ∧ 0≤-4194304+32*p+4*R+4*j+(-4)*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v) ∧ 0≤44*p+(-32)*v+(-4)*z+4*a+8*(k+4*v)+4*R+4*j+8*P+1*B+(-8)*s+ -4194304 ∧ 0≤-4194304+21*(k+4*v)+(-84)*v+(-4)*o+4*e+(-24)*s+5*a+11*d+(-4)*z+74*p+(-8)*b+4*y+3*P+(-2)*R+h+(-2)*j ∧ 0≤56*p+(-40)*v+(-6)*z+(-28)*b+6*a+10*(k+4*v)+6*R+12*d+8*P+B+(-10)*s+-4194304) ∨
    (0≤-6291456+131*p+(-6)*o+(-1)*R+(-6)*j+4*y+22*d+6*P+(-152)*v+(-44)*s+(-10)*z+(-15)*b+11*a+h+38*(k+4*v)+6*e ∧ 0≤-29360128+320*p+(-16)*o+4*R+(-2)*j+12*y+32*d+16*P+3*B+(-144)*v+(-52)*s+(-16)*z+(-100)*b+19*a+3*h+68*(k+4*v)+16*e ∧ 0≤4*p+6*j+4*y+12*u+(-10)*d+6*fo+4*v+(-4)*s+(-4)*z+5*a+h ∧ 0≤-3145728+18*p-4*z+5*a+1*h+2*e-2*o-2*j+6*y+18*u+3*d+2*P+9*fo ∧ 0≤17*p+(-1)*z+(-6)*b+a+2*(k+4*v)+2*e+(-2)*o+2*R+(-2)*j+y+8*u+4*d+3*P+4*fo+-3145728) ∨
    (0≤-4194304+74*p+(-4)*o+(-2)*R+(-2)*j+4*y+11*d+3*P+(-84)*v+(-24)*s+(-4)*z+(-8)*b+5*a+h+21*(k+4*v)+4*e ∧ 0≤-29360128+320*p+(-16)*o+4*R+(-2)*j+12*y+32*d+16*P+3*B+(-144)*v+(-52)*s+(-16)*z+(-100)*b+19*a+3*h+68*(k+4*v)+16*e ∧ 0≤16*p+2*j+4*y+4*u+(-2)*d+2*fo+(-16)*v+(-8)*s+(-4)*z+5*a+h+4*(k+4*v) ∧ 0≤16*p+(-16)*v+(-4)*z+5*a+1*h+4*(k+4*v)+(-2)*j+4*y+8*u+4*d+4*fo+(-8)*s ∧ 0≤-6291456+131*p-152*v-10*z-15*b+11*a+h+38*(k+4*v)+6*e-6*o-R-6*j+4*y+22*d+6*P-44*s ∧ 0≤16*p+(-16)*v+(-2)*z+3*a+h+4*(k+4*v)+2*e+(-2)*o+(-2)*R+(-2)*j+4*y+6*u+7*d+2*P+3*fo+(-6)*s+-2097152) ∨
    (0≤-54525952+1136*p+(-52)*o+(-12)*R+(-34)*j+68*y+172*d+36*P+(-1288)*v+(-376)*s+(-84)*z+(-136)*b+101*a+17*h+322*(k+4*v)+52*e ∧ 0≤-12582912+144*p+(-4)*o+(-8)*R+10*j+20*y+12*d+8*P+2*B+(-96)*v+(-40)*s+(-8)*z+12*b+13*a+5*h+36*(k+4*v)+4*e ∧ 0≤-20971520+240*p+(-8)*o+8*R+(-2)*j+12*y+40*d+28*P+3*B+(-192)*v+(-68)*s+(-24)*z+(-36)*b+27*a+3*h+64*(k+4*v)+8*e ∧ 0≤74*p+(-84)*v+(-4)*z+(-8)*b+5*a+1*h+21*(k+4*v)+4*e+(-4)*o+(-2)*R+(-2)*j+4*y+11*d+3*P+(-24)*s+ -4194304 ∧ 0≤0+1*p+1*j ∧ 0≤21*p+(-24)*v+(-1)*z+a+6*(k+4*v)+3*j+(-8)*s) ∨
    (0≤-2097152+32*p+(-2)*o+(-2)*R+2*j+4*y+2*d+2*P+(-32)*v+(-10)*s+(-2)*z+(-8)*b+3*a+h+8*(k+4*v)+2*e ∧ 0≤-4194304+72*p+(-4)*o+(-4)*R+2*j+4*y+8*d+8*P+(-28)*v+(-16)*s+(-4)*z+(-28)*b+5*a+h+12*(k+4*v)+4*e ∧ 0≤-4194304+40*p+4*R+B+(-48)*v+(-8)*s+(-4)*z+4*a+12*(k+4*v)) ∨
    (0≤-6291456+32*p+(-6)*o+6*j+2*d+14*P+(-20)*v+(-4)*s+(-2)*z+(-4)*a+5*(k+4*v)+6*e)
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
set_option maxHeartbeats 12000000
set_option maxRecDepth 6800
theorem uBgj
  (t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ) (ee:0≤E)
  (nz:0≤z) (zt:z≤t) (za:z≤a) (qa:2*o+1≤a+h) (n0:0≤n₀) (n1:0≤n₁) (nv:0≤v)
  (parts:p=n₀+n₁) (m6:0≤u) (y0:0≤y)
  (m8:a≤t) (m9:h+2≤t) (m10:0≤c)
  (m11:k+c+5≤2*t) (m12:2*o+c+3≤2*t) (m13:o=j+2*y)
  (m14:2097152-b-4*u≤4*Zz) (m15:4*u+2*d≤j)
  (comp:e≤o+t-4∨e≤2*o+2*c-2)
  (pol:e≤k∨e≤2*a+4*r) (rev:2*a+4*r≤k∨2*a+4*r≤e)
  (quartic:b=max (t-a-4) (max (4*c-4) (h-a+2*c-2)))
  (plane:2*(a+r+fo-j-y)≤t-2∨4*(a+r+fo-j-y)≤2*(a+t-o)-c-7)
  (m26:524288+4*v≤r+k+3*p)
  (m29:1048576+o-e+2*Zz+j-2*d≤3*k+10*p-12*v+a-z)
  (den:fo≤d+2*u) (ru:4*r≤b)
  (u1B:1000*t+1300*(2*n₀+n₁)≤318338000+1197*v)
  (a4:1000000*t+2294668*n₀+1147192*n₁-1103801*v-96674*z<287077000000)
  (eft:1000000*t+1978040*n₀+988800*n₁-987960*v-163660*z<273665000000)
  (qat:1000000*t+2231880*n₀+1115773*n₁-1113741*v-115585*z<282958000000)
  (h26:(E+3*v≤285944∧1788184254<t+3288*z+2770*(n₀+n₁)+66*v+2770*E)∨1000000*t+2438450*n₀+1219161*n₁-1153087*v-81240*z<293772671345)
  (rear77:0≤281530544676+(-1000000)*t+1059403*v+116374*z+(-2170494)*n₀+(-1085083)*n₁)
  (uADBB:0≤279821927144+(-1000000)*t+1080019*v+124132*z+(-2149203)*n₀+(-1074423)*n₁)
  (pl77x0:(0≤-574693068+1*t+2122*n₀+2122*n₁+1952*v+2074*E+2973*z∨0≤271944710791473+(-1000000000)*t+(-1919898428)*n₀+(-959314212)*n₁+959276640*v+599884*E+171411608*z))
  (pl77x1:(0≤-526389124+1*t+2090*n₀+2090*n₁+1928*v+2040*E+2963*z∨0≤271416096616671+(-1000000000)*t+(-1901719224)*n₀+(-949727848)*n₁+951163660*v+1565815*E+175321543*z))
  (pcH182:(0≤-1242171021+t+530*v+1576*E+2510*z+2238*n₀+2238*n₁∨0≤288357729405868+(-1000000000)*t+1097861693*v+(-19751674)*E+91522917*z+(-2312719386)*n₀+(-1156215107)*n₁))
  (pcH205:(0≤-1301961095+t+504*v+1674*E+2622*z+2330*n₀+2330*n₁∨0≤288580292777140+(-1000000000)*t+1101088056*v+(-19823068)*E+90825385*z+(-2320632483)*n₀+(-1160179016)*n₁))
  (eighthPrice:1000000*t+1924341*n₀+961526*n₁-961668*v-592*E-171022*z<272065664360)
  (eighthEF:1000000*t+1980449*n₀+989979*n₁-989228*v+11*E-163876*z<273474712387)
  (nqFourPrice:1000000*t+2282276*n₀+1140995*n₁-1098913*v-99221*z+95*E<285941199581)
  (nqNonflatPrice:(0≤282982973653-1000000*t+1112974*v+110522*z-2228049*n₀-1113873*n₁-92*E∨0≤-1304178515+2796*z+2400*(n₀+n₁)-414*v+2398*E∨0≤-1304178516+2795*z+t+2400*(n₀+n₁)-414*v+2398*E))
  (haRootPrice:1000000*t+2062239*n₀+1030870*n₁-1026443*v+42*E-145541*z<276108505677)
  (pcH212:0≤289288389327+(-1000000)*t+1087569*v+89769*z+(-2308008)*n₀+(-1153875)*n₁)
  (branch:
   (a+h=3*j-2*d∧fo=d+2*y∧2*(524288+j+y)-e≤2*Zz ∧
    3*(1048576+o-e)+18*Zz+max (4*n₁) (n₁+3*z)≤18*k+4*a+6*d+60*p-72*v ∧
    0≤15*(k-4*v)-20*Zz+3*a+6*d+2*j-z+50*p-2*n₁ ∧
    z≤j-d+p ∧
    ((((Cp60.urg .fourth (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o E ∧
     0≤17*(k-4*v)-22*Zz+5*a+6*d-5*z+58*p-8*n₁+y+2*r+5*v ∧
     0≤40*(k-4*v)-8*(1048576+o-e)-28*Zz+12*a+20*d-12*j-8*z+132*p-16*n₁+8*y+(b+4*r-4194304)+28+4*r+8*v ∧
     0≤9*(k-4*v)-(1048576+o-e)-10*Zz+2*a+4*d-j-3*z+31*p+3*v ∧
     0≤9*(k-4*v)-12*(Zz)+2*(a)+4*(d)-2*(z)+30*(p)+2*(v) ∧
     0≤16*(k-4*v)-2*(1048576+o-e)-8*Zz+8*a+8*d-6*j-4*z+52*p-16*n₁+4*y+4*r+(b+4*r-4194304+28) ∨
     Cp60.urg .eighth52 (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o E ∧
     0≤17*(k-4*v)-22*Zz+5*a+6*d-5*z+58*p-8*n₁+y+2*r+5*v ∧
     0≤17*(k-4*v)-(1048576+o-e)-20*Zz+5*a+10*d-3*j-3*z+56*p-8*n₁+y+2*r+4*v ∧
     0≤9*(k-4*v)-(1048576+o-e)-10*Zz+2*a+4*d-j-3*z+31*p+3*v ∧
     0≤7*(k-4*v)-2*(1048576+o-e)-5*Zz+2*a-2*z+24*p-8*n₁+r ∧
     0≤22*(k-4*v)-9*(1048576+o-e)-10*Zz+9*a+14*d-12*j+69*p-30*n₁+y+4*r+4*v) ∨
     Cp60.urg .root41 (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o E ∧
     0≤10*(k-4*v)-7*(1048576+o-e)-Zz+4*a+9*d-7*j-2*z+39*p-6*n₁+10*y+5*(u-y+3) ∧
     0≤10*(k-4*v)-2*(1048576+o-e)-10*(Zz)+3*(a)+6*(d)-2*(j)-1*(z)+34*(p)-2*(n₁)+4*(y)+2*(u-y+3)+1*(v) ∧
     0≤11*(k-4*v)-16*Zz+4*a+8*d-2*z+40*p-4*n₁+8*y+4*(u-y+3) ∧
     0≤3*(k-4*v)-1*(1048576+o-e)-3*(Zz)+2*(a)+2*(d)-3*(z)+13*(p)-1*(n₁)+6*(y)+3*(u-y+3) ∧
     0≤13*(k-4*v)-20*Zz+6*a+12*d-4*z+52*p-8*n₁+16*y+8*(u-y+3) ∨
     Cp60.urg .tilt41 (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o E ∧
     0≤3*(k-4*v)-(1048576+o-e)-2*Zz+a+6*d-3*j+z+10*p-2*n₁+2*y ∧
     0≤3*(k-4*v)-1*(1048576+o-e)-2*(Zz)+1*(a)+4*(d)-2*(j)+9*(p)+1*(y) ∧
     0≤16*(k-4*v)-8*(1048576+o-e)+4*a-4*z+56*p+4*y+(b+4*r-4194304) ∧
     0≤10*(k-4*v)-3*(1048576+o-e)+6*(a)+2*(d)-4*(z)+36*(p)-13*(n₁)+5*(y)+1*(b+4*r-4194304)+4*(r) ∧
     0≤3*(k-4*v)-2*(1048576+o-e)+a+2*d-j-2*z+11*p) ∨
     Cp60.urg .even (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o E ∧
     0≤3*(k-4*v)-4*(Zz)+2*(a)+2*(d)-4*(z)+12*(p) ∧
     0≤9*(k-4*v)-(1048576+o-e)-2*Zz+3*a+3*d-2*j-z+33*p-5*n₁+y+(b+4*r-4194304) ∧
     0≤48*(k-4*v)-8*Zz+16*a+184*p-40*n₁+7*(b+4*r-4194304)+8*(E+v) ∧
     0≤48*(k-4*v)-24*Zz+16*a+8*d+176*p-32*n₁+5*(b+4*r-4194304) ∧
     0≤54*(k-4*v)-2*(1048576+o-e)-12*Zz+18*a+12*d-6*j-10*z+172*p+7*(b+4*r-4194304)) ∨
    Cp60.urg .product (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o E ∧
     0≤6*(k-4*v)+3*a-z+20*p-2*n₁+b+4*r-4194304 ∧
     0≤12*(k-4*v)-1*(1048576+o-e)-6*(Zz)+4*(a)-1*(j)-1*(z)+40*(p)-3*(n₁)+1*(b+4*r-4194304) ∧
     0≤6*(k-4*v)+4*a+2*d-4*z+22*p-2*n₁+(b+4*r-4194304) ∧
     0≤9*(k-4*v)-4*(Zz)+3*(a)+d-1*(z)+30*(p)-2*(n₁)+1*(b+4*r-4194304) ∧
     0≤6*(k-4*v)+2*a-z+20*p-n₁+3*v+(b+4*r-4194304) ∨
     Cp60.urg .quotient (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o E ∧
     0≤7*(k-4*v)-4*(1048576+o-e)-2*Zz+2*a+4*d-3*j+25*p-3*n₁+4*y+2*(u-y)∧0≤ k-4*v-2*Zz+a+2*d-z+6*p-2*n₁+4*y+2*(u-y) ∧
     (0≤41*(k-4*v)-8*(1048576+o-e)-39*Zz+8*a+19*d-5*j+6*z+137*p-14*n₁+6*y+3*(u-y) ∨
     0≤40*(k-4*v)-24*(1048576+o-e)+8*a+16*d-16*j+144*p-16*n₁+16*y+8*(u-y)+(b+4*r-4194304)) ∨
     Cp60.urg .logarithm (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b u e o E ∧
     0≤k-4*v-(1048576+o-e)+d+5*p-n₁+y+0)) ∨
   (2*P+j+1≤a+h ∧
    2*(1048576+o-e)+2*Zz≤4*k+P+d+14*p-16*v∧d≤fo ∧
    0≤6*(k-4*v)-4*(1048576+o-e)-2*Zz+a+11*d-4*j-z+28*p-6*n₁+3*P ∧
    (4*(u+y)≤ a+h-2*j+2*(fo-d)∨2*d+4*(u+y)≤2*P) ∧
    (2*(P+r)≤2*y+t-4∨4*(P+r)≤4*y+2*(h+t-o)-c-7) ∧
    (2097152-b-2*(fo-d)≤4*Zz∨524288-r-u≤Zz) ∧
    0≤4*(k-4*v)-(1048576+o-e)-4*Zz+a+3*d-j-z+14*p+P ∧
    0≤6*(k-4*v)-2*(1048576+o-e)-6*Zz+a+3*d-z+22*p+3*P ∧
    Cp60.uAV7 (k-4*v) (1048576+o-e) Zz a d j z p n₁ y r v b h P E u e o fo)):
  298743*1000000≤1000000*t+2436490*n₀+1218181*n₁-1087331*v-67688*z ∨
  301240*1000000≤1000000*t+2490636*n₀+1245221*n₁-1108016*v-63613*z ∨
  279735*1000000≤1000000*t+2157363*n₀+1078506*n₁-1072975*v-131578*z+63*E ∨
  283368*1000000≤1000000*t+2244772*n₀+1122289*n₁-1101832*v-109671*z+128*E ∨
  284377*1000000≤1000000*t+2280921*n₀+1140374*n₁-1126357*v-109203*z+126*E ∨
  284554*1000000≤1000000*t+2284487*n₀+1142110*n₁-1125920*v-108072*z+117*E ∨
  286577*1000000≤1000000*t+2316888*n₀+1158323*n₁-1124016*v-98910*z+129*E ∨
  295924*1000000≤1000000*t+2460846*n₀+1230349*n₁-1146553*v-75293*z+144*E ∨
  284623*1000000≤1000000*t+2276421*n₀+1138094*n₁-1113172*v-105408*z+125*E ∨
  297435*1000000≤1000000*t+2478426*n₀+1239127*n₁-1147673*v-72576*z+22780*E ∨
  295232*1000000≤1000000*t+2434298*n₀+1217079*n₁-1122903*v-74742*z+31034*E ∨
  278980*1000000≤1000000*t+2137647*n₀+1068663*n₁-1070781*v-129025*z+104*E ∨
  301308*1000000≤1000000*t+2521551*n₀+1260696*n₁-1162101*v-67279*z+146*E ∨
  293649*1000000≤1000000*t+2409906*n₀+1204858*n₁-1123419*v-78860*z+147*E ∨
  290284*1000000≤1000000*t+2355789*n₀+1177788*n₁-1116839*v-87874*z+139*E ∨
  290668*1000000≤1000000*t+2350477*n₀+1175133*n₁-1103560*v-85519*z+146*E ∨
  295453*1000000≤1000000*t+2446384*n₀+1223102*n₁-1143624*v-74742*z+147*E ∨
  289247*1000000≤1000000*t+2325379*n₀+1162566*n₁-1100485*v-89951*z+135*E ∨
  294290*1000000≤1000000*t+2418879*n₀+1209322*n₁-1118652*v-76475*z+30003*E ∨
  288782*1000000≤1000000*t+2336795*n₀+1168273*n₁-1114047*v-90374*z+119*E:=by
 have ee69:e≤2*t+c-5:=by
  rcases comp with h|h
  ·linarith only[h,m10,m12]
  ·linarith only[h,m12]
 have splitC:2*e-2*o-2*t+7-c≤0∨(e≤2*o+2*c-2∧e≤2*a+4*r):=by
  rcases comp with h1|h2
  ·left;linarith only[h1,m10]
  rcases pol with q1|q2
  ·left;linarith only[h2,q1,m11]
  exact Or.inr ⟨h2,q2⟩
 have splitF:b-t+a-2*c+4≤0∨b≤4*c-4:=by
  rw[quartic]
  rcases max_choice (t-a-4) (max (4*c-4) (h-a+2*c-2)) with w|w<;>rw[w]
  ·left;linarith only[m10]
  rcases max_choice (4*c-4) (h-a+2*c-2) with w|w<;>rw[w]
  ·exact Or.inr le_rfl
  ·left;linarith only[m9]
 have fu:b-t+a-4*c+4≤0:=by
  rcases splitF with f|f
  ·linarith only[f,m10]
  ·linarith only[f,m8]
 have ss:4*(a+r+fo-j-y-t)+2*o+c+7≤0:=by
  rcases plane with w|w
  ·linarith only[w,m12]
  ·linarith only[w,m8]
 by_contra fail
 push Not at fail
 obtain ⟨obj0,obj1,obj2,obj3,obj4,obj5,obj6,obj7,obj8,obj9,obj10,obj11,obj12,obj13,obj14,obj15,obj16,obj17,obj18,obj19⟩:=fail
 have pcH0:0≤E:=by clear * - ee;omega
 have pcH1:0≤z:=by clear * - nz;omega
 have pcH2:0≤t+(-1)*z:=by clear * - zt;omega
 have pcH3:0≤(-1)*z+a:=by clear * - za;omega
 have pcH4:0≤-1+(-2)*o+a+h:=by clear * - qa;omega
 have pcH5:0≤n₀:=by clear * - n0;omega
 have pcH6:0≤n₁:=by clear * - n1;omega
 have pcH7:0≤v:=by clear * - nv;omega
 have pcH8:0≤(-1)*p+n₀+n₁:=by clear * - parts;omega
 have pcH9:0≤p+(-1)*n₀+(-1)*n₁:=by clear * - parts;omega
 have pcH10:0≤u:=by clear * - m6;omega
 have pcH11:0≤y:=by clear * - y0;omega
 have pcH12:0≤t+(-1)*a:=by clear * - m8;omega
 have pcH13:0≤-2+t+(-1)*h:=by clear * - m9;omega
 have pcH14:0≤c:=by clear * - m10;omega
 have pcH15:0≤-5+2*t+(-1)*c+(-1)*k:=by clear * - m11;omega
 have pcH16:0≤-3+2*t+(-1)*c+(-2)*o:=by clear * - m12;omega
 have pcH17:0≤(-1)*o+j+2*y:=by clear * - m13;omega
 have pcH18:0≤o+(-1)*j+(-2)*y:=by clear * - m13;omega
 have pcH19:0≤-2097152+4*u+b+4*Zz:=by clear * - m14;omega
 have pcH20:0≤j+(-4)*u+(-2)*d:=by clear * - m15;omega
 have pcH21:0≤-524288+3*p+r+(-4)*v+k:=by clear * - m26;omega
 have pcH22:0≤-1048576+10*p+(-1)*o+(-1)*j+2*d+(-12)*v+(-2)*Zz+(-1)*z+a+3*k+e:=by clear * - m29;omega
 have pcH23:0≤2*u+d+(-1)*fo:=by clear * - den;omega
 have pcH24:0≤(-4)*r+b:=by clear * - ru;omega
 have pcH25:0≤318338000+(-1000)*t+1197*v+(-2600)*n₀+(-1300)*n₁:=by clear * - u1B;omega
 have pcH26:0≤287076999999+(-1000000)*t+1103801*v+96674*z+(-2294668)*n₀+(-1147192)*n₁:=by clear * - a4;omega
 have pcH27:0≤273664999999+(-1000000)*t+987960*v+163660*z+(-1978040)*n₀+(-988800)*n₁:=by clear * - eft;omega
 have pcH28:0≤282957999999+(-1000000)*t+1113741*v+115585*z+(-2231880)*n₀+(-1115773)*n₁:=by clear * - qat;omega
 have pcH30:(0≤-1788184255+t+66*v+2770*E+3288*z+2770*n₀+2770*n₁∨0≤293772671344+(-1000000)*t+1153087*v+81240*z+(-2438450)*n₀+(-1219161)*n₁):=by clear * - h26;omega
 have pcH31:0≤298742999999+(-1000000)*t+1087331*v+67688*z+(-2436490)*n₀+(-1218181)*n₁:=by clear * - obj0;omega
 have pcH32:0≤301239999999+(-1000000)*t+1108016*v+63613*z+(-2490636)*n₀+(-1245221)*n₁:=by clear * - obj1;omega
 have pcH34:0≤283367999999+(-1000000)*t+1101832*v+(-128)*E+109671*z+(-2244772)*n₀+(-1122289)*n₁:=by clear * - obj3;omega
 have pcH35:0≤284376999999+(-1000000)*t+1126357*v+(-126)*E+109203*z+(-2280921)*n₀+(-1140374)*n₁:=by clear * - obj4;omega
 have pcH36:0≤284553999999+(-1000000)*t+1125920*v+(-117)*E+108072*z+(-2284487)*n₀+(-1142110)*n₁:=by clear * - obj5;omega
 have pcH37:0≤286576999999+(-1000000)*t+1124016*v+(-129)*E+98910*z+(-2316888)*n₀+(-1158323)*n₁:=by clear * - obj6;omega
 have pcH38:0≤295923999999+(-1000000)*t+1146553*v+(-144)*E+75293*z+(-2460846)*n₀+(-1230349)*n₁:=by clear * - obj7;omega
 have pcH39:0≤284622999999+(-1000000)*t+1113172*v+(-125)*E+105408*z+(-2276421)*n₀+(-1138094)*n₁:=by clear * - obj8;omega
 have pcH40:0≤297434999999+(-1000000)*t+1147673*v+(-22780)*E+72576*z+(-2478426)*n₀+(-1239127)*n₁:=by clear * - obj9;omega
 have pcH41:0≤295231999999+(-1000000)*t+1122903*v+(-31034)*E+74742*z+(-2434298)*n₀+(-1217079)*n₁:=by clear * - obj10;omega
 have pcH42:0≤278979999999+(-1000000)*t+1070781*v+(-104)*E+129025*z+(-2137647)*n₀+(-1068663)*n₁:=by clear * - obj11;omega
 have pcH43:0≤301307999999+(-1000000)*t+1162101*v+(-146)*E+67279*z+(-2521551)*n₀+(-1260696)*n₁:=by clear * - obj12;omega
 have pcH46:0≤290667999999+(-1000000)*t+1103560*v+(-146)*E+85519*z+(-2350477)*n₀+(-1175133)*n₁:=by clear * - obj15;omega
 have pcH47:0≤295453*1000000-(1000000*t+2446384*n₀+1223102*n₁-1143624*v-74742*z+147*E)-1:=by clear * - obj16;omega
 have pcH49:0≤294289999999+(-1000000)*t+1118652*v+(-30003)*E+76475*z+(-2418879)*n₀+(-1209322)*n₁:=by clear * - obj18;omega
 have pcH50:0≤288781999999+(-1000000)*t+1114047*v+(-119)*E+90374*z+(-2336795)*n₀+(-1168273)*n₁:=by clear * - obj19;omega
 have pcH1767:0≤272065664359-(1000000*t+1924341*n₀+961526*n₁-961668*v-592*E-171022*z):=by clear * - eighthPrice;omega
 have pcH1778:0≤273474712386-(1000000*t+1980449*n₀+989979*n₁-989228*v+11*E-163876*z):=by clear * - eighthEF;omega
 have pcH1785:0≤285941199580-1000000*t+1098913*v+99221*z-2282276*n₀-1140995*n₁-95*E:=by clear * - nqFourPrice;omega
 have pcH1786:(0≤282982973653-1000000*t+1112974*v+110522*z-2228049*n₀-1113873*n₁-92*E∨0≤-1304178515+2796*z+2400*(n₀+n₁)-414*v+2398*E∨0≤-1304178516+2795*z+t+2400*(n₀+n₁)-414*v+2398*E):=nqNonflatPrice
 have pcH1780:0≤276108505676-(1000000*t+2062239*n₀+1030870*n₁-1026443*v+42*E-145541*z):=by clear * - haRootPrice;omega
 have pcH222:0≤4+(-1)*t+a+b:=by clear * - quartic;omega
 have pcH51:0≤-4+t+4*c+(-1)*b+(-1)*a:=by clear * - fu;omega
 have pcH52:0≤-7+4*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-4)*a:=by clear * - ss;omega
 have pcH53:0≤-5+2*t+c+(-1)*e:=by clear * - ee69;omega
 have pcH55:0≤4+(-4)*c+b:=by clear * - quartic;omega
 have pcH77:(0≤-4+t+(-1)*b+(-1)*a∨(0≤-4+4*c+(-1)*b∨0≤-2+2*c+(-1)*b+(-1)*a+h)):=by clear * - quartic;omega
 have pcH85:(0≤-4+t+o+(-1)*e∨0≤-2+2*c+2*o+(-1)*e):=by clear * - comp;omega
 have pcH86:(0≤k+(-1)*e∨0≤4*r+2*a+(-1)*e):=by clear * - pol;omega
 have pcH87:(0≤(-4)*r+(-2)*a+k∨0≤(-4)*r+(-2)*a+e):=by clear * - rev;omega
 have pcH88:(0≤-2+t+(-2)*r+2*j+2*y+(-2)*fo+(-2)*a∨0≤-7+2*t+(-1)*c+(-2)*o+(-4)*r+4*j+4*y+(-4)*fo+(-2)*a):=by clear * - plane;omega
 rcases branch with ⟨yh,m16,m17,gain,m20,jd,rows⟩ | ⟨m27,m28,df,m30,cross38,first,poles,p7b,paid47,cut⟩
 ·have m18:3*(1048576+o-e)+18*Zz+4*n₁≤18*k+4*a+6*d+60*p-72*v:=by
   linarith only[gain,le_max_left (4*n₁) (n₁+3*z)]
  have m19:3*(1048576+o-e)+18*Zz+(n₁+3*z)≤18*k+4*a+6*d+60*p-72*v:=by
   linarith only[gain,le_max_right (4*n₁) (n₁+3*z)]
  have pcH60:0≤3*j+(-2)*d+(-1)*a+(-1)*h:=by clear * - yh;omega
  have pcH61:0≤(-3)*j+2*d+a+h:=by clear * - yh;omega
  have pcH63:0≤(-2)*y+(-1)*d+fo:=by clear * - m16;omega
  have pcH64:0≤-1048576+(-2)*j+(-2)*y+2*Zz+e:=by clear * - m17;omega
  have pcH65:0≤-3145728+60*p+(-3)*o+6*d+(-72)*v+(-18)*Zz+(-4)*n₁+4*a+18*k+3*e:=by clear * - m18;omega
  have pcH67:0≤15*(k-4*v)-20*Zz+3*a+6*d+2*j-z+50*p-2*n₁:=by clear * - m20;omega
  have pcH68:0≤p+j+(-1)*d+(-1)*z:=by clear * - jd;omega
  rcases rows with (more|⟨cut,u0,u1,u2,u3,u4⟩)|⟨cut,u0,u1,u2,u3,u4⟩|⟨cut,u0,u1,alt⟩|⟨cut,u0⟩
  ·rcases more with (⟨cut,u0,u1,u2,u3,u4⟩|⟨cut,u0,u1,u2,u3,u4⟩)|⟨cut,u0,u1,u2,u3,u4⟩|⟨cut,u0,u1,u2,u3,u4⟩
   ·simp only [Cp60.urg,sub_add_cancel] at cut
    rcases cut with ⟨pcH74,pcH75,pcH76,pcH89,pcH605,ct_bonus66,ct_price77Df1⟩|⟨pcH75,pcH90,pcH91,pcH92,pcH606,ct_bonus66,ct_price77Df2⟩|⟨pcH93,pcH94,pcH856,ct_price77Df3⟩
    ·exact ujG.uDf1 ct_bonus66 (by linarith only[pcH20,pcH60,pcH61]) ct_price77Df1 pcH74 pcH76 pcH0 pcH11 pcH12 pcH13 pcH15 pcH19 pcH20 pcH222 pcH24 pcH34 pcH5 pcH51 pcH53 pcH64 pcH8 pcH85
    ·exact ujG.uDf2 ct_bonus66 (by linarith only[pcH20,pcH60,pcH61]) ct_price77Df2 pcH90 pcH91 pcH0 pcH11 pcH13 pcH15 pcH19 pcH20 pcH222 pcH24 pcH34 pcH4 pcH5 pcH51 pcH53 pcH64 pcH77 pcH8 pcH85
    ·exact ujG.uDf3 ct_price77Df3 pcH856 pcH93 pcH0 pcH10 pcH11 pcH15 pcH18 pcH19 pcH20 pcH24 pcH36 pcH5 pcH51 pcH52 pcH53 pcH60 pcH63 pcH64 pcH7 pcH77 pcH8
   ·have pcH71:0≤-1048576+31*p+(-1)*o+(-1)*j+4*d+(-33)*v+(-10)*Zz+(-3)*z+2*a+9*k+e:=by clear * - u0 u1 u2 u3 u4;omega
    simp only [Cp60.urg,Cp60.eighthParity76,sub_add_cancel] at cut
    rcases cut with ⟨pcH98,pcH99,pcH100,pcH101,pcH1766,ct_bonus68,ct_exc338,ct_pay258x7⟩|⟨pcH98,pcH102,pcH103,pcHbonusX,ct_price77Dfx⟩|⟨pcH102,pcH104,pcH105,pcH106,pcHbonusY,ct_bonus64,ct_ufk,ct_price77Dfy⟩
    ·exact ujG.uDfw ct_bonus68 (by linarith only[pcH20,pcH60,pcH61]) ct_exc338 ct_pay258x7 pcH98 pcH99 (by clear * - pcH1766 parts;omega) pcH12 pcH13 pcH15 pcH16 pcH17 pcH1767 pcH1778 pcH1780 pcH19 pcH20 pcH24 pcH5 pcH51 pcH52 pcH53 pcH63 pcH64 pcH7 pcH8 pcH85 pcH86 pcH87 pl77x0 pl77x1
    ·exact ujG.uDfx ct_price77Dfx pcH102 (by clear * - pcHbonusX;omega) pcH1 pcH15 pcH1767 pcH18 pcH19 pcH20 pcH21 pcH222 pcH4 pcH49 pcH5 pcH51 pcH53 pcH60 pcH64 pcH7 pcH8 pcH85
    ·exact ujG.uDfy ct_bonus64 ct_price77Dfy ct_ufk pcH102 pcH106 pcH12 pcH15 pcH17 pcH1767 pcH19 pcH20 pcH222 pcH49 pcH5 pcH51 pcH52 pcH53 pcH63 pcH64 pcH7 pcH8 pcH85 pcH86
   ·simp only [Cp60.urg,sub_add_cancel] at cut
    rcases cut with ⟨pcH112,pcH113,pcH114,pcHhaRoot,ct_price77Dgg⟩|⟨pcH115,pcH116,pcH117,pcH911,ct_price77Dgh⟩|⟨pcH118,pcH119,pcHhbRaw⟩
    ·exact ujG.uDgg ct_price77Dgg pcH112 pcH113 pcH114 pcH0 pcH11 pcH12 pcH15 pcH18 pcH19 pcH20 pcH21 pcH222 pcH34 pcH36 pcH37 pcH4 pcH5 pcH51 pcH52 pcH53 pcH60 pcH63 pcH7 pcH8 pcH85 pcH86
    ·exact ujG.uDgh ct_price77Dgh pcH115 pcH116 pcH117 pcH0 pcH11 pcH12 pcH15 pcH17 pcH1778 pcH1780 pcH18 pcH19 pcH20 pcH4 pcH42 pcH5 pcH51 pcH52 pcH53 pcH60 pcH63 pcH64 pcH7 pcH8 pcH85 pcH86
    ·exact ujG.uDgi (by linarith only[pcHhbRaw]) pcH0 pcH10 pcH118 pcH119 pcH15 pcH1767 pcH1778 pcH18 pcH19 pcH20 pcH21 pcH222 pcH5 pcH51 pcH53 pcH7 pcH8
   ·have pcH120:0≤-1048576+10*p+(-1)*o+(-3)*j+2*y+6*d+(-12)*v+(-2)*Zz+z+(-2)*n₁+a+3*k+e:=by clear * - u0 u1 u2 u3 u4;omega
    have pcH123:0≤-7340032+36*p+(-3)*o+8*r+5*y+2*d+b+(-40)*v+(-4)*z+(-13)*n₁+6*a+10*k+3*e:=by clear * - u0 u1 u2 u3 u4;omega
    simp only [Cp60.urg,sub_add_cancel] at cut
    rcases cut with ⟨pcH125,pcH126,pcH918⟩
    ·exact ujG.uDgj pcH0 pcH1 pcH11 pcH12 pcH120 pcH126 pcH14 pcH15 pcH18 pcH34 pcH36 pcH37 pcH42 pcH5 pcH52 pcH53 pcH63 pcH64 pcH7 pcH8 pcH85 pcH86 pcH918
  ·have pcH131:0≤-31457280+172*p+(-2)*o+28*r+(-6)*j+12*d+7*b+(-216)*v+(-12)*Zz+(-10)*z+18*a+54*k+2*e:=by clear * - u0 u1 u2 u3 u4;omega
   simp only [Cp60.urg,sub_add_cancel] at cut
   rcases cut with ⟨pcH132,pcH133,ct_price77Dfz⟩|⟨pcH134,pcH135⟩
   ·exact ujG.uDfz (by linarith only[pcH20,pcH60,pcH61]) ct_price77Dfz pcH131 pcH132 pcH133 pcH0 pcH12 pcH13 pcH15 pcH17 pcH20 pcH222 pcH30 pcH37 pcH49 pcH5 pcH51 pcH53 pcH64 pcH7 pcH8 pcH85
   ·exact ujG.uDf0 pcH0 pcH1 pcH12 pcH134 pcH135 pcH15 pcH17 pcH18 pcH19 pcH20 pcH24 pcH38 pcH40 pcH5 pcH51 pcH52 pcH53 pcH63 pcH64 pcH7 pcH8 pcH85 pcH87
  ·have pcH136:0≤-4194304+20*p+4*r+b+(-24)*v+(-1)*z+(-2)*n₁+3*a+6*k:=by clear * - u0 u1 u2 u3 u4;omega
   have pcH137:0≤-5242880+40*p+(-1)*o+4*r+(-1)*j+b+(-48)*v+(-6)*Zz+(-1)*z+(-3)*n₁+4*a+12*k+e:=by clear * - u0 u1 u2 u3 u4;omega
   have pcH138:0≤-4194304+22*p+4*r+2*d+b+(-24)*v+(-4)*z+(-2)*n₁+4*a+6*k:=by clear * - u0 u1 u2 u3 u4;omega
   have pcH139:0≤-4194304+30*p+4*r+d+b+(-36)*v+(-4)*Zz+(-1)*z+(-2)*n₁+3*a+9*k:=by clear * - u0 u1 u2 u3 u4;omega
   have pcH140:0≤-4194304+20*p+4*r+b+(-21)*v+(-1)*z+(-1)*n₁+2*a+6*k:=by clear * - u0 u1 u2 u3 u4;omega
   simp only [Cp60.urg,sub_add_cancel] at cut
   rcases cut with ⟨pcH141,pcH142,pcH143,pcH636⟩|⟨pcH144,pcH1914⟩|⟨pcH145,pcH904⟩|⟨pcH146,pcH147,pcH148,pcH149,extra76gZ,ct_bonus68,ct_price77Z,ct_extra76gZ⟩|⟨pcH146,pcH147,pcH150,pcH151,pcH152,pcH640,pcH1913,ct_extra76gZ⟩
   ·exact ujG.uDgW pcH0 pcH11 pcH12 pcH13 pcH137 pcH141 pcH142 pcH15 pcH18 pcH22 pcH24 pcH37 pcH4 pcH40 pcH43 pcH5 pcH51 pcH53 pcH61 pcH636 pcH64 pcH68 pcH8 pcH87
   ·exact ujG.uDgX pcH0 pcH1 pcH12 pcH13 pcH138 pcH14 pcH144 pcH15 pcH17 pcH1914 pcH22 pcH24 pcH37 pcH38 pcH5 pcH51 pcH52 pcH61 pcH63 pcH64 pcH8 pcH85
   ·exact ujG.uDgY pcH0 pcH1 pcH12 pcH13 pcH145 pcH15 pcH17 pcH19 pcH20 pcH22 pcH24 pcH30 pcH36 pcH41 pcH5 pcH51 pcH52 pcH53 pcH61 pcH63 pcH8 pcH85 pcH904
   ·exact ujG.uDgZ ct_bonus68 ct_extra76gZ ct_price77Z pcH147 pcH148 pcH0 pcH11 pcH12 pcH13 pcH15 pcH18 pcH37 pcH38 pcH5 pcH51 pcH61 pcH7 pcH8 pcH85 pcH87
   ·exact ujG.uDga (by linarith only[pcH20,pcH60,pcH61]) ct_extra76gZ pcH0 pcH11 pcH12 pcH13 pcH146 pcH147 pcH15 pcH150 pcH151 pcH152 pcH17 pcH30 pcH37 pcH38 pcH41 pcH5 pcH51 pcH53 pcH61 pcH64 pcH640 pcH7 pcH8 pcH85 pcH87
  ·have pcH154:0≤6*p+2*y+2*u+2*d+(-4)*v+(-2)*Zz+(-1)*z+(-2)*n₁+a+k:=by clear * - u0 u1;omega
   simp only [Cp60.urg,sub_add_cancel] at cut
   rcases cut with ⟨pcH156,pcH157⟩|⟨pcH156,pcH157⟩|pcH158|pcH158|pcH159
   ·exact ujG.uDgb pcH0 pcH12 pcH14 pcH15 pcH154 pcH156 pcH157 pcH17 pcH18 pcH19 pcH20 pcH37 pcH38 pcH5 pcH50 pcH51 pcH52 pcH53 pcH63 pcH64 pcH8 pcH85 pcH86
   ·exact ujG.uDgc pcH0 pcH12 pcH14 pcH15 pcH154 pcH156 pcH157 pcH17 pcH18 pcH19 pcH20 pcH37 pcH38 pcH5 pcH50 pcH51 pcH52 pcH53 pcH63 pcH64 pcH8 pcH85 pcH86
   ·exact ujG.uDgd pcH0 pcH1 pcH12 pcH13 pcH15 pcH154 pcH158 pcH18 pcH19 pcH20 pcH27 pcH46 pcH5 pcH50 pcH51 pcH53 pcH61 pcH8
   ·exact ujG.uDge pcH0 pcH1 pcH12 pcH13 pcH15 pcH154 pcH158 pcH18 pcH19 pcH20 pcH27 pcH46 pcH5 pcH50 pcH51 pcH53 pcH61 pcH8
   ·exact ujG.uDgf pcH12 pcH14 pcH15 pcH154 pcH159 pcH18 pcH19 pcH20 pcH21 pcH27 pcH4 pcH5 pcH51 pcH53 pcH6 pcH60 pcH64 pcH7 pcH8
  ·have pcH160:0≤-1048576+5*p+(-1)*o+y+d+(-4)*v+(-1)*n₁+k+e:=by clear * - u0;omega
   simp only [Cp60.urg,sub_add_cancel] at cut
   obtain ⟨pcH161,extra76f4⟩:=cut
   exact ujG.uDf4 (by linarith only[extra76f4]) pcH0 pcH10 pcH11 pcH14 pcH15 pcH160 pcH161 pcH1785 pcH18 pcH20 pcH21 pcH3 pcH40 pcH43 pcH5 pcH52 pcH53 pcH63 pcH7 pcH8 pcH85
 ·have bb:4*(P+r-y-t)+2*o+c+11≤0:=by
   rcases first with w|w
   ·clear * - w m12;omega
   ·clear * - w m9;omega
  have pcH162:0≤-11+4*t+(-1)*c+(-2)*o+(-4)*r+4*y+(-4)*P:=by clear * - bb;omega
  have pcH163:0≤-1+(-1)*j+(-2)*P+a+h:=by clear * - m27;omega
  have pcH164:0≤-2097152+14*p+(-2)*o+d+P+(-16)*v+(-2)*Zz+4*k+2*e:=by clear * - m28;omega
  have pcH165:0≤(-1)*d+fo:=by clear * - df;omega
  have pcH166:0≤-4194304+28*p+(-4)*o+(-4)*j+11*d+3*P+(-24)*v+(-2)*Zz+(-1)*z+(-6)*n₁+a+6*k+4*e:=by clear * - m30;omega
  have pcH168:(0≤2*y+t-4-2*(P+r)∨0≤4*y+2*(h+t-o)-c-7-4*P-4*r):=by clear * - first;omega
  have pcH169:(0≤-2097152+(-2)*d+2*fo+b+4*Zz∨0≤-524288+r+u+Zz):=by clear * - poles;omega
  have pcH170:0≤-1048576+14*p+(-1)*o+(-1)*j+3*d+P+(-16)*v+(-4)*Zz+(-1)*z+a+4*k+e:=by clear * - p7b;omega
  have pcH171:0≤-2097152+22*p+(-2)*o+3*d+3*P+(-24)*v+(-6)*Zz+(-1)*z+a+6*k+2*e:=by clear * - paid47;omega
  simp only [Cp60.uAV7,sub_add_cancel] at cut
  rcases cut with pcH172|⟨pcH173,pcH174,pcH175,pcH863,pcH1911,ct_price77Df6,ct_bonus65⟩|pcH176|⟨pcH178,pcH179,pcH612,extra76f8⟩|⟨pcH177,extra76f9⟩|⟨pcH181,pcH614,extra76f8⟩|⟨pcH178,pcH180,pcH615⟩|⟨pcH183,pcH185,pcH186,pcH616,extra76gC,ct_price77DgC⟩|⟨pcH183,pcH184,extra76gD,ct_price77DgD⟩|⟨pcH187,pcH188,pcH189,pcH618,ct_price77DgE⟩|⟨pcH193,pcH194,pcH196,pcH197,pcH878,b76gF,b76gFHigh,ct_payoff,extraV76⟩|⟨pcH190,pcH191,pcH192,pcH620⟩|⟨pcH193,pcH194,pcH195,pcH196,pcH891,b76gH,b76gHHigh,ct_price77DgH⟩|⟨pcH198,pcH197⟩|⟨pcH198,pcH188,pcH623,ct_price77DgJ⟩|⟨pcH199,ct_ufk⟩|⟨pcH200,b76gL,ct_price77L,ct_b76gL⟩|⟨pcH201,pcH202,ct_price77DgM⟩|⟨pcH201,pcH203,pcH204,pcH627,extra76gN⟩|⟨pcH201,pcH206,pcH207,pcH628⟩|⟨pcH208,pcH629,ct_price77DgP14,ct_price77DgP1,ct_price77DgP13,ct_price77DgP17⟩|⟨pcH209,pcH210,pcH214,pcH630,ct_bonus68,ct_price77DgQ⟩|⟨pcH209,pcH210,pcH211,extra76gR,ct_price77DgR⟩|⟨pcH206,pcH210,pcH213,pcH632,pcH1912,ct_price77DgS⟩|⟨pcH215,pcH216,pcH217,pcH901,extra76gT,ct_price77DgT⟩|⟨pcH218,pcH219,pcH220⟩|pcH221
  ·exact ujG.uDf5 pcH0 pcH10 pcH13 pcH15 pcH162 pcH163 pcH165 pcH172 pcH18 pcH20 pcH24 pcH3 pcH38 pcH40 pcH5 pcH51 pcH52 pcH7 pcH8
  ·exact ujG.uDf6 ct_bonus65 ct_price77Df6 pcH174 pcH175 pcH0 pcH12 pcH13 pcH15 pcH162 pcH163 pcH169 pcH170 pcH1785 pcH18 pcH19 pcH20 pcH21 pcH34 pcH5 pcH51 pcH52 pcH53 pcH8 pcH85 pcH86
  ·exact ujG.uDf7 pcH0 pcH12 pcH13 pcH14 pcH15 pcH162 pcH163 pcH166 pcH169 pcH170 pcH176 pcH18 pcH19 pcH20 pcH21 pcH26 pcH34 pcH37 pcH5 pcH50 pcH51 pcH52 pcH53 pcH7 pcH8 pcH85 pcH86
  ·exact ujG.uDf8 (by linarith only[extra76f8]) pcH0 pcH12 pcH13 pcH15 pcH162 pcH163 pcH178 pcH18 pcH182 pcH19 pcH2 pcH20 pcH21 pcH5 pcH50 pcH51 pcH6 pcH612 pcH7 pcH8 pcH85 pcH86
  ·exact ujG.uDf9 (by linarith only[extra76f9]) pcH11 pcH12 pcH13 pcH14 pcH15 pcH163 pcH166 pcH170 pcH18 pcH19 pcH2 pcH20 pcH21 pcH212 pcH23 pcH5 pcH51 pcH52 pcH53 pcH6 pcH8 pcH85
  ·exact ujG.uDgA (by linarith only[extra76f8]) pcH0 pcH12 pcH13 pcH15 pcH162 pcH163 pcH165 pcH1785 pcH18 pcH19 pcH2 pcH20 pcH21 pcH5 pcH51 pcH52 pcH6 pcH614 pcH8 pcH85 pcH86
  ·exact ujG.uDgB pcH0 pcH11 pcH12 pcH13 pcH15 pcH16 pcH162 pcH163 pcH166 pcH170 pcH178 pcH18 pcH19 pcH20 pcH21 pcH27 pcH34 pcH5 pcH51 pcH52 pcH53 pcH615 pcH8
  ·exact ujG.uDgC ct_price77DgC (by linarith only[extra76gC]) pcH616 pcH12 pcH13 pcH15 pcH162 pcH163 pcH1785 pcH18 pcH182 pcH19 pcH2 pcH20 pcH21 pcH49 pcH5 pcH51 pcH6 pcH7 pcH8 pcH85 pcH86
  ·exact ujG.uDgD ct_price77DgD pcH183 pcH184 pcH0 pcH12 pcH13 pcH15 pcH162 pcH163 pcH166 pcH18 pcH19 pcH20 pcH21 pcH222 pcH23 pcH39 pcH5 pcH51 pcH52 pcH53 pcH8 pcH85 pcH86
  ·exact ujG.uDgE ct_price77DgE pcH187 pcH189 pcH618 pcH11 pcH12 pcH13 pcH15 pcH162 pcH163 pcH170 pcH1785 pcH18 pcH19 pcH20 pcH21 pcH23 pcH49 pcH5 pcH51 pcH52 pcH53 pcH8 pcH85 pcH86 uADBB
  ·exact ujG.uDgF ct_payoff extraV76 (by linarith only[b76gF]) (by linarith only[b76gFHigh]) pcH196 pcH0 pcH12 pcH13 pcH15 pcH162 pcH163 pcH165 pcH18 pcH19 pcH20 pcH21 pcH34 pcH5 pcH51 pcH52 pcH7 pcH8 pcH85 pcH86 uADBB
  ·exact ujG.uDgG pcH12 pcH13 pcH15 pcH162 pcH163 pcH165 pcH18 pcH19 pcH190 pcH191 pcH192 pcH2 pcH20 pcH212 pcH5 pcH50 pcH51 pcH52 pcH6 pcH620 pcH8 pcH85 pcH86
  ·exact ujG.uDgH ct_price77DgH (by linarith only[b76gHHigh]) pcH195 pcH196 pcH891 pcH0 pcH11 pcH12 pcH13 pcH15 pcH162 pcH163 pcH1785 pcH18 pcH19 pcH20 pcH21 pcH5 pcH51 pcH7 pcH8 pcH85 pcH86 uADBB
  ·exact ujG.uDgI pcH0 pcH12 pcH13 pcH15 pcH162 pcH163 pcH166 pcH170 pcH18 pcH19 pcH197 pcH198 pcH20 pcH21 pcH34 pcH42 pcH5 pcH51 pcH6 pcH7 pcH8 pcH85 pcH86
  ·exact ujG.uDgJ ct_price77DgJ pcH198 pcH623 pcH0 pcH12 pcH13 pcH15 pcH162 pcH163 pcH169 pcH170 pcH18 pcH19 pcH2 pcH20 pcH21 pcH222 pcH23 pcH5 pcH50 pcH51 pcH52 pcH53 pcH8 pcH85 pcH86
  ·exact ujG.uDgK ct_ufk pcH0 pcH12 pcH13 pcH15 pcH162 pcH163 pcH165 pcH166 pcH169 pcH170 pcH1785 pcH18 pcH19 pcH199 pcH20 pcH21 pcH5 pcH50 pcH51 pcH52 pcH53 pcH8 pcH85 rear77
  ·exact ujG.uDgL ct_b76gL ct_price77L pcH13 pcH15 pcH162 pcH163 pcH165 pcH166 pcH169 pcH1780 pcH1785 pcH18 pcH182 pcH19 pcH20 pcH21 pcH49 pcH5 pcH51 pcH52 pcH53 pcH6 pcH7 pcH77 pcH8 pcH86
  ·exact ujG.uDgM ct_price77DgM pcH201 pcH202 pcH11 pcH12 pcH13 pcH15 pcH162 pcH163 pcH165 pcH169 pcH170 pcH18 pcH19 pcH20 pcH21 pcH5 pcH51 pcH53 pcH6 pcH7 pcH8 pcH85 pcH86 pcH88 uADBB
  ·exact ujG.uDgN (by linarith only[extra76gN]) pcH11 pcH12 pcH13 pcH15 pcH162 pcH163 pcH165 pcH18 pcH19 pcH20 pcH201 pcH203 pcH204 pcH21 pcH23 pcH26 pcH5 pcH50 pcH51 pcH52 pcH6 pcH627 pcH7 pcH8 pcH85 pcH86
  ·exact ujG.uDgO pcH0 pcH12 pcH13 pcH15 pcH16 pcH162 pcH163 pcH18 pcH19 pcH20 pcH21 pcH34 pcH42 pcH5 pcH51 pcH6 pcH628 pcH7 pcH8
  ·exact ujG.uDgP ct_price77DgP1 ct_price77DgP13 ct_price77DgP14 ct_price77DgP17 pcH629 pcH12 pcH13 pcH15 pcH162 pcH163 pcH165 pcH18 pcH182 pcH19 pcH20 pcH21 pcH49 pcH5 pcH51 pcH52 pcH6 pcH7 pcH8 pcH85 pcH86
  ·exact ujG.uDgQ ct_bonus68 ct_price77DgQ pcH210 pcH630 pcH0 pcH11 pcH12 pcH13 pcH15 pcH16 pcH162 pcH163 pcH165 pcH18 pcH19 pcH20 pcH21 pcH34 pcH5 pcH51 pcH52 pcH8 pcH86 uADBB
  ·exact ujG.uDgR ct_price77DgR pcH209 pcH0 pcH12 pcH13 pcH15 pcH162 pcH163 pcH1785 pcH18 pcH19 pcH20 pcH21 pcH212 pcH23 pcH5 pcH51 pcH52 pcH53 pcH6 pcH8 pcH85 pcH86
  ·exact ujG.uDgS ct_price77DgS pcH210 pcH632 pcH12 pcH13 pcH15 pcH16 pcH162 pcH163 pcH170 pcH18 pcH19 pcH20 pcH21 pcH23 pcH5 pcH51 pcH52 pcH53 pcH6 pcH8 pcH86 rear77
  ·exact ujG.uDgT ct_price77DgT pcH216 pcH217 pcH901 pcH0 pcH12 pcH13 pcH15 pcH162 pcH163 pcH169 pcH1785 pcH18 pcH182 pcH19 pcH20 pcH21 pcH49 pcH5 pcH51 pcH52 pcH53 pcH6 pcH8 pcH85 pcH86
  ·exact ujG.uDgU pcH0 pcH12 pcH13 pcH15 pcH16 pcH162 pcH163 pcH166 pcH169 pcH18 pcH19 pcH20 pcH218 pcH219 pcH220 pcH36 pcH37 pcH39 pcH5 pcH51 pcH52 pcH53 pcH7 pcH8 pcH85 pcH86
  ·exact ujG.uDgV pcH0 pcH10 pcH12 pcH13 pcH14 pcH15 pcH162 pcH163 pcH165 pcH166 pcH170 pcH171 pcH18 pcH19 pcH2 pcH20 pcH21 pcH221 pcH32 pcH41 pcH5 pcH51 pcH52 pcH8 pcH85 pcH86
end
end ProximityPrize.SubmissionBinaryLower.ubQ
section ProofsCompanionGather63
section UnitCompanionCharge68
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open scoped Classical BigOperators
open ucs
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee exc:ℤ}
def ufQ (c:Tag) (flag flat pure:Bool) (k l s a d o z i b yy P R H T v w fee Pay:ℤ):ℤ:=match c with
 | .four => if flag then 10*k-7*s+7*a+4*d-2*o-15*z+46*i-27*b+7*R+34*H+2*v else 0
 | .eight => 8*k-1*l-8*s+3*a+9*d-4*o-5*z+31*i-17*b+2*R+24*H
 | .ha => 0
 | .hb => 2*k-1*l-2*s-1*a+2*d+2*o+12*i-5*b+7*yy-2*R+5*H+3*v
 | .eb => 0
 | .pb => 11*k+3*a+2*d+1*o-2*z+51*i-15*b+2*H-1*T+8*v
 | .qa => 0
 | .qb => 0
 | .lg => 0
 | .nq => if flat then (if pure then 38*k-21*l-43*s+17*a-10*d+24*o-17*z+130*i-8*b+38*P-31*R+21*H+32*w else 7*k-4*l-6*s+2*a-1*d+4*o-2*z+33*i-9*b+7*P-6*R+9*H+2*T+7*w+1*Pay) else 4*k-1*l+2*a+2*o-2*z+22*i-6*b+4*P-1*R+8*H+6*T+1*w+3*Pay
 | .nr => if flat then 21*k-4*l-24*s+4*a+11*d-4*z+74*i-8*b+8*yy+3*P-2*R+4*v else 0
 | _ => 0

theorem uArX {c:Tag} {flag active flat pure:Bool} {Pay:ℤ} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:ulN c flag active (k+4*H) o l a g yy R T v w fee)
    (local66:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1)
    (common:c.zero=false→d+2*min g g₁≤P) (root:u2s c flat R T Pay ∧ (c=.nq→u0s flat pure R T Pay))
    (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc):
    0 ≤ ufQ c flag flat pure k l s a d o (a%2) i b yy P R H T v w fee Pay := by
  have pole0:e=1→i=0→a=1→h=0→m≤1:=by
   intro en iz an hn
   by_contra! hm
   exact (not_le.mpr hm) (local66 en iz an 0 (by clear * - hn;omega) (by omega))

  cases c with
  | nq =>
    have site68:=root.2 rfl
    cases flat
    ·exact uDBe r p exc exc0 exc1 Pay site68 (common rfl) pole0
    simp only [u0s,ite_true] at site68
    cases pure
    ·exact uDBd r p exc exc0 exc1 Pay site68.1 site68.2 (common rfl) local66 pole0
    ·exact uBCm r p exc exc0 exc1 site68.2 (common rfl) local66 pole0
  | eb => exact le_refl (0:ℤ)
  | pb => exact r68pb r p
  | lg => exact le_refl (0:ℤ)
  | hb => exact r68hb r p
  | qb => exact le_refl (0:ℤ)
  | eight => exact uAkr r p det0
  | four =>
    cases flag
    ·exact le_refl (0:ℤ)
    ·exact uDBf r p det0
  | ha => exact le_refl (0:ℤ)
  | qa => exact le_refl (0:ℤ)
  | nr =>
    cases flat
    ·exact le_refl (0:ℤ)
    ·exact u5H r p (root.1 rfl) (common rfl) local66
  | _ => exact le_refl (0:ℤ)

theorem uCMe {F:Type} (c:Tag) (flag flat pure:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee Pay:F→ℤ):
    (∑ x∈set,ufQ c flag flat pure (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (Pay x))=
    ufQ c flag flat pure (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,Pay x):=by
  cases c<;>cases flag<;>cases flat<;>cases pure<;>simp only[ufQ,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem uCMd (c:Tag) (flag flat pure:Bool) (k l s a d o z i b yy P R H T v w fee Pay j V₀ W₀ F₀ E₀:ℤ)
    (r:0≤ufQ c flag flat pure k l s a d o z i b yy P R H T v w fee Pay) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀) (ff:fee≤F₀) (ef:Pay≤E₀):
    0≤ufQ c flag flat pure k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀:=by
  cases c<;>cases flag<;>cases flat<;>cases pure<;>simp only[ufQ,Bool.false_eq_true,ite_false,ite_true] at *<;>omega

end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionCharge68

section UnitCompanionGather63
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxHeartbeats 1200000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}

theorem uDBb (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    {flag active:Bool} (det0:ulN .eight flag active (k+4*H) o l a g yy R T v w fee):
    0≤k+2*d+3*i+T:=by
 have tp:=r.tp
 by_cases pos:0≤d
 ·omega
 have vals:d= -1 ∧ o= -1 ∧ i=1 ∧ e=1 ∧ a=0 ∧ y=1:=by
  have se:=r.data.site
  have an:=r.data.leading
  have hn:=r.data.middle
  have eq:=r.data.factor
  have so:=r.data.source
  have ss:=r.data.second_source
  have fo:=r.data.second_factor
  omega
 have gp:0<g:=by
  have gy:=(r.node vals.2.2.2.1).1
  split at gy <;>omega
 have yr:yy=0:=r.red.resolve_left (ne_of_gt gp)
 obtain ⟨xr,_,_,zr,eq,_,_,ez,_,_,pick⟩:=r.raw.atPlace
 have pt:=pick.old rfl
 simp only [Tag.route,Route.point] at pt
 obtain ⟨_,_,_,z₀,_,_,_,ez₀,info⟩:=det0
 simp only [unC] at info
 have cong:z₀%4=0:=info.2.1
 have k4:k%4=0:=by omega
 have t4:T%4=3:=by omega
 omega

end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
def ufP (c:Tag) (flag:Bool) (k l s a d o z i b yy P R H T v w fee:ℤ):ℤ:=match c with
 | .ea => 2*k-l-d+o+6*i-R+2*H+v+2*w
 | .eight => 4*k-2*l-s+a+d-o-4*z+17*i-8*b+R+4*H
 | .four => if flag then 3*k-l+9*i-R+v+4*fee else 2*k-s+a+d+6*i+v
 | .ha => if flag then 2*k-2*l+a-z+10*i-b+4*fee else k-l+a+2*d-o-z+4*i+4*yy+2*v
 | .hb => 2*k-l-s+a-3*z+9*i+2*yy+H+v
 | .nq => 5*k-2*l-4*s+a+o-z+18*i-4*b+2*P+2*w
 | .pb => k+a-d+2*o-z+4*i-2*T+2*v
 | .qa => k-d+o+2*z+3*i-2*b+T
 | .qb => 2*k-l+a+2*d-o-z+9*i-3*b+4*yy+T+2*v
 | .tilt => 3*k-2*l+4*a+12*d-6*o-6*z+12*i
 | _ => 0

theorem uArS {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:ulN c flag active (k+4*H) o l a g yy R T v w fee):
    0 ≤ ufP c flag k l s a d o (a%2) i b yy P R H T v w fee := by
  cases c with
  | ea => exact r63ea r p
  | eight => exact uAHV r p
  | four =>
    cases flag
    ·exact uDBP r p det0
    ·exact uDBO r p det0
  | ha =>
    cases flag
    ·exact r63haX r p det0
    ·exact r63haU r p det0
  | hb => exact r63hb r p
  | nq => exact r63nq r p
  | pb => exact r63pb r p
  | qa => exact r63qa r p
  | qb => exact r63qb r p
  | tilt => exact uDBQ r p
  | _ => exact le_refl (0:ℤ)

variable {exc:ℤ}
theorem r64ns (r:Cell .ns o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):
 0≤k-2*d+o+a%2+2*i+T:=by
 obtain ⟨x₀,y₀,u₀,z₀,_,_,hu,_,_,_,pick⟩:=r.raw.atPlace
 have ht:=r.tp
 have site:=r.data.site
 have fac:=r.data.second_factor
 have src:=r.data.second_source
 have ke:=r.ke
 have even:u₀%2=0:=(show Half (g-yy) (R-T) x₀ y₀ u₀ z₀ from pick.new).e
 omega
def ufT (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc:ℤ):ℤ:=match c with
 | .eight => if active then
     (if flag then 2*k-1*l-1*s+1*d+6*i+2*yy-1*R+1*w+4*fee
      else 2*k-2*l+1*s-1*a+1*d-1*z+8*i+2*yy-1*R+1*w)
    else 7*k-9*s+2*a+3*d-2*z+24*i-8*b+1*R+2*H
 | .pb => k+a+3*i-2*T+2*v+2*o-4*d
 | .ea => 2*k-1*l-2*d+1*o+6*i-1*R+2*H+1*v+2*w
 | .eb => 1*k+1*a+1*d+1*z+1*i+1*v
 | .hb => 2*k-1*l-1*s+1*a-3*z+9*i-1*b+2*yy+1*H+1*v
 | .nr => 17*k-3*l-19*s+4*a+7*d+1*o-4*z+60*i-8*b+8*yy+1*P-1*R+4*v
 | .nq => 8*k-3*l-8*s+2*a+2*d+1*o-2*z+28*i+4*P-2*R+2*w+2*exc
 | .qa => 2*k+1*a+3*z+6*i-4*b+2*T
 | .ns => k-2*d+o+z+2*i+T
 | .ha => if flag then 0 else 2*k-1*l+1*z+8*i-1*b+4*yy+1*T+2*v
 | .four => if flag then 2*k-2*s+2*a+1*d-2*z+8*i-8*b+2*R else 3*k+2*a-4*z+12*i+2*v
 | _ => 0
theorem uArT {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:ulN c flag active (k+4*H) o l a g yy R T v w fee)
    (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc):
    0 ≤ ufT c flag active k l s a d o (a%2) i b yy P R H T v w fee exc := by
  cases c with
  | eight =>
    cases active
    ·exact uBCf r p det0
    cases flag
    ·exact uBCe r p det0
    ·exact uDBR r p det0
  | pb => exact r64pb r p
  | ea => exact r64ea r p
  | eb => exact r64eb r p
  | hb => exact r64hb r p
  | nr => exact r64nr r p
  | nq => exact r64nq r p exc exc0 exc1
  | qa => exact r64qa r p
  | ns => exact r64ns r
  | ha =>
    cases flag
    ·exact r64haX r p det0
    ·exact le_refl (0:ℤ)
  | four =>
    cases flag
    ·exact uDBT r p det0
    ·exact uDBS r p det0
  | _ => exact le_refl (0:ℤ)

def ufK (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc:ℤ):ℤ:=match c with
 | .hb => 2*k-1*l-1*s+1*a+2*d-1*o-2*z+8*i-3*b+2*yy+1*H+1*v
 | .qb => 1*k-1*l+1*o-2*z+5*i+2*yy-1*R+1*v
 | .tilt => 2*k-2*l+1*a-1*z+10*i-2*b+2*w
 | .ea => 2*k-1*l-1*s+1*z+7*i-1*b-1*R+2*H+2*w
 | .eb => 1*k-1*s+1*d+2*z+1*i
 | .qa => 2*k-1*l+1*a+2*d-1*o+9*i-3*b+4*yy+1*T+2*v
 | .nr => 74*k-8*l-92*s+24*a+38*d+6*o-24*z+265*i-56*b+50*yy-3*R+25*v
 | .ns => 2*k-1*l-2*s+1*o+8*i+2*P
 | .ha => if flag then 0 else 3*k-1*l-3*s+1*a+2*d+10*i+4*yy+2*v
 | .nq => 7*k-3*l-6*s+1*a+3*d-1*z+25*i-1*b+3*P-2*R+2*w
 | .four => if flag then 4*k-1*s+2*a+2*d-1*o-2*z+14*i-4*b+1*R+1*H+2*v else 1*k-1*s+1*a-3*z+6*i-4*b+1*R+2*H
 | .eight => 4*k-2*l-1*s+2*a-3*d-5*z+17*i-8*b+1*R+1*H
 | _ => 0
theorem uz8 {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:ulN c flag active (k+4*H) o l a g yy R T v w fee)
    (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc):
    0 ≤ ufK c flag active k l s a d o (a%2) i b yy P R H T v w fee exc := by
  cases c with
  | hb => exact r65hb r p
  | qb => exact r65qb r p
  | tilt => exact uDBW r p
  | ea => exact r65ea r p
  | eb => exact r65eb r p
  | qa => exact r65qa r p
  | nr => exact r65nr r p
  | ns => exact r65ns r p
  | ha =>
    cases flag
    ·exact r65haX r p det0
    ·exact le_refl (0:ℤ)
  | nq => exact r65nq r p exc exc0 exc1
  | four =>
    cases flag
    ·exact uDBV r p det0
    ·exact uDBU r p det0
  | eight => exact uBCg r p det0
  | _ => exact le_refl (0:ℤ)

def ufb (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc:ℤ):ℤ:=match c with
 | .four => if flag then 1*k-1*s+1*a-2*z+5*i-4*b+1*R+1*H else 3*k-1*l+1*a-1*d-3*z+12*i+1*H+1*v
 | .ha => if flag then 0 else 1*k-1*l+1*a+6*d-2*o+7*i+2*yy+1*v
 | .ea => 3*k-2*s+1*a+2*d-1*o+9*i+1*H+2*v
 | .eb => 1*k+1*d+2*z+3*i-2*b+1*v
 | .pb => 3*k+3*a-4*d+6*o-9*z+18*i-6*T+6*v
 | .nr => 161*k-26*l-188*s+42*a+86*d-42*z+568*i-68*b+68*yy+18*P-6*R+34*v
 | .nq => 16*k-6*l-16*s+4*a+6*d+1*o-4*z+57*i-1*b+8*P-4*R+1*H+4*w+1*exc
 | .eight => 7*k-2*l-5*s+2*a+3*d-2*o-2*z+24*i-8*b+1*R+2*H
 | _ => 0

theorem uASW {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:ulN c flag active (k+4*H) o l a g yy R T v w fee)
    (local66:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1)
    (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc):
    0 ≤ ufb c flag active k l s a d o (a%2) i b yy P R H T v w fee exc := by
  have pole0:e=1→i=0→a=1→h=0→m≤1:=by
   intro en iz an hn
   by_contra! hm
   exact (not_le.mpr hm) (local66 en iz an 0 (by clear * - hn;omega) (by omega))
  have pole4:e=1→i=0→a=1→h=4→m≤2:=by
   intro en iz an hn
   by_contra! hm
   have le:=local66 en iz an 1 (by clear * - hn;omega) (by omega)
   clear * - le hm;omega
  cases c with
  | four =>
    cases flag
    ·exact uDBY r p det0
    ·exact uDBX r p det0
  | ha =>
    cases flag
    ·exact r66haX r p det0
    ·exact le_refl (0:ℤ)
  | ea => exact r66ea r p
  | eb => exact r66eb r p
  | pb => exact r66pb r p
  | nr => exact r66nr r p pole4
  | nq => exact r66nq r p pole0 exc exc0 exc1
  | eight => exact uBCj r p
  | _ => exact le_refl (0:ℤ)

def ufp (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc:ℤ):ℤ:=match c with
 | .eight => 7*k-5*l+1*s+2*a+3*d-5*o-4*z+26*i-8*b+1*R+4*H
 | .ha => if flag then 0 else 3*k-5*s+1*a+3*d+1*o+12*i+2*yy+1*v
 | .pb => 1*k+2*o+4*i-2*T+2*v
 | _ => 0

theorem uArU {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:ulN c flag active (k+4*H) o l a g yy R T v w fee)
    (local66:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1)
    (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc):
    0 ≤ ufp c flag active k l s a d o (a%2) i b yy P R H T v w fee exc := by
  cases c with
  | ha =>
    cases flag
    ·exact uBCi r p det0
    ·exact le_refl (0:ℤ)
  | pb => exact r66bpb r p
  | eight => exact uBCh r p
  | _ => exact le_refl (0:ℤ)

def ufh (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc:ℤ):ℤ:=match c with
 | .eight => 1*k+2*d+3*i+1*T
 | .ha => if flag then 0 else 3*k-5*s+3*a+6*d-1*o-4*z+15*i-3*b+5*yy-1*R+7*H+2*v+2*w
 | .pb => 10*k+1*s+1*a-3*d+18*o-1*z+42*i-3*b+1*yy+10*H-18*T+19*v
 | _ => 0

theorem uArW {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:ulN c flag active (k+4*H) o l a g yy R T v w fee)
    (local66:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1)
    (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc):
    0 ≤ ufh c flag active k l s a d o (a%2) i b yy P R H T v w fee exc := by
  cases c with
  | ha =>
    cases flag
    ·exact uDBc r p det0
    ·exact le_refl (0:ℤ)
  | pb => exact r67bpb r p
  | eight => simpa only [ufh,one_mul] using uDBb r det0
  | _ => exact le_refl (0:ℤ)

end

section
open scoped Classical BigOperators
open Polynomial ubl ubY ucB ucP ucs
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400

theorem uCMQ {F:Type} (c:Tag) (flag:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee:F→ℤ):
    (∑ x∈set,ufP c flag (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x))=
    ufP c flag (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x):=by
  cases c<;>cases flag<;>simp only[ufP,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem uCMP (c:Tag) (flag:Bool) (k l s a d o z i b yy P R H T v w fee j V₀ W₀ F₀:ℤ)
    (r:0≤ufP c flag k l s a d o z i b yy P R H T v w fee) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀) (ff:fee≤F₀):
    0≤ufP c flag k l s a d o z j b yy P R H T V₀ W₀ F₀:=by
  cases c<;>cases flag<;>simp only[ufP,Bool.false_eq_true,ite_false,ite_true] at *<;>omega

theorem uCMS {F:Type} (c:Tag) (flag active:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee exc:F→ℤ):
    (∑ x∈set,ufT c flag active (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (exc x))=
    ufT c flag active (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,exc x):=by
  cases c<;>cases flag<;>cases active<;>simp only[ufT,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem uCMR (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc j V₀ W₀ F₀ E₀:ℤ)
    (r:0≤ufT c flag active k l s a d o z i b yy P R H T v w fee exc) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀) (ff:fee≤F₀) (ef:exc≤E₀):
    0≤ufT c flag active k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀:=by
  cases c<;>cases flag<;>cases active<;>simp only[ufT,Bool.false_eq_true,ite_false,ite_true] at *<;>omega

theorem uCMU {F:Type} (c:Tag) (flag active:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee exc:F→ℤ):
    (∑ x∈set,ufK c flag active (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (exc x))=
    ufK c flag active (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,exc x):=by
  cases c<;>cases flag<;>cases active<;>simp only[ufK,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem uCMT (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc j V₀ W₀ F₀ E₀:ℤ)
    (r:0≤ufK c flag active k l s a d o z i b yy P R H T v w fee exc) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀) (ff:fee≤F₀) (ef:exc≤E₀):
    0≤ufK c flag active k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀:=by
  cases c<;>cases flag<;>cases active<;>simp only[ufK,Bool.false_eq_true,ite_false,ite_true] at *<;>omega

theorem uCMW {F:Type} (c:Tag) (flag active:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee exc:F→ℤ):
    (∑ x∈set,ufb c flag active (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (exc x))=
    ufb c flag active (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,exc x):=by
  cases c<;>cases flag<;>cases active<;>simp only[ufb,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem uCMV (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc j V₀ W₀ F₀ E₀:ℤ)
    (r:0≤ufb c flag active k l s a d o z i b yy P R H T v w fee exc) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀) (ff:fee≤F₀) (ef:exc≤E₀):
    0≤ufb c flag active k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀:=by
  cases c<;>cases flag<;>cases active<;>simp only[ufb,Bool.false_eq_true,ite_false,ite_true] at *<;>omega

theorem uCMY {F:Type} (c:Tag) (flag active:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee exc:F→ℤ):
    (∑ x∈set,ufp c flag active (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (exc x))=
    ufp c flag active (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,exc x):=by
  cases c<;>cases flag<;>cases active<;>simp only[ufp,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem uCMX (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc j V₀ W₀ F₀ E₀:ℤ)
    (r:0≤ufp c flag active k l s a d o z i b yy P R H T v w fee exc) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀) (ff:fee≤F₀) (ef:exc≤E₀):
    0≤ufp c flag active k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀:=by
  cases c<;>cases flag<;>cases active<;>simp only[ufp,Bool.false_eq_true,ite_false,ite_true] at *<;>omega

theorem uCMc {F:Type} (c:Tag) (flag active:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee exc:F→ℤ):
    (∑ x∈set,ufh c flag active (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (exc x))=
    ufh c flag active (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,exc x):=by
  cases c<;>cases flag<;>cases active<;>simp only[ufh,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem uCMb (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc j V₀ W₀ F₀ E₀:ℤ)
    (r:0≤ufh c flag active k l s a d o z i b yy P R H T v w fee exc) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀) (ff:fee≤F₀) (ef:exc≤E₀):
    0≤ufh c flag active k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀:=by
  cases c<;>cases flag<;>cases active<;>simp only[ufh,Bool.false_eq_true,ite_false,ite_true] at *<;>omega

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom

private theorem nz63 (p:K[X]) (pn:p≠0):planeMap p≠0:=
  fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private noncomputable def ulK (u:G):Finset L:=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem u3H (u:E) (un:u≠0) (s:Finset L) (h:ulK (ext u)⊆s):
    (∑ x∈s,ord x (ext u))=spatialDegree u:=by
  rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact uec jK u un

private noncomputable def uAAe (D:ubN):Finset L:=
 (ujU D).map
  ⟨fun i => (algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h =>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
private noncomputable def fee64 (D:ubN) (x:L):ℤ:=
 if x∈uAAe D then 1 else 0
private theorem u16 (D:ubN) (S:Finset L):
  (∑ x∈S,fee64 D x)≤(ucu.nativeExceptional D:ℤ):=by
 unfold fee64
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈uAAe D)⊆uAAe D:=
  fun _ h => (Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 have eq:(uAAe D).card=ucu.nativeExceptional D:=by
  rw[uAAe,Finset.card_map,urY];unfold ucu.nativeExceptional;congr 1
 rw[eq] at le
 exact_mod_cast le
private theorem exactFee77 (D:ubN) (s:Finset L) (inc:((D.gj 2).map jK).roots.toFinset ⊆ s) :
    (∑ x∈s,fee64 D x)=(ucu.nativeExceptional D:ℤ):=by
 have su:uAAe D⊆s:=by
  intro x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hi0:=(Finset.mem_filter.mp hi).2.2
  apply inc
  rw[Multiset.mem_toFinset,Polynomial.mem_roots (Polynomial.map_ne_zero D.ucc),Polynomial.IsRoot.def]
  change ((D.gj 2).map jK).eval (jK (BinaryIRSProfile.domain i))=0
  rw[Polynomial.eval_map_apply,hi0,map_zero]
 have eq:s.filter (·∈uAAe D)=uAAe D:=by
  ext x
  rw[Finset.mem_filter]
  exact ⟨And.right,fun h=>⟨su h,h⟩⟩
 unfold fee64
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,eq,uAAe,Finset.card_map,urY]
 unfold ucu.nativeExceptional
 rfl
private theorem reverseFee77 {D:ubN} {x:L} {e:ℤ} (he:ord x (ext (planeMap Ndom))=e):
    fee64 D x=0∨(fee64 D x=1∧e=1∧ucY D x=0∧udQ D x=0∧0<ord x (ext (planeMap (D.gj 2)))):=by
 by_cases hx:x∈uAAe D
 · right
   refine ⟨if_pos hx,?_⟩
   obtain ⟨i,hi,hix⟩:=Finset.mem_map.mp hx
   obtain ⟨hi2,hie⟩:=(Finset.mem_filter.mp hi).2
   have jx:x=jK (BinaryIRSProfile.domain i):=hix.symm
   refine ⟨he.symm.trans (ulo x ⟨i,jx⟩),?_,?_,?_⟩
   · rw[u3I jx,hi2];decide
   · rw[upg D i x jx,hi2];decide
   · rw[jx,ucj,←eq_rootMultiplicity_map (jK).injective]
     have a:=(rootMultiplicity_pos D.ucc).mpr hie
     omega
 · exact .inl (if_neg hx)
private theorem uyb {D:ubN} {x:L} (cap:∀ i,D.k i≤3)
  (n:ord x (ext (planeMap Ndom))=1)
  (lo:ucY D x=0) (hi:udQ D x=0)
  (a:0<ord x (ext (planeMap (D.gj 2)))):1≤fee64 D x:=by
 have node:∃ j:BinaryIRSProfile.Index,x=jK (BinaryIRSProfile.domain j):=by
  by_contra h
  rw[usX x h] at n
  exact zero_ne_one n
 obtain ⟨j,jx⟩:=node
 rw[u3I jx] at lo
 rw[upg D j x jx] at hi
 have two:D.k j=2:=by
  have ca:=cap j
  split_ifs at lo hi <;> omega
 have root:(D.gj 2).eval (BinaryIRSProfile.domain j)=0:=by
  rw[jx,ucj,←eq_rootMultiplicity_map (jK).injective] at a
  exact (rootMultiplicity_pos D.ucc).mp (by omega)
 have mem:x∈uAAe D:=Finset.mem_map.mpr
  ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,root⟩,jx.symm⟩
 simp only[fee64,if_pos mem,le_refl]

section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
def ufS (c:Tag) (k l s a d o z i b yy P R H T v w:ℤ):ℤ:=match c with
 | .tilt => k-l+2*a+2*d-4*z+7*i+w
 | .eb => 2*k-s+a-d+o+6*i+2*v
 | .four => 3*k-2*s+a+d+z+8*i+v
 | .eight => 10*k-6*l+3*a+4*d-6*o-11*z+49*i-21*b+2*R+9*H
 | .ha => 12*k-17*s+6*a-d+7*o-11*z+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w
 | .hb => 2*k-l-s+a-2*z+8*i-2*b+2*yy+v
 | .qa => 2*k+d+z+7*i-2*b+2*T
 | .nq => 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w
 | .nr => 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v
 | _ => grade c k l s a d o z i b yy P R H T v w

theorem uASV {c:Tag} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v):
    0 ≤ ufS c k l s a d o (a%2) i b yy P R H T v w := by
  cases c with
  | tilt => exact row62h r p
  | eb => exact row62g r p
  | four => exact row62k r p
  | eight => exact row62l r p
  | ha => exact row62i r p
  | hb => exact row62j r p
  | qa => exact row62c r p
  | nq => exact row62q r p
  | nr => exact row62r r p
  | _ => exact charge r p

end
inductive Cut74 where
 | c75gN
 | c75gS
 | c75f1
 | c75gW
 | c75f8
 | c75gA
 | c75gB
 | c75gC
 | c75gE
 | c75gG
 | c75gJ
 | c75gO
 | c75gP
 | c75gQ
 | fourth0_0
 | price77Df1
 | fourth2_0
 | price77Df3
 | eighth520_0
 | price77Dfw7
 | excBound77
 | eighth520_1
 | eighth520Parity
 | eighth521_0
 | price77Dfx
 | eighth522_0
 | price77Dfy
 | root410_0
 | price77Dgg
 | extra76f4
 | extra76f8
 | extra76f9
 | extra76gC
 | extra76gD
 | extra76gN
 | extra76gR
 | extra76gT
 | extra76gZ
 | rootHa76
 | price77L
 | price77Z
 | b76gL
 | b76gF
 | root411_0
 | price77Dfz
 | price77Dgh
 | even1_0
 | product0_0
 | product3_0
 | logarithm0_0
 | nq2_low_s2_0
 | nq2_low_g4_0
 | nq2_tpl_s2_0
 | nq2_tpl_g4_0
 | nq3_s2_1
 | price77DgD
 | nq3_g4_1
 | price77DgC
 | nq4_1
 | price77DgE
 | nq4_2
 | nq5_s2_1
 | nq5_s2_3
 | nq5_s4_1
 | price77DgH
 | nq5_s4_2
 | extra76F
 | nq5_g8_1
 | nq5_g8_2
 | nq6_s1_0
 | price77Df6
 | price77DgJ
 | nq6_g2_1
 | nr3_1
 | nr6_s1_0
 | price77DgP17
 | price77DgP14
 | price77DgP13
 | price77DgP1
 | price77DgT
 | price77DgM
 | price77DgR
 | nr6_s2_0
 | price77DgS
 | nr6_g4_0
 | price77DgQ

def utO (t:SecTier73):Prop:=match t with
 | .two => False
 | _ => True
def uzm (t:SecTier73):Prop:=match t with
 | .two | .four => False
 | _ => True

inductive Gate74 : Cut74 → Tag → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → SecTier73 → Prop where
 | c75gN {flag active:Bool} : Gate74 .c75gN .nr flag active true true true true true false .eight
 | c75gS {flag active deeper top:Bool} : Gate74 .c75gS .nr flag active true true false true deeper top .two
 | c75f1 {active flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .c75f1 .four true active flat pure fine even deeper top tier
 | c75gW {active flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .c75gW .pa false active flat pure fine even deeper top tier
 | c75f8 {flag active:Bool} {tier:SecTier73} (lv:utO tier) : Gate74 .c75f8 .nq flag active true true true true true false tier
 | c75gA {flag active:Bool} {tier:SecTier73} (lv:utO tier) : Gate74 .c75gA .nq flag active true true true true true true tier
 | c75gB {flag active:Bool} : Gate74 .c75gB .nq flag active true true true true true true .two
 | c75gC {flag active top:Bool} {tier:SecTier73} (lv:utO tier) : Gate74 .c75gC .nq flag active true true true true false top tier
 | c75gE {flag active deeper top:Bool} {tier:SecTier73} : Gate74 .c75gE .nq flag active true true false false deeper top tier
 | c75gG {flag active deeper top:Bool} : Gate74 .c75gG .nq flag active true true false true deeper top .two
 | c75gJ {flag active fine deeper top:Bool} {tier:SecTier73} : Gate74 .c75gJ .nq flag active true false fine false deeper top tier
 | price77L {flag active top:Bool} {tier:SecTier73} : Gate74 .price77L .nr flag active true true true true false top tier
 | price77Z {flag active flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .price77Z .pb flag active flat pure fine even deeper top tier
 | b76gL {flag active top:Bool} {tier:SecTier73} : Gate74 .b76gL .nr flag active true true true true false top tier
 | c75gO {flag active:Bool} : Gate74 .c75gO .nr flag active true true true true true false .full
 | c75gP {flag active:Bool} {tier:SecTier73} : Gate74 .c75gP .nr flag active true true true true true true tier
 | c75gQ {flag active deeper top:Bool} {tier:SecTier73} (lv:utO tier) : Gate74 .c75gQ .nr flag active true true false true deeper top tier
 | fourth0_0 {active flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .fourth0_0 .four true active flat pure fine even deeper top tier
 | price77Df1 {active flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .price77Df1 .four true active flat pure fine even deeper top tier
 | fourth2_0 {active flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .fourth2_0 .four false active flat pure fine even deeper top tier
 | price77Df3 {active flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .price77Df3 .four false active flat pure fine even deeper top tier
 | eighth520_0 {flag flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .eighth520_0 .eight flag false flat pure fine even deeper top tier
 | price77Dfw7 {flag flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .price77Dfw7 .eight flag false flat pure fine even deeper top tier
 | excBound77 {flag flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .excBound77 .eight flag false flat pure fine even deeper top tier
 | eighth520_1 {flag flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .eighth520_1 .eight flag false flat pure fine even deeper top tier
 | eighth520Parity {flag flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .eighth520Parity .eight flag false flat pure fine even deeper top tier
 | eighth521_0 {flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .eighth521_0 .eight false true flat pure fine even deeper top tier
 | price77Dfx {flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .price77Dfx .eight false true flat pure fine even deeper top tier
 | eighth522_0 {flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .eighth522_0 .eight true true flat pure fine even deeper top tier
 | price77Dfy {flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .price77Dfy .eight true true flat pure fine even deeper top tier
 | root410_0 {active flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .root410_0 .ha true active flat pure fine even deeper top tier
 | price77Dgg {active flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .price77Dgg .ha true active flat pure fine even deeper top tier
 | extra76f4 {flag active flat pure fine even deeper top:Bool} {tier:SecTier73}  : Gate74 .extra76f4 .lg flag active flat pure fine even deeper top tier
 | extra76f8 {flag active:Bool} {tier:SecTier73} (lv:utO tier) : Gate74 .extra76f8 .nq flag active true true true true true false tier
 | extra76f9 {flag active:Bool}  : Gate74 .extra76f9 .nq flag active true true true true true false .two
 | extra76gA {flag active:Bool} {tier:SecTier73} (lv:utO tier) : Gate74 .extra76f8 .nq flag active true true true true true true tier
 | extra76gC {flag active top:Bool} {tier:SecTier73} (lv:utO tier) : Gate74 .extra76gC .nq flag active true true true true false top tier
 | extra76gD {flag active top:Bool}  : Gate74 .extra76gD .nq flag active true true true true false top .two
 | extra76gN {flag active:Bool}  : Gate74 .extra76gN .nr flag active true true true true true false .eight
 | extra76gR {flag active deeper top:Bool} {tier:SecTier73}  : Gate74 .extra76gR .nr flag active true true false false deeper top tier
 | extra76gT {flag active fine even deeper top:Bool} {tier:SecTier73}  : Gate74 .extra76gT .nr flag active true false fine even deeper top tier
 | extra76gZ {flag active flat pure fine even deeper top:Bool} {tier:SecTier73}  : Gate74 .extra76gZ .pb flag active flat pure fine even deeper top tier
 | rootHa76 {active flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .rootHa76 .ha true active flat pure fine even deeper top tier
 | root411_0 {active flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .root411_0 .ha false active flat pure fine even deeper top tier
 | price77Dfz {flag active flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .price77Dfz .ea flag active flat pure fine even deeper top tier
 | price77Dgh {active flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .price77Dgh .ha false active flat pure fine even deeper top tier
 | even1_0 {flag active flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .even1_0 .eb flag active flat pure fine even deeper top tier
 | product0_0 {active flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .product0_0 .pa false active flat pure fine even deeper top tier
 | product3_0 {flag active flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .product3_0 .pb flag active flat pure fine even deeper top tier
 | logarithm0_0 {flag active flat pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .logarithm0_0 .lg flag active flat pure fine even deeper top tier
 | nq2_low_s2_0 {flag active:Bool} : Gate74 .nq2_low_s2_0 .nq flag active true true true true true false .two
 | nq2_low_g4_0 {flag active:Bool} {tier:SecTier73} (lv:utO tier) : Gate74 .nq2_low_g4_0 .nq flag active true true true true true false tier
 | nq2_tpl_s2_0 {flag active:Bool} : Gate74 .nq2_tpl_s2_0 .nq flag active true true true true true true .two
 | nq2_tpl_g4_0 {flag active:Bool} {tier:SecTier73} (lv:utO tier) : Gate74 .nq2_tpl_g4_0 .nq flag active true true true true true true tier
 | nq3_s2_1 {flag active top:Bool} : Gate74 .nq3_s2_1 .nq flag active true true true true false top .two
 | price77DgD {flag active top:Bool} : Gate74 .price77DgD .nq flag active true true true true false top .two
 | nq3_g4_1 {flag active top:Bool} {tier:SecTier73} (lv:utO tier) : Gate74 .nq3_g4_1 .nq flag active true true true true false top tier
 | price77DgC {flag active top:Bool} {tier:SecTier73} (lv:utO tier) : Gate74 .price77DgC .nq flag active true true true true false top tier
 | nq4_1 {flag active deeper top:Bool} {tier:SecTier73} : Gate74 .nq4_1 .nq flag active true true false false deeper top tier
 | price77DgE {flag active deeper top:Bool} {tier:SecTier73} : Gate74 .price77DgE .nq flag active true true false false deeper top tier
 | nq4_2 {flag active deeper top:Bool} {tier:SecTier73} : Gate74 .nq4_2 .nq flag active true true false false deeper top tier
 | nq5_s2_1 {flag active deeper top:Bool} : Gate74 .nq5_s2_1 .nq flag active true true false true deeper top .two
 | nq5_s2_3 {flag active deeper top:Bool} : Gate74 .nq5_s2_3 .nq flag active true true false true deeper top .two
 | nq5_s4_1 {flag active deeper top:Bool} : Gate74 .nq5_s4_1 .nq flag active true true false true deeper top .four
 | price77DgH {flag active deeper top:Bool} : Gate74 .price77DgH .nq flag active true true false true deeper top .four
 | b76gH {flag active deeper top:Bool} : Gate74 .b76gF .nq flag active true true false true deeper top .four
 | nq5_s4_2 {flag active deeper top:Bool} : Gate74 .nq5_s4_2 .nq flag active true true false true deeper top .four
 | extra76F {flag active deeper top:Bool} {tier:SecTier73} (lv:uzm tier) : Gate74 .extra76F .nq flag active true true false true deeper top tier
 | nq5_g8_1 {flag active deeper top:Bool} {tier:SecTier73} (lv:uzm tier) : Gate74 .nq5_g8_1 .nq flag active true true false true deeper top tier
 | b76gF {flag active deeper top:Bool} {tier:SecTier73} (lv:uzm tier) : Gate74 .b76gF .nq flag active true true false true deeper top tier
 | nq5_g8_2 {flag active deeper top:Bool} {tier:SecTier73} (lv:uzm tier) : Gate74 .nq5_g8_2 .nq flag active true true false true deeper top tier
 | price77Df6 {flag active pure fine even deeper top:Bool} {tier:SecTier73} : Gate74 .price77Df6 .nq flag active false pure fine even deeper top tier
 | nq6_s1_0 {flag active fine deeper top:Bool} {tier:SecTier73} : Gate74 .nq6_s1_0 .nq flag active true false fine false deeper top tier
 | price77DgJ {flag active fine deeper top:Bool} {tier:SecTier73} : Gate74 .price77DgJ .nq flag active true false fine false deeper top tier
 | nq6_g2_1 {flag active fine deeper top:Bool} {tier:SecTier73} : Gate74 .nq6_g2_1 .nq flag active true false fine true deeper top tier
 | nr3_1 {flag active:Bool} : Gate74 .nr3_1 .nr flag active true true true true true false .eight
 | price77DgM {flag active:Bool} {tier:SecTier73} : Gate74 .price77DgM .nr flag active true true true true true false tier
 | price77DgT {flag active fine even deeper top:Bool} {tier:SecTier73} : Gate74 .price77DgT .nr flag active true false fine even deeper top tier
 | price77DgP1 {flag active:Bool} {tier:SecTier73} : Gate74 .price77DgP1 .nr flag active true true true true true true tier
 | price77DgP13 {flag active:Bool} {tier:SecTier73} : Gate74 .price77DgP13 .nr flag active true true true true true true tier
 | price77DgP14 {flag active:Bool} {tier:SecTier73} : Gate74 .price77DgP14 .nr flag active true true true true true true tier
 | price77DgP17 {flag active:Bool} {tier:SecTier73} : Gate74 .price77DgP17 .nr flag active true true true true true true tier
 | nr6_s1_0 {flag active deeper top:Bool} {tier:SecTier73} : Gate74 .nr6_s1_0 .nr flag active true true false false deeper top tier
 | price77DgR {flag active deeper top:Bool} {tier:SecTier73} : Gate74 .price77DgR .nr flag active true true false false deeper top tier
 | nr6_s2_0 {flag active deeper top:Bool} : Gate74 .nr6_s2_0 .nr flag active true true false true deeper top .two
 | price77DgS {flag active deeper top:Bool} : Gate74 .price77DgS .nr flag active true true false true deeper top .two
 | nr6_g4_0 {flag active deeper top:Bool} {tier:SecTier73} (lv:utO tier) : Gate74 .nr6_g4_0 .nr flag active true true false true deeper top tier
 | price77DgQ {flag active deeper top:Bool} {tier:SecTier73} (lv:utO tier) : Gate74 .price77DgQ .nr flag active true true false true deeper top tier

def ufq (c:Cut74) (k l s a d o z i b yy P R H T v w fee Pay exc sec:ℤ):ℤ:=match c with
 | .c75gN => 2*k+(-1)*l+(-5)*s+1*a+9*d+(-1)*z+13*i+(-1)*b+6*yy+3*P+(-2)*R+1*H+3*v+5*sec
 | .c75gS => 1*k+(-2)*s+1*a+2*d+(-1)*z+4*i+2*yy+1*v+2*sec
 | .c75f1 => 6*k+(-2)*l+20*i+(-2)*R+2*v+8*fee+1*a+(-3)*z+2*H
 | .c75gW => 2*k+(-1)*s+1*a+(-1)*z+7*i+1*v
 | .c75f8 => 5*k+(-1)*l+(-6)*s+1*a+4*d+(-1)*o+(-1)*z+18*i+2*P
 | .c75gA => 38*k+(-75)*s+19*a+38*d+(-19)*z+152*i+(-21)*b+38*P+1*R
 | .c75gB => (-21)*s+9*a+28*d+(-9)*z+23*i+(-1)*b+24*P+1*R+19*sec
 | .c75gC => 4*k+(-1)*l+(-5)*s+1*a+2*d+(-1)*z+14*i+2*P+(-1)*R+1*w
 | .c75gE => 1*k+(-2)*s+1*a+1*d+(-1)*z+4*i+1*P
 | .c75gG => 5*k+(-1)*l+(-4)*s+1*a+2*d+1*o+(-1)*z+19*i+4*P+(-2)*R+2*H+3*T+2*w
 | .c75gJ => (-1)*l+1*a+2*d+(-1)*z+5*i+2*P+2*sec
 | .price77L => 0+(123)*k+(-18)*l+(-139)*s+(31)*a+(59)*d+(-31)*z+(500)*i+(-109)*b+(14)*yy+(45)*P+(-4)*R+(22)*T+(7)*v+(11)*Pay+(9)*exc
 | .price77Z => 0+(5)*k+(1)*a+(1)*o+(18)*i+(-2)*b+(2)*yy+(-1)*T+(4)*v
 | .b76gL => 8*P+3*Pay-2*R+6*T+12*a-34*b+24*d+132*i+30*k+4*o-44*s+12*v+24*yy-12*z
 | .c75gO => 52*k+(-70)*s+25*a+35*d+8*o+(-25)*z+206*i+(-25)*b+2*yy+49*P+32*T+1*v+16*Pay
 | .c75gP => 35*k+(-67)*s+17*a+34*d+(-1)*o+(-17)*z+138*i+(-21)*b+32*P+1*R+1*H
 | .c75gQ => 2*k+(-2)*s+1*a+1*o+(-1)*z+11*i+2*P+2*T+1*Pay
 | .fourth0_0 => 0+1*k+(-1)*l+1*s+(-1)*d+(-2)*z+5*i+(-1)*b+(-1)*H+1*fee
 | .price77Df1 => 0+(7)*k+(-4)*l+(2)*a+(-6)*d+(-12)*z+(33)*i+(-1)*b
 | .fourth2_0 => 0+2*k+(-1)*s+1*a+1*d+(-1)*z+7*i+1*v
 | .price77Df3 => 0+(4)*k+(-1)*l+(2)*a+(-2)*d+(1)*o+(-6)*z+(18)*i+(2)*H+(2)*v
 | .eighth520_0 => 0+8*k+(-2)*l+(-6)*s+3*a+4*d+(-3)*o+(-4)*z+30*i+(-16)*b+2*R+4*H
 | .price77Dfw7 => 0+(9)*k+(-2)*l+(-8)*s+(2)*a+(-6)*z+(34)*i+(4)*H
 | .excBound77 => 2*(0+(9)*k+(-2)*l+(-8)*s+(2)*a+(-6)*z+(34)*i+(4)*H)+a+5*z+(-6)*exc
 | .eighth520_1 => 0+8*k+(-10)*s+3*a+1*o+(-4)*z+29*i+(-15)*b+2*R+2*H
 | .eighth520Parity => 16*k-2*l-16*s+6*a+4*d-2*o-10*z+60*i-32*b+4*R+8*H
 | .eighth521_0 => 0+1*k+(-1)*l+(-2)*d+2*o+(-1)*z+4*i+(-2)*b+4*yy+(-1)*R+2*w
 | .price77Dfx => 0+(5)*k+(-4)*l+(1)*o+(-4)*z+(20)*i+(-8)*b+(7)*yy+(-2)*R+(3)*w
 | .eighth522_0 => 0+2*k+(-1)*l+(-1)*s+(-4)*d+2*o+1*z+5*i+2*yy+(-1)*R+1*w+4*fee
 | .price77Dfy => 0+(19)*k+(-4)*l+(-17)*s+(5)*a+(-23)*z+(81)*i+(12)*H
 | .root410_0 => 0+1*k+(-1)*l+1*a+2*d+(-1)*o+(-1)*z+5*i+(-1)*b+2*yy+1*v+1*fee
 | .price77Dgg => 0+(6)*k+(-4)*l+(1)*a+(16)*d+(-10)*o+(7)*z+(26)*i+(-14)*b+(6)*H
 | .extra76f4 => 1*k-1*l+5*i-1*b+1*v
 | .extra76f8 => 3*k-1*l-2*s+1*d+1*o+12*i+3*P-2*R+2*H+2*T+2*w
 | .extra76f9 => 1*k-4*l+2*a+11*d-2*o-2*z+12*i+6*P-1*R+3*T+2*w+24*sec
 | .extra76gC => -2*s+1*a+3*d-1*z+4*i+3*P+2*H+2*exc
 | .extra76gD => 2*k-2*l+6*i-2*R+2*w+3*sec
 | .extra76gN => 1*k-2*s+1*a-1*d+1*o-1*z+4*i+1*P
 | .extra76gR => -1*l+2*a+6*d-2*z+9*i+5*yy+1*P-1*R+1*T+2*v+9*sec
 | .extra76gT => 1*o+1*i
 | .extra76gZ => 1*k-1*d+2*o+4*i+1*yy-2*T+2*v
 | .rootHa76 => 3*k-2*l+7*d-4*o+5*z+13*i-8*b+2*yy-R+2*H+v+2*w
 | .root411_0 => 0+2*k+(-1)*l+(-1)*s+1*z+7*i+(-2)*b+(-1)*R+2*H+2*w
 | .price77Dfz => 0+(7)*k+(-1)*l+(2)*a+(-9)*d+(4)*o+(-7)*z+(28)*i+(7)*H+(7)*v
 | .price77Dgh => 0+(5)*k+(-1)*l+(-6)*s+(4)*d+(5)*z+(23)*i+(-12)*b+(2)*yy+(-2)*R+(4)*H+(1)*v+(4)*w
 | .even1_0 => 0+2*k+(-1)*s+1*a+6*i+2*v
 | .product0_0 => 0+1*k+(-1)*s+1*a+(-2)*z+4*i
 | .product3_0 => 0+1*k+(-1)*d+2*o+1*z+4*i+(-1)*b+1*yy+(-2)*T+2*v
 | .logarithm0_0 => 0+1*k+(-1)*l+(-2)*d+1*o+(-1)*z+5*i+1*v
 | .nq2_low_s2_0 => 0+(-1)*l+1*a+(-1)*d+1*o+(-1)*z+2*i+1*P+5*sec
 | .nq2_low_g4_0 => 0+8*k+(-4)*l+(-6)*s+3*a+4*d+1*o+(-3)*z+36*i+(-4)*b+6*P+(-5)*R+2*H+2*T+5*w+1*Pay
 | .nq2_tpl_s2_0 => 0+2*a+2*d+(-2)*z+2*i+1*R+1*T+6*sec
 | .nq2_tpl_g4_0 => 0+15*k+(-5)*l+(-21)*s+7*a+7*d+3*o+(-7)*z+53*i+13*P+(-8)*R+6*H+8*w
 | .nq3_s2_1 => 0+(-1)*l+1*a+2*d+(-1)*z+2*i+2*P+3*sec
 | .price77DgD => 0+(-2)*l+(1)*a+(7)*d+(-2)*o+(-1)*z+(8)*i+(3)*P+(10)*sec
 | .nq3_g4_1 => 0+10*k+(-3)*l+(-11)*s+5*a+2*d+1*o+(-5)*z+34*i+(-10)*b+4*P+(-3)*R+1*H+4*w
 | .price77DgC => 0+(16)*k+(-5)*l+(-15)*s+(13)*a+(16)*d+(3)*o+(-13)*z+(72)*i+(-24)*b+(22)*P+(-7)*R+(1)*H+(10)*T+(8)*w+(1)*exc
 | .nq4_1 => 0+(-1)*l+1*a+2*d+(-1)*z+3*i+2*P+3*sec
 | .price77DgE => 0+(-1)*l+(1)*a+(4)*d+(-1)*o+(-1)*z+(6)*i+(1)*P+(1)*exc+(5)*sec
 | .nq4_2 => 0+1*k+(-1)*l+3*i+(-1)*R+1*w+2*sec
 | .nq5_s2_1 => 0+19*k+(-3)*l+(-25)*s+8*a+13*d+1*o+(-8)*z+84*i+(-17)*b+15*P+(-3)*R+4*T+4*w+2*Pay
 | .nq5_s2_3 => 0+2*k+(-1)*l+(-2)*s+1*d+1*o+9*i+3*P+(-2)*R+2*H+1*T+2*w+1*exc
 | .nq5_s4_1 => 0+2*k+(-1)*s+1*a+1*d+(-1)*z+9*i+(-2)*b+1*P+2*T+1*Pay
 | .price77DgH => 0+(3)*k+(-4)*s+(2)*a+(2)*d+(1)*o+(-2)*z+(16)*i+(-4)*b+(3)*P+(2)*T+(1)*Pay
 | .nq5_s4_2 => 0+2*k+(-1)*l+(-1)*s+6*i+(-1)*R+1*H+1*w
 | .extra76F => 0+6*k+(-1)*l+(-3)*s+4*a+3*d+1*o+(-4)*z+24*i+5*P+6*T+3*Pay
 | .nq5_g8_1 => 0+2*k+(-1)*s+1*a+1*d+(-1)*z+7*i+1*P+2*T+1*Pay
 | .b76gF => 4*k-l-4*s+a+d-z+14*i-4*b+P+w
 | .nq5_g8_2 => 0+2*k+(-1)*l+(-1)*s+6*i+(-1)*R+1*H+1*w
 | .price77Df6 => 0+(1)*k+(-2)*s+(1)*a+(1)*d+(-1)*z+(4)*i+(1)*P
 | .nq6_s1_0 => 0+(-1)*l+1*a+2*d+(-1)*z+3*i+2*P+3*sec
 | .price77DgJ => 0+(3)*k+(-2)*l+(-2)*s+(10)*d+(-2)*o+(20)*i+(-6)*b+(6)*P+(2)*T+(3)*sec
 | .nq6_g2_1 => 0+2*k+(-1)*s+1*a+1*d+(-1)*z+7*i+1*P+2*T+1*Pay
 | .nr3_1 => 0+2*k+(-1)*l+(-3)*s+1*a+3*d+1*o+(-1)*z+8*i+4*yy+1*P+(-1)*R+2*H+2*v+2*exc+2*sec
 | .price77DgM => 0+(1)*k+(-5)*s+(12)*d+(-1)*o+(6)*i+(4)*yy+(5)*P+(-1)*R+(2)*H+(2)*v
 | .price77DgT => 0+(6)*k+(-8)*s+(1)*a+(3)*o+(-1)*z+(21)*i
 | .price77DgP1 => 0+(74)*k+(-5)*l+(-120)*s+(24)*a+(61)*d+(-5)*o+(-24)*z+(300)*i+(-62)*b+(2)*yy+(47)*P+(1)*v+(9)*exc
 | .price77DgP13 => 0+(1)*k+(-2)*s+(1)*a+(1)*d+(-1)*z+(4)*i+(1)*P
 | .price77DgP14 => 0+(11)*k+(-26)*s+(4)*a+(16)*d+(2)*o+(-4)*z+(46)*i+(-31)*b+(14)*yy+(13)*P+(-2)*R+(7)*v
 | .price77DgP17 => 0+(22)*k+(-44)*s+(5)*a+(25)*d+(2)*o+(-5)*z+(90)*i+(26)*yy+(15)*P+(-2)*R+(13)*v
 | .nr6_s1_0 => 0+(-1)*s+1*a+(-1)*d+2*o+(-1)*z+1*i+2*yy+1*H+1*v+3*sec
 | .price77DgR => 0+(2)*k+(-2)*l+(1)*a+(8)*d+(-2)*o+(-1)*z+(17)*i+(-6)*b+(1)*yy+(3)*P+(8)*H+(2)*T+(8)*sec
 | .nr6_s2_0 => 0+1*k+(-2)*s+1*a+1*o+(-1)*z+4*i+2*yy+1*v+1*sec
 | .price77DgS => 0+(2)*k+(-1)*l+(-3)*s+(1)*a+(5)*d+(-1)*z+(8)*i+(4)*yy+(1)*P+(-1)*R+(2)*v+(3)*sec
 | .nr6_g4_0 => 0+2*k+(-1)*s+1*a+(-1)*d+1*o+(-1)*z+8*i+1*P+2*T+1*Pay
 | .price77DgQ => 0+(5)*k+(-5)*s+(3)*a+(6)*d+(-3)*z+(28)*i+(-14)*b+(4)*P+(1)*R+(4)*T+(2)*Pay
theorem uCMm {F:Type} (c:Cut74) (set:Finset F) (k l s a d o z i b yy P R H T v w fee Pay exc sec:F→ℤ):
    (∑ x∈set,ufq c (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (Pay x) (exc x) (sec x))=
    ufq c (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,Pay x) (∑ x∈set,exc x) (∑ x∈set,sec x):=by
  cases c <;> simp only[ufq,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem uCMl (c:Cut74) (k l s a d o z i b yy P R H T v w fee Pay exc sec j V₀ W₀ F₀ E₀ X₀ S₀:ℤ)
    (r:0≤ufq c k l s a d o z i b yy P R H T v w fee Pay exc sec) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀) (ff:fee≤F₀) (ef:Pay≤E₀) (ex:exc=X₀) (se:sec≤S₀):
    0≤ufq c k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀ X₀ S₀:=by
  cases c <;> simp only[ufq] at * <;> omega

open ProximityPrize.SubmissionBinaryLower.uhf
set_option maxHeartbeats 4800000
set_option maxRecDepth 6500
private theorem cell_st {c zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw} (cell:Cell c zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw):uev ze zi zb zH:=by
 have b:=cell.bs; have H:=cell.h0; have h:=cell.hc; have e:=cell.hh; have U:=cell.data.site
 clear * - b H h e U; unfold uev; omega
theorem uDNt {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec:ℤ} {bactive:Bool}
 (cell:Cell .four zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .four zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN .four true false (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd False)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (g66:0≤ufT .four true bactive zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g68:0≤ufb .four true bactive zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 :0≤(((((((((0+(1*zk))+((-1)*zl))+(1*zs))+((-1)*zd))+((-2)*(za%2)))+(5*zi))+((-1)*zb))+((-1)*zH))+(1*zfee)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=zZz:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.route,Route.point] at old
 obtain ⟨_,pres,pe⟩:=(prior.2 rfl).2
 have pe0:=pe (by intro h; cases h)
 rcases old with ⟨_,_,or4,ov,og,ox,oy⟩
 exact uBcJ (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zfee:=zfee) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.node
  cell.s0
  cell.tp
  cell.ro
  cell.sharp
  cell.yr
  cell.red
  cx
  cy
  cu
  cz
  cf
  cg
  red2
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (prior.2 rfl).1
  g66
  g68
  og
  or4
  (by clear * - ox;omega)
  (by clear * - oy;omega)
  dt.1
  dt.2.1
  dt.2.2.u₀
  dt.2.2.x₀
  dt.2.2.u₁
  dt.2.2.g₀
theorem uDNt77 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec:ℤ} {bactive:Bool}
 (cell:Cell .four zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .four zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN .four true false (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd False)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (g66:0≤ufT .four true bactive zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g68:0≤ufb .four true bactive zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 :0≤(((((((0+(7*zk))+((-4)*zl))+(2*za))+((-6)*zd))+((-12)*(za%2)))+(33*zi))+((-1)*zb)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=zZz:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.route,Route.point] at old
 obtain ⟨_,pres,pe⟩:=(prior.2 rfl).2
 have pe0:=pe (by intro h; cases h)
 rcases old with ⟨_,_,or4,ov,og,ox,oy⟩
 have oji:0≤zo+zi:=by have a:=cell.data.leading;have m:=cell.data.middle;have y:=cell.data.source;have g:=cell.data.factor;have e:=cell.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have z:=cell.data.second_source;have bs:=cell.bs;clear * - bs e z oji;omega
 exact uBcJN77v (zexc:=zexc) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zfee:=zfee) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.par
  dji
  cell.data.parity37
  (by have p:=cell.data.second_source;clear * - p;omega)
  cell.data.leading_odd
  cf
  cell.ke
  cell.yr
  cell.data.second_wronskian
  cell.data.quartic
  cell.node
  cg
  cell.tp
  cu
  cell.data.leading
  cell.data.factor
  cell.data.fourth
  cell.boost
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.node
  cell.s0
  cell.tp
  cell.ro
  cell.sharp
  cell.yr
  cell.red
  cx
  cy
  cu
  cz
  cf
  cg
  red2
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (prior.2 rfl).1
  g66
  g68
  og
  or4
  (by clear * - ox;omega)
  (by clear * - oy;omega)
  dt.1
  dt.2.1
  dt.2.2.u₀
  dt.2.2.x₀
  dt.2.2.u₁
  dt.2.2.g₀
theorem uDNu {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec:ℤ} {bactive bflat:Bool}
 (cell:Cell .four zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .four zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN .four false false (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd False)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (g65:0≤ufP .four false zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee)
 (g66:0≤ufT .four false bactive zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g68:0≤ufb .four false bactive zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g69:0≤ufH .four false bflat zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 :0≤(((((((0+(2*zk))+((-1)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(7*zi))+(1*zv)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=zZz:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.route,Route.point] at old
 obtain ⟨_,pres,pe⟩:=(prior.2 rfl).2
 have pe0:=pe (by intro h; cases h)
 rcases old with ⟨_,_,or4,ov,og,ox,oy⟩
 exact uBcK (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zs:=zs) (zth:=zth) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  (fun h => cell.data.parity37 h.1 h.2)
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.leading_odd
  cell.g0
  cell.tp
  cell.sharp
  cx
  cu
  cz
  cf
  cg
  (by intro h;exact small h.1 h.2.1 h.2.2.1 (zh/4) (by clear * - h;omega) (by clear * - h;omega))
  red2
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (prior.2 rfl).1
  g65
  g66
  g68
  g69
  or4
  (by clear * - ox;omega)
  ov
  dt.2.2.1
theorem uDNu77 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec:ℤ} {bactive bflat:Bool}
 (cell:Cell .four zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .four zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN .four false false (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd False)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (g65:0≤ufP .four false zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee)
 (g66:0≤ufT .four false bactive zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g68:0≤ufb .four false bactive zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g69:0≤ufH .four false bflat zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 :0≤(((((((((0+(4*zk))+((-1)*zl))+(2*za))+((-2)*zd))+(1*zo))+((-6)*(za%2)))+(18*zi))+(2*zH))+(2*zv)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=zZz:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.route,Route.point] at old
 obtain ⟨_,pres,pe⟩:=(prior.2 rfl).2
 have pe0:=pe (by intro h; cases h)
 rcases old with ⟨_,_,or4,ov,og,ox,oy⟩
 have oji:0≤zo+zi:=by have a:=cell.data.leading;have m:=cell.data.middle;have y:=cell.data.source;have g:=cell.data.factor;have e:=cell.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have z:=cell.data.second_source;have bs:=cell.bs;clear * - bs e z oji;omega
 exact uBcKN77v (zpi:=zpi) (zexc:=zexc) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zs:=zs) (zth:=zth) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  dji
  cell.yr
  (by have p:=cell.data.source;clear * - p;omega)
  (by have p:=cell.data.second_source;clear * - p;omega)
  cell.red
  tr.1
  cy
  cell.g0
  zer.2.2.2.2.1
  cell.node
  cf
  cg
  zer.2.2.1
  cell.data.second_factor
  (fun h => cell.data.parity37 h.1 h.2)
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.leading_odd
  cell.g0
  cell.tp
  cell.sharp
  cx
  cu
  cz
  cf
  cg
  (by intro h;exact small h.1 h.2.1 h.2.2.1 (zh/4) (by clear * - h;omega) (by clear * - h;omega))
  red2
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (prior.2 rfl).1
  g65
  g66
  g68
  g69
  or4
  (by clear * - ox;omega)
  ov
  dt.2.2.1
theorem uDNo {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec:ℤ} {bdeeper beven bfine bflat bpure btop:Bool} {tier:SecTier73}
 (cell:Cell .eight zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .eight zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN .eight false false (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd False)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (g75:0≤grade .eight zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g76:0≤ufS .eight zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g78:0≤ufP .eight false zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee)
 (g80:0≤ufK .eight false false zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g84:0≤ufH .eight false bflat zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g85:0≤ufL .eight false bflat bpure bfine beven zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 (g86:0≤ufY .eight false false bflat bpure bfine beven true bdeeper btop tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 :0≤(((((((((((0+(8*zk))+((-2)*zl))+((-6)*zs))+(3*za))+(4*zd))+((-3)*zo))+((-4)*(za%2)))+(30*zi))+((-16)*zb))+(2*zR))+(4*zH)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=zZz:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.route,Route.point] at old
 obtain ⟨_,pres,pe⟩:=(prior.2 rfl).2
 have pe0:=pe (by intro h; cases h)
 rcases old with ⟨_,_,_,or8,og,ox,oy⟩
 exact uBcE (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  (fun h => cell.data.parity37 h.1 h.2)
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.node
  cell.s0
  (fun h => cell.boost h.1 h.2)
  cell.tp
  cell.ro
  (fun h => cell.one h.1 h.2.1 h.2.2)
  cx
  cy
  cu
  cf
  red2
  zer.1
  zer.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (by clear * - ox;omega)
  dt.1
  g75
  g76
  g78
  g80
  g84
  g85
  g86
theorem uDNp {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec:ℤ} {bdeeper beven bfine bflat bpure btop:Bool} {tier:SecTier73}
 (cell:Cell .eight zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .eight zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN .eight false false (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd False)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (g75:0≤grade .eight zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g77:0≤ufQ .eight false bflat bpure zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g78:0≤ufP .eight false zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee)
 (g80:0≤ufK .eight false false zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g84:0≤ufH .eight false bflat zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g85:0≤ufL .eight false bflat bpure bfine beven zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 (g86:0≤ufY .eight false false bflat bpure bfine beven true bdeeper btop tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 :0≤(((((((((0+(8*zk))+((-10)*zs))+(3*za))+(1*zo))+((-4)*(za%2)))+(29*zi))+((-15)*zb))+(2*zR))+(2*zH)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=zZz:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.route,Route.point] at old
 obtain ⟨_,pres,pe⟩:=(prior.2 rfl).2
 have pe0:=pe (by intro h; cases h)
 rcases old with ⟨_,_,_,or8,og,ox,oy⟩
 exact uBcF (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  (fun h => cell.data.parity37 h.1 h.2)
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.node
  cell.s0
  (fun h => cell.boost h.1 h.2)
  cell.tp
  cell.ro
  (fun h => cell.one h.1 h.2.1 h.2.2)
  cell.red
  cx
  cy
  cu
  cz
  cf
  cg
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (prior.2 rfl).1
  or8
  (by clear * - ox;omega)
  (by clear * - oy;omega)
  (pres true).1
  (pres false).2
  (pres true).2
  g75
  g77
  g78
  g80
  g84
  g85
  g86
theorem uDNq {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec:ℤ} {bdeeper beven bfine bflat bpure btop:Bool} {tier:SecTier73}
 (cell:Cell .eight zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .eight zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN .eight false true (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd False)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (g80:0≤ufQ .eight false bflat bpure zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g81:0≤ufP .eight false zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee)
 (g82:0≤ufT .eight false true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g83:0≤ufK .eight false true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g86:0≤ufh .eight false true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g87:0≤ufH .eight false bflat zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g89:0≤ufY .eight false true bflat bpure bfine beven true bdeeper btop tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 :0≤((((((((((0+(1*zk))+((-1)*zl))+((-2)*zd))+(2*zo))+((-1)*(za%2)))+(4*zi))+((-2)*zb))+(4*zyy))+((-1)*zR))+(2*zw)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=zZz:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.route,Route.point] at old
 obtain ⟨_,pres,pe⟩:=(prior.2 rfl).2
 have pe0:=pe (by intro h; cases h)
 rcases old with ⟨_,_,_,or8,og,ox,oy⟩
 exact uBcG (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  (fun h => cell.data.parity37 h.1 h.2)
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.g1
  cell.node
  cell.par
  cell.s0
  (fun h => cell.boost h.1 h.2)
  cell.tp
  cell.ro
  cell.sharp
  cell.yr
  cell.red
  cx
  cy
  cu
  cz
  cf
  cg
  red2
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (prior.2 rfl).1
  or8
  og
  (by clear * - ox;omega)
  (by clear * - oy;omega)
  dt.2.1
  dt.2.2.1
  dt.2.2.2.1
  dt.2.2.2.2.1
  dt.2.2.2.2.2
  (pres true).1
  pe0
  g80
  g81
  g82
  g83
  g86
  g87
  g89
theorem uDNq77 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec:ℤ} {bdeeper beven bfine bflat bpure btop:Bool} {tier:SecTier73}
 (cell:Cell .eight zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .eight zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN .eight false true (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd False)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (g80:0≤ufQ .eight false bflat bpure zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g81:0≤ufP .eight false zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee)
 (g82:0≤ufT .eight false true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g83:0≤ufK .eight false true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g86:0≤ufh .eight false true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g87:0≤ufH .eight false bflat zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g89:0≤ufY .eight false true bflat bpure bfine beven true bdeeper btop tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 :0≤(((((((((0+(5*zk))+((-4)*zl))+(1*zo))+((-4)*(za%2)))+(20*zi))+((-8)*zb))+(7*zyy))+((-2)*zR))+(3*zw)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=zZz:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.route,Route.point] at old
 obtain ⟨_,pres,pe⟩:=(prior.2 rfl).2
 have pe0:=pe (by intro h; cases h)
 rcases old with ⟨_,_,_,or8,og,ox,oy⟩
 have oji:0≤zo+zi:=by have a:=cell.data.leading;have m:=cell.data.middle;have y:=cell.data.source;have g:=cell.data.factor;have e:=cell.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have z:=cell.data.second_source;have bs:=cell.bs;clear * - bs e z oji;omega
 exact uBcGN77v (zexc:=zexc) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  (by have p:=cell.data.second_source;clear * - p;omega)
  cell.data.second_factor
  tr.1
  cf
  dji
  zer.2.2.2.2.1
  (by have p:=cell.data.source;clear * - p;omega)
  cell.data.second_companion
  cell.node
  cg
  red2
  cell.data.second_wronskian
  cell.data.leading_odd
  cz
  cell.data.companion
  cell.data.quartic
  cell.red
  (fun h => cell.data.parity37 h.1 h.2)
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.g1
  cell.node
  cell.par
  cell.s0
  (fun h => cell.boost h.1 h.2)
  cell.tp
  cell.ro
  cell.sharp
  cell.yr
  cell.red
  cx
  cy
  cu
  cz
  cf
  cg
  red2
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (prior.2 rfl).1
  or8
  og
  (by clear * - ox;omega)
  (by clear * - oy;omega)
  dt.2.1
  dt.2.2.1
  dt.2.2.2.1
  dt.2.2.2.2.1
  dt.2.2.2.2.2
  (pres true).1
  pe0
  g80
  g81
  g82
  g83
  g86
  g87
  g89
theorem uDNr {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec:ℤ} {beven bfine bflat bpure:Bool}
 (cell:Cell .eight zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .eight zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN .eight true true (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd False)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (g80:0≤grade .eight zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g84:0≤ufT .eight true true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g85:0≤ufK .eight true true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g90:0≤ufL .eight true bflat bpure bfine beven zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 :0≤(((((((((((0+(2*zk))+((-1)*zl))+((-1)*zs))+((-4)*zd))+(2*zo))+(1*(za%2)))+(5*zi))+(2*zyy))+((-1)*zR))+(1*zw))+(4*zfee)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=zZz:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.route,Route.point] at old
 obtain ⟨_,pres,pe⟩:=(prior.2 rfl).2
 have pe0:=pe (by intro h; cases h)
 rcases old with ⟨_,_,_,or8,og,ox,oy⟩
 exact uBcH (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zfee:=zfee) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.node
  cell.s0
  cell.tp
  cell.ro
  cell.sharp
  cx
  cy
  cu
  cz
  cf
  cg
  red2
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (prior.2 rfl).1
  or8
  og
  (by clear * - ox;omega)
  (by clear * - oy;omega)
  dt.2.1
  dt.2.2.1
  dt.2.2.2.u₀
  dt.2.2.2.x₀
  dt.2.2.2.y₀
  (pres false).1
  (pres true).1
  g80
  g84
  g85
  g90
theorem uDNr77 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec:ℤ} {beven bfine bflat bpure:Bool}
 (cell:Cell .eight zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .eight zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN .eight true true (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd False)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (g80:0≤grade .eight zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g84:0≤ufT .eight true true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g85:0≤ufK .eight true true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g90:0≤ufL .eight true bflat bpure bfine beven zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 :0≤(((((((0+(19*zk))+((-4)*zl))+((-17)*zs))+(5*za))+((-23)*(za%2)))+(81*zi))+(12*zH)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=zZz:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.route,Route.point] at old
 obtain ⟨_,pres,pe⟩:=(prior.2 rfl).2
 have pe0:=pe (by intro h; cases h)
 rcases old with ⟨_,_,_,or8,og,ox,oy⟩
 have oji:0≤zo+zi:=by have a:=cell.data.leading;have m:=cell.data.middle;have y:=cell.data.source;have g:=cell.data.factor;have e:=cell.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have z:=cell.data.second_source;have bs:=cell.bs;clear * - bs e z oji;omega
 exact uBcHN77v (zexc:=zexc) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zfee:=zfee) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.ke
  cell.par
  dji
  cell.data.parity37
  (by have p:=cell.data.second_source;clear * - p;omega)
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.quartic
  tr.1
  (by have a:=cell.data.second_source;clear * - a;omega)
  cell.node
  cf
  cg
  (by have a:=cell.data.source;clear * - a;omega)
  cell.sharp
  (by have a:=dt.1;have p:=cell.ke;have f:=cell.data.second_factor;clear * - a p f cu;omega)
  (by have p:=cell.par;clear * - ox cx p;omega)
  cell.yr
  cell.data.factor
  cell.data.companion
  cell.red
  cell.ro
  zer.2.2.2.2.1
  cell.boost
  cell.large.1
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.node
  cell.s0
  cell.tp
  cell.ro
  cell.sharp
  cx
  cy
  cu
  cz
  cf
  cg
  red2
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (prior.2 rfl).1
  or8
  og
  (by clear * - ox;omega)
  (by clear * - oy;omega)
  dt.2.1
  dt.2.2.1
  dt.2.2.2.u₀
  dt.2.2.2.x₀
  dt.2.2.2.y₀
  (pres false).1
  (pres true).1
  g80
  g84
  g85
  g90
theorem uDOJ {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec:ℤ} {bactive bdeeper beven bfine bflat bpure btop:Bool} {tier:SecTier73}
 (cell:Cell .ha zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .ha zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN .ha true false (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd False)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (g98:0≤ufY .ha true bactive bflat bpure bfine beven false bdeeper btop tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 (g99:0≤ufY .ha true bactive bflat bpure bfine beven true bdeeper btop tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 :0≤(((((((((((0+(1*zk))+((-1)*zl))+(1*za))+(2*zd))+((-1)*zo))+((-1)*(za%2)))+(5*zi))+((-1)*zb))+(2*zyy))+(1*zv))+(1*zfee)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=zZz:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.route,Route.point] at old
 obtain ⟨_,pres,pe⟩:=(prior.2 rfl).2
 have pe0:=pe (by intro h; cases h)
 exact uBcj (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zfee:=zfee) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  cell.g0
  cell.node
  cell.s0
  (fun h => cell.boost h.1 h.2)
  cell.tp
  cell.red
  cx
  cy
  cu
  cz
  cf
  cg
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (prior.2 rfl).1
  new.1.a
  new.1.c
  new.1.e
  new.1.f
  old.2.1
  old.2.2.2
  dt.a
  dt.b
  (pres false).1
  (pres true).2
  pe0
  g98
  g99
  (by have t:=cell.data.factor;unfold ue5.bZBe;rw [show za+zh-2*zo=zy by omega];exact tr.1)
  (by have t:=cell.data.second_factor;unfold ue5.bZCb;rw [show zo-2*zd=zF by omega];exact tr.2.1)
theorem uDOJ77 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec:ℤ} {bactive bdeeper beven bfine bflat bpure btop:Bool} {tier:SecTier73}
 (cell:Cell .ha zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .ha zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN .ha true false (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd False)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (g98:0≤ufY .ha true bactive bflat bpure bfine beven false bdeeper btop tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 (g99:0≤ufY .ha true bactive bflat bpure bfine beven true bdeeper btop tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 :0≤(((((((((0+(6*zk))+((-4)*zl))+(1*za))+(16*zd))+((-10)*zo))+(7*(za%2)))+(26*zi))+((-14)*zb))+(6*zH)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=zZz:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.route,Route.point] at old
 obtain ⟨_,pres,pe⟩:=(prior.2 rfl).2
 have pe0:=pe (by intro h; cases h)
 have oji:0≤zo+zi:=by have a:=cell.data.leading;have m:=cell.data.middle;have y:=cell.data.source;have g:=cell.data.factor;have e:=cell.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have z:=cell.data.second_source;have bs:=cell.bs;clear * - bs e z oji;omega
 exact uBcjN77v (zexc:=zexc) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zfee:=zfee) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.ke
  cell.par
  dji
  cell.yr
  cell.data.companion
  cell.data.quartic
  cell.data.second_companion
  cf
  cg
  cell.data.factor
  cell.node
  cell.data.parity37
  cell.data.polar
  cell.boost
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  cell.g0
  cell.node
  cell.s0
  (fun h => cell.boost h.1 h.2)
  cell.tp
  cell.red
  cx
  cy
  cu
  cz
  cf
  cg
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (prior.2 rfl).1
  new.1.a
  new.1.c
  new.1.e
  new.1.f
  old.2.1
  old.2.2.2
  dt.a
  dt.b
  (pres false).1
  (pres true).2
  pe0
  g98
  g99
  (by have t:=cell.data.factor;unfold ue5.bZBe;rw [show za+zh-2*zo=zy by omega];exact tr.1)
  (by have t:=cell.data.second_factor;unfold ue5.bZCb;rw [show zo-2*zd=zF by omega];exact tr.2.1)
theorem uDOK {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec:ℤ}
 (cell:Cell .ha zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .ha zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN .ha false false (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd False)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 :0≤(((((((((0+(2*zk))+((-1)*zl))+((-1)*zs))+(1*(za%2)))+(7*zi))+((-2)*zb))+((-1)*zR))+(2*zH))+(2*zw)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=zZz:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.route,Route.point] at old
 obtain ⟨_,pres,pe⟩:=(prior.2 rfl).2
 have pe0:=pe (by intro h; cases h)
 exact uBck (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.node
  cell.par
  cell.s0
  (fun h => cell.boost h.1 h.2)
  cell.tp
  cell.ro
  (fun h => cell.one h.1 h.2.1 h.2.2)
  cell.sharp
  cell.yr
  cell.red
  cx
  cy
  cu
  cz
  cf
  cg
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (prior.2 rfl).1
  new.1.a
  new.1.b
  new.1.c
  new.1.d
  new.1.e
  new.1.f
  new.2.1.x₀
  new.2.1.y₀
  new.2.1.u₁
  (by have t:=cell.data.factor;unfold ue5.bZBe;rw [show za+zh-2*zo=zy by omega];exact tr.1)
theorem uDOK77E {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec:ℤ}
 (cell:Cell .ea zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .ea zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd False)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 :0≤(((((((((0+(7*zk))+((-1)*zl))+(2*za))+((-9)*zd))+(4*zo))+((-7)*(za%2)))+(28*zi))+(7*zH))+(7*zv)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 simp only [Tag.route,Route.point] at old
 obtain ⟨_,pres,pe⟩:=(prior.2 rfl).2
 have pe0:=pe (by intro h; cases h)
 have oji:0≤zo+zi:=by have a:=cell.data.leading;have m:=cell.data.middle;have y:=cell.data.source;have g:=cell.data.factor;have e:=cell.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have z:=cell.data.second_source;have bs:=cell.bs;clear * - bs e z oji;omega
 exact uBckE77v (zv:=zv) (zexc:=zexc) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.ke
  dji
  cell.data.parity37
  (by obtain ⟨q,f,g⟩:=old.2.2.2.2;clear * - f g;omega)
  zer.2.2.2.2.2
  (by have p:=cell.data.source;clear * - p;omega)
  cell.data.second_wronskian
  cell.red
  cell.node
  tr.2.1
  cu
  cz
  cg
  (by have p:=cell.data.second_source;clear * - p;omega)
  cell.data.factor
  cell.data.wronskian
  cell.data.quartic
  cx
  cy
  cf
  cell.ro
  cell.sharp
  (fun he hi hf => pair he hi zd (by have e:=cell.data.second_factor;clear * - e hf;omega))
  cell.tr
  zer.2.2.2.2.1
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.node
  cell.par
  cell.s0
  (fun h => cell.boost h.1 h.2)
  cell.tp
  cell.ro
  (fun h => cell.one h.1 h.2.1 h.2.2)
  cell.sharp
  cell.yr
  cell.red
  cx
  cy
  cu
  cz
  cf
  cg
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (prior.2 rfl).1
  new.1.a
  new.1.b
  new.1.c
  new.1.d
  new.1.e
  new.1.f
  new.2.x₀
  new.2.y₀
  new.2.u₁
  (by have t:=cell.data.factor;unfold ue5.bZBe;rw [show za+zh-2*zo=zy by omega];exact tr.1)
theorem uDOK77 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec:ℤ}
 (cell:Cell .ha zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .ha zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN .ha false false (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd False)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 :0≤((((((((((((0+(5*zk))+((-1)*zl))+((-6)*zs))+(4*zd))+(5*(za%2)))+(23*zi))+((-12)*zb))+(2*zyy))+((-2)*zR))+(4*zH))+(1*zv))+(4*zw)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=zZz:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.route,Route.point] at old
 obtain ⟨_,pres,pe⟩:=(prior.2 rfl).2
 have pe0:=pe (by intro h; cases h)
 have oji:0≤zo+zi:=by have a:=cell.data.leading;have m:=cell.data.middle;have y:=cell.data.source;have g:=cell.data.factor;have e:=cell.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have z:=cell.data.second_source;have bs:=cell.bs;clear * - bs e z oji;omega
 exact uBckN77v (zv:=zv) (zexc:=zexc) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  oji
  dji
  (by have p:=cell.data.second_source;clear * - p;omega)
  cell.data.polar_lower
  cell.data.quartic
  (by have a:=cell.data.second_source;clear * - a;omega)
  dt.1
  (by have g:=old.2.2.2;clear * - g;omega)
  (by have h:=dt.2.1;have p:=new.1.c;clear * - h p;omega)
  (by have h:=dt.2.2.2;have p:=new.1.f;clear * - h p;omega)
  new.2.2
  (by have p:=cell.data.source;clear * - p;omega)
  cell.data.polar
  cell.red
  cell.node
  cz
  cg
  (by have a:=cell.data.source;clear * - a;omega)
  zer.2.2.2.2.2
  cell.data.parity37
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.second_companion
  red2
  cx
  cf
  cell.sharp
  cell.tr
  zer.2.2.2.2.1
  cell.data.companion
  cell.ke
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.node
  cell.par
  cell.s0
  (fun h => cell.boost h.1 h.2)
  cell.tp
  cell.ro
  (fun h => cell.one h.1 h.2.1 h.2.2)
  cell.sharp
  cell.yr
  cell.red
  cx
  cy
  cu
  cz
  cf
  cg
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.1
  zer.2.2.2.2.2
  (prior.2 rfl).1
  new.1.a
  new.1.b
  new.1.c
  new.1.d
  new.1.e
  new.1.f
  new.2.1.x₀
  new.2.1.y₀
  new.2.1.u₁
  (by have t:=cell.data.factor;unfold ue5.bZBe;rw [show za+zh-2*zo=zy by omega];exact tr.1)
theorem uDNs {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec:ℤ} {beven bfine bflag bflat bpure:Bool}
 (cell:Cell .eb zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .eb zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN .eb false false (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd False)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (g78:0≤grade .eb zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g80:0≤ufS .eb zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g85:0≤ufH .eb bflag bflat zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g86:0≤ufi .eb bflag bflat bpure bfine beven zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 :0≤(((((0+(2*zk))+((-1)*zs))+(1*za))+(6*zi))+(2*zv)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=zZz:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
 simp only [Tag.extra] at new
 simp only [Tag.route,Route.point] at old
 obtain ⟨_,pres,pe⟩:=(prior.2 rfl).2
 have pe0:=pe (by intro h; cases h)
 obtain ⟨j,hj,hv⟩:=old.2.2.2.2
 exact uBcI (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  (fun h => cell.data.parity37 h.1 h.2)
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  (by have a:=cell.data.source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.node
  cell.par
  cell.s0
  cell.tp
  cell.ro
  cell.sharp
  cell.red
  cx
  cy
  cu
  cz
  cf
  cg
  red2
  zer.1
  zer.2.1
  zer.2.2.1
  zer.2.2.2.2.2
  (prior.2 rfl).1
  new.1.b
  new.2.1
  new.2.2.1
  new.2.2.2
  (by clear * - hj hv;omega)
  (pres false).2
  (pres true).2
  pe0
  g78
  g80
  g85
  g86
theorem uDOH {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw:ℤ} (cell:Cell .pa zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) {active:Bool} {zfee:ℤ} (det:ulN .pa false active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee) :
  0≤(((((0+(1*zk))+((-1)*zs))+(1*za))+((-2)*(za%2)))+(4*zi)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 have new:=pick.new
 obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
 have hx:x=zX:=by omega
 have hy:y=zY:=by omega
 have hu:u=zU:=by omega
 have hz:z=zZz:=by omega
 subst x y u z
 change (zg-zyy)%2=0 ∧ zX%2=0 ∧ zY%2=0 at dt
 exact uBcg (zF:=zF) (zH:=zH) (zR:=zR) (zT:=zT) (zX:=zX) (zY:=zY) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zy:=zy) (zzd:=zzd) st
  (fun h => cell.data.parity37 h.1 h.2)
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.node
  cx
  cy
  cf
  zer.1
  zer.2.2.1
  zer.2.2.2.2.1
  dt.2.2
theorem uDOI {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw:ℤ} (cell:Cell .pb zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) :
  0≤(((((((((0+(1*zk))+((-1)*zd))+(2*zo))+(1*(za%2)))+(4*zi))+((-1)*zb))+(1*zyy))+((-2)*zT))+(2*zv)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 have new:=pick.new
 change zU%2=0∧(zZz=1→zX≤1) at new
 exact uBch (zF:=zF) (zH:=zH) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zth:=zth) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  cell.g0
  cell.node
  (fun h => cell.boost h.1 h.2)
  cell.ro
  cx
  cy
  cu
  cz
  cf
  cg
  zer.2.1
  zer.2.2.2.2.2
  old
  new.1
  new.2
theorem uDNv {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw:ℤ} (cell:Cell .lg zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) :
  0≤(((((((0+(1*zk))+((-1)*zl))+((-2)*zd))+(1*zo))+((-1)*(za%2)))+(5*zi))+(1*zv)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 have new:=pick.new
 change (zg-zyy)%2=0∧(zX+2*zR)-(zX+2*zR)%2-(zY-(zg-zyy)+2*zR)-(zg-zyy)≤zv ∧ -((zY-(zg-zyy)+2*zR)%2)≤zv at old
 exact uBcL (zF:=zF) (zH:=zH) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zth:=zth) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.quartic
  cell.g0
  cell.node
  cell.tp
  cell.ro
  cx
  cy
  cu
  cz
  cf
  cg
  zer.2.1
  zer.2.2.2.2.2
  (by have h:=old.2.1;omega)
  old.2.2
theorem uDNy {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%32=0)
 (sg:zg1%2=0) (sz:zzd%2=0)
 (debt:zR-zT-(zR-zT)%64≤zPay)
 (down:zg1-zg1%4≤zsec) (con:upC 2 zg1 zzd zsec zR zT zoPhi2)
 :0≤((((((((0+((-1)*zl))+(1*za))+((-1)*zd))+(1*zo))+((-1)*(za%2)))+(2*zi))+(1*zP))+(5*zsec)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 exact uBcN (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zl:=zl) (zm:=zm) (zo:=zo) (zsec:=zsec) (zth:=zth) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane_upper
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.leading_odd
  cell.g0
  cell.g1
  cell.sharper
  cell.yr
  cy
  cu
  cz
  cg
  red2
  non.2.2.2
  gd
  (by clear * - sg sz;omega)
  (by clear * - root;omega)
  down
theorem uDNx {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ} {bactive bflag:Bool}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%32=0)
 (sg:zg1%4=0) (sz:zzd%4=0)
 (debt:zR-zT-(zR-zT)%64≤zPay)
 (g73:0≤grade .nq zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g74:0≤ufS .nq zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g75:0≤ufQ .nq bflag true true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g76:0≤ufP .nq bflag zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee)
 (g78:0≤ufK .nq bflag bactive zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g80:0≤ufH .nq bflag true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g82:0≤ufL .nq bflag true true true true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 :0≤(((((((((((((((0+(8*zk))+((-4)*zl))+((-6)*zs))+(3*za))+(4*zd))+(1*zo))+((-3)*(za%2)))+(36*zi))+((-4)*zb))+(6*zP))+((-5)*zR))+(2*zH))+(2*zT))+(5*zw))+(1*zPay)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 exact uBcM (zF:=zF) (zH:=zH) (zP:=zP) (zPay:=zPay) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zoPhi2:=zoPhi2) (zpi:=zpi) (zs:=zs) (zth:=zth) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  (fun h => cell.data.parity37 h.1 h.2)
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.g1
  cell.node
  cell.par
  cell.s0
  (fun h => cell.boost h.1 h.2)
  cell.tp
  cell.ro
  cell.sharp
  cell.sharper
  cell.yr
  cx
  cy
  cu
  cz
  cf
  cg
  red2
  non.1
  non.2.1
  non.2.2.2
  gd
  (prior.1 rfl)
  (by clear * - root;omega)
  (by clear * - root;omega)
  (by clear * - sg sz;omega)
  (by clear * - root;omega)
  new.2.1
  new.2.2.x₀
  g73
  g74
  g75
  g76
  g78
  g80
  g82
  joint.2.2.2
  choice
  (by clear * - root;omega)
  debt
  (by clear * - sg sz;omega)
  (by have t:=cell.data.factor;unfold ue5.bZBe;rw [show za+zh-2*zo=zy by omega];exact tr.1)
  (by have t:=cell.data.second_factor;unfold ue5.bZCb;rw [show zo-2*zd=zF by omega];exact tr.2.1)
  sdef
  (by unfold ue5.bZCU;rw[sub_add_cancel];exact joint.1)
  joint.2.1
  (by unfold ue5.bZAe;rw[sub_add_cancel,sub_add_cancel];exact joint.2.2.1)
theorem uDN0 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%64=0)
 (sg:zg1%2=0) (sz:zzd%2=0)
 (down:zg1-zg1%4≤zsec) (con:upC 2 zg1 zzd zsec zR zT zoPhi2)
 :0≤(((((((0+(2*za))+(2*zd))+((-2)*(za%2)))+(2*zi))+(1*zR))+(1*zT))+(6*zsec)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 exact uBcP (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (zpi:=zpi) (zsec:=zsec) (zth:=zth) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  cell.g1
  cell.sharper
  cell.yr
  cx
  cu
  cz
  cf
  cg
  red2
  (by clear * - sg sz;omega)
  (by clear * - root;omega)
  down
theorem uDNz {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ} {bactive bflag:Bool}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%64=0)
 (sg:zg1%4=0) (sz:zzd%4=0)
 (g73:0≤grade .nq zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g74:0≤ufS .nq zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g75:0≤ufQ .nq bflag true true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g76:0≤ufP .nq bflag zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee)
 (g78:0≤ufK .nq bflag bactive zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g80:0≤ufH .nq bflag true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g82:0≤ufL .nq bflag true true true true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 :0≤((((((((((((0+(15*zk))+((-5)*zl))+((-21)*zs))+(7*za))+(7*zd))+(3*zo))+((-7)*(za%2)))+(53*zi))+(13*zP))+((-8)*zR))+(6*zH))+(8*zw)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 exact uBcO (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  (fun h => cell.data.parity37 h.1 h.2)
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.g1
  cell.node
  cell.s0
  cell.tp
  cell.ro
  cell.sharp
  cell.sharper
  cell.yr
  cell.red
  cx
  cy
  cu
  cz
  cf
  cg
  (by intro h;exact pair h.1 h.2.1 (zo/2) (by clear * - h;omega))
  red2
  non.1
  non.2.1
  gd
  (prior.1 rfl)
  (by clear * - sg sz;omega)
  (by clear * - root;omega)
  new.2.1
  new.2.2.x₀
  new.2.2.y₀
  g73
  g74
  g75
  g76
  g78
  g80
  g82
  joint.2.2.2
  choice
  (by clear * - root;omega)
theorem uDN2 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%16=0)
 (sg:zg1%2=0) (sz:zzd%2=0)
 (debt:zR-zT-(zR-zT)%32≤zPay)
 (down:zg1-zg1%4≤zsec) (con:upC 2 zg1 zzd zsec zR zT zoPhi2)
 :0≤(((((((0+((-1)*zl))+(1*za))+(2*zd))+((-1)*(za%2)))+(2*zi))+(2*zP))+(3*zsec)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 exact uBcR (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zsec:=zsec) (zth:=zth) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.leading_odd
  cell.g1
  cell.node
  cell.sharper
  cell.yr
  cx
  cu
  cz
  cf
  cg
  red2
  non.2.2.2
  gd
  (by clear * - root;omega)
  (by clear * - sg sz;omega)
  down
theorem uDN277 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%16=0)
 (sg:zg1%2=0) (sz:zzd%2=0)
 (debt:zR-zT-(zR-zT)%32≤zPay)
 (down:zg1-zg1%4≤zsec) (con:upC 2 zg1 zzd zsec zR zT zoPhi2)
 :0≤((((((((0+((-2)*zl))+(1*za))+(7*zd))+((-2)*zo))+((-1)*(za%2)))+(8*zi))+(3*zP))+(10*zsec)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 have oji:0≤zo+zi:=by have a:=cell.data.leading;have m:=cell.data.middle;have y:=cell.data.source;have g:=cell.data.factor;have e:=cell.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have z:=cell.data.second_source;have bs:=cell.bs;clear * - bs e z oji;omega
 exact uBcRN77v (zoPhi2:=zoPhi2) (zpi:=zpi) (zs:=zs) (zexc:=zexc) (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zsec:=zsec) (zth:=zth) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.par
  non.2.2.1
  gd
  cell.g0
  cell.data.denominator
  non.1
  joint.2.2.2
  tr.1
  tr.2.1
  cell.data.factor
  cell.data.second_factor
  cy
  (by have p:=cell.data.source;clear * - p;omega)
  (by have p:=cell.data.second_source;clear * - p;omega)
  cell.red
  dji
  pol.2.2
  cell.node
  oji
  non.2.1
  cg
  cell.data.polar
  non.2.2.2
  joint.1
  joint.2.2.1
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.leading_odd
  cell.g1
  cell.node
  cell.sharper
  cell.yr
  cx
  cu
  cz
  cf
  cg
  red2
  non.2.2.2
  gd
  (by clear * - root;omega)
  (by clear * - sg sz;omega)
  down
theorem uDN1 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ} {bactive bflag:Bool}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%16=0)
 (sg:zg1%4=0) (sz:zzd%4=0)
 (debt:zR-zT-(zR-zT)%32≤zPay)
 (g73:0≤grade .nq zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g74:0≤ufS .nq zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g75:0≤ufQ .nq bflag true true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g76:0≤ufP .nq bflag zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee)
 (g78:0≤ufK .nq bflag bactive zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g80:0≤ufH .nq bflag true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g82:0≤ufL .nq bflag true true true true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 :0≤(((((((((((((0+(10*zk))+((-3)*zl))+((-11)*zs))+(5*za))+(2*zd))+(1*zo))+((-5)*(za%2)))+(34*zi))+((-10)*zb))+(4*zP))+((-3)*zR))+(1*zH))+(4*zw)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 exact uBcQ (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zoPhi2:=zoPhi2) (zpi:=zpi) (zs:=zs) (zth:=zth) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.g1
  cell.node
  (fun h => cell.boost h.1 h.2)
  cell.tp
  cell.ro
  (fun h => cell.one h.1 h.2.1 h.2.2)
  cell.sharp
  cell.sharper
  cell.yr
  cell.red
  cx
  cy
  cu
  cz
  cf
  cg
  red2
  non.1
  non.2.1
  gd
  (prior.1 rfl)
  (by clear * - root;omega)
  (by clear * - root;omega)
  (by clear * - root;omega)
  new.2.1
  new.2.2.x₀
  g73
  g74
  g75
  g76
  g78
  g80
  g82
  joint.2.2.2
  (by clear * - sg sz;omega)
  (by have t:=cell.data.factor;unfold ue5.bZBe;rw [show za+zh-2*zo=zy by omega];exact tr.1)
  (by have t:=cell.data.second_factor;unfold ue5.bZCb;rw [show zo-2*zd=zF by omega];exact tr.2.1)
  (by have t:=cell.data.factor;have u:=cell.data.second_factor;unfold ue5.bZCs;rw [show za+zh-2*zo=zy by omega,show zo-2*zd=zF by omega];exact tr.2.2 trivial)
  sdef
  (by unfold ue5.bZCU;rw[sub_add_cancel];exact joint.1)
  joint.2.1
  (by unfold ue5.bZAe;rw[sub_add_cancel,sub_add_cancel];exact joint.2.2.1)
  pol.1
  pol.2.1
  (by rw[sub_add_cancel];exact pol.2.2)
theorem uDN177 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ} {bactive bflag:Bool}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%16=0)
 (sg:zg1%4=0) (sz:zzd%4=0)
 (debt:zR-zT-(zR-zT)%32≤zPay)
 (g73:0≤grade .nq zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g74:0≤ufS .nq zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g75:0≤ufQ .nq bflag true true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g76:0≤ufP .nq bflag zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee)
 (g78:0≤ufK .nq bflag bactive zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g80:0≤ufH .nq bflag true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g82:0≤ufL .nq bflag true true true true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 :0≤(((((((((((((((0+(16*zk))+((-5)*zl))+((-15)*zs))+(13*za))+(16*zd))+(3*zo))+((-13)*(za%2)))+(72*zi))+((-24)*zb))+(22*zP))+((-7)*zR))+(1*zH))+(10*zT))+(8*zw))+(1*zexc)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 have oji:0≤zo+zi:=by have a:=cell.data.leading;have m:=cell.data.middle;have y:=cell.data.source;have g:=cell.data.factor;have e:=cell.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have z:=cell.data.second_source;have bs:=cell.bs;clear * - bs e z oji;omega
 exact uBcQN77v (zexc:=zexc) (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zoPhi2:=zoPhi2) (zpi:=zpi) (zs:=zs) (zth:=zth) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  exc0
  cell.ke
  cell.par
  non.2.2.1
  joint.1
  joint.2.1
  cell.data.leading_odd
  dji
  oji
  pol.2.2
  exc1
  sg
  red2
  cell.s0
  (tr.2.2 trivial)
  cf
  cg
  sdef
  cell.data.companion
  cx
  cy
  cu
  cell.data.quartic
  cell.node
  cell.sharper
  (fun he hi hf => pair he hi zd (by have e:=cell.data.second_factor;clear * - e hf;omega))
  non.2.2.2
  cell.tr
  joint.2.2.1
  cell.red
  cell.g0
  cell.data.factor
  cell.data.second_wronskian
  (by have p:=cell.data.source;clear * - p;omega)
  cz
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.g1
  cell.node
  (fun h => cell.boost h.1 h.2)
  cell.tp
  cell.ro
  (fun h => cell.one h.1 h.2.1 h.2.2)
  cell.sharp
  cell.sharper
  cell.yr
  cell.red
  cx
  cy
  cu
  cz
  cf
  cg
  red2
  non.1
  non.2.1
  gd
  (prior.1 rfl)
  (by clear * - root;omega)
  (by clear * - root;omega)
  (by clear * - root;omega)
  new.2.1
  new.2.2.x₀
  g73
  g74
  g75
  g76
  g78
  g80
  g82
  joint.2.2.2
  (by clear * - sg sz;omega)
  (by have t:=cell.data.factor;unfold ue5.bZBe;rw [show za+zh-2*zo=zy by omega];exact tr.1)
  (by have t:=cell.data.second_factor;unfold ue5.bZCb;rw [show zo-2*zd=zF by omega];exact tr.2.1)
  (by have t:=cell.data.factor;have u:=cell.data.second_factor;unfold ue5.bZCs;rw [show za+zh-2*zo=zy by omega,show zo-2*zd=zF by omega];exact tr.2.2 trivial)
  sdef
  (by unfold ue5.bZCU;rw[sub_add_cancel];exact joint.1)
  joint.2.1
  (by unfold ue5.bZAe;rw[sub_add_cancel,sub_add_cancel];exact joint.2.2.1)
  pol.1
  pol.2.1
  (by rw[sub_add_cancel];exact pol.2.2)
theorem uDN3 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%8=0)
 (sg:zg1%1=0) (sz:zzd%1=0)
 (debt:zR-zT-(zR-zT)%16≤zPay)
 (down:zg1-zg1%2≤zsec) (con:upC 1 zg1 zzd zsec zR zT zoPhi2)
 :0≤(((((((0+((-1)*zl))+(1*za))+(2*zd))+((-1)*(za%2)))+(3*zi))+(2*zP))+(3*zsec)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 exact uBcS (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zl:=zl) (zm:=zm) (zo:=zo) (zsec:=zsec) (zth:=zth) (zy:=zy) (zyy:=zyy) st
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.leading_odd
  cell.g1
  cell.node
  cell.sharper
  cell.yr
  cy
  cu
  cz
  cg
  non.2.2.2
  gd
  (by clear * - root;omega)
  down
theorem uDN377 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%8=0)
 (sg:zg1%1=0) (sz:zzd%1=0)
 (debt:zR-zT-(zR-zT)%16≤zPay)
 (down:zg1-zg1%2≤zsec) (con:upC 1 zg1 zzd zsec zR zT zoPhi2)
 :0≤(((((((((0+((-1)*zl))+(1*za))+(4*zd))+((-1)*zo))+((-1)*(za%2)))+(6*zi))+(1*zP))+(1*zexc))+(5*zsec)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 have oji:0≤zo+zi:=by have a:=cell.data.leading;have m:=cell.data.middle;have y:=cell.data.source;have g:=cell.data.factor;have e:=cell.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have z:=cell.data.second_source;have bs:=cell.bs;clear * - bs e z oji;omega
 exact uBcSN77v (zX:=zX) (zk:=zk) (zoPhi2:=zoPhi2) (zpi:=zpi) (zs:=zs) (zzd:=zzd) (zexc:=zexc) (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zl:=zl) (zm:=zm) (zo:=zo) (zsec:=zsec) (zth:=zth) (zy:=zy) (zyy:=zyy) st
  exc0
  red2
  cell.g0
  cell.data.denominator
  non.1
  tr.1
  joint.1
  sdef
  cell.data.factor
  cell.data.second_factor
  cx
  (by have p:=cell.data.source;clear * - p;omega)
  (by have p:=cell.data.second_source;clear * - p;omega)
  cell.data.determinant
  cell.data.polar
  cell.data.quartic
  cell.data.second_companion
  cell.red
  tr.2.1
  cf
  dji
  oji
  pol.2.2
  exc1
  cell.par
  joint.2.2.2
  cell.tp
  cell.data.fourth
  cell.node
  cell.sharp
  non.2.1
  cg
  cell.data.polar_lower
  non.2.2.2
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.leading_odd
  cell.g1
  cell.node
  cell.sharper
  cell.yr
  cy
  cu
  cz
  cg
  non.2.2.2
  gd
  (by clear * - root;omega)
  down
theorem uDN4 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%8=0)
 (sg:zg1%1=0) (sz:zzd%1=0)
 (debt:zR-zT-(zR-zT)%16≤zPay)
 (down:zg1-zg1%2≤zsec) (con:upC 1 zg1 zzd zsec zR zT zoPhi2)
 :0≤((((((0+(1*zk))+((-1)*zl))+(3*zi))+((-1)*zR))+(1*zw))+(2*zsec)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 exact uBcT (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zsec:=zsec) (zth:=zth) (zw:=zw) (zy:=zy) (zyy:=zyy) st
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  cell.g1
  cell.yr
  cx
  cy
  cu
  cz
  cf
  cg
  (by clear * - root;omega)
  down
  new.2.1
  new.2.2.x₀
theorem uDN7 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ} {bactive bflag:Bool}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%8=0)
 (sg:zg1%2=0) (sz:zzd%2=0)
 (debt:zR-zT-(zR-zT)%16≤zPay)
 (down:zg1-zg1%4≤zsec) (con:upC 2 zg1 zzd zsec zR zT zoPhi2)
 (g73:0≤grade .nq zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g74:0≤ufS .nq zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g75:0≤ufQ .nq bflag true true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g76:0≤ufP .nq bflag zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee)
 (g78:0≤ufK .nq bflag bactive zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g80:0≤ufH .nq bflag true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g81:0≤ufi .nq bflag true true false true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 (g82:0≤ufL .nq bflag true true false true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 :0≤((((((((((((((0+(19*zk))+((-3)*zl))+((-25)*zs))+(8*za))+(13*zd))+(1*zo))+((-8)*(za%2)))+(84*zi))+((-17)*zb))+(15*zP))+((-3)*zR))+(4*zT))+(4*zw))+(2*zPay)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 exact uBcW (zF:=zF) (zH:=zH) (zP:=zP) (zPay:=zPay) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zoPhi2:=zoPhi2) (zpi:=zpi) (zs:=zs) (zth:=zth) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.g1
  cell.node
  cell.par
  cell.s0
  (fun h => cell.boost h.1 h.2)
  cell.tp
  cell.ro
  cell.sharp
  cell.sharper
  cell.yr
  cell.red
  cx
  cy
  cu
  cz
  cf
  cg
  red2
  non.1
  non.2.1
  non.2.2.2
  gd
  (prior.1 rfl)
  (by clear * - root;omega)
  (by clear * - root;omega)
  debt
  (by clear * - sg sz;omega)
  (by clear * - root;omega)
  new.2.1
  new.2.2.x₀
  new.2.2.y₀
  new.2.2.u₁
  g73
  g74
  g75
  g76
  g78
  g80
  g81
  g82
  joint.2.2.2
  choice
  (by have t:=cell.data.factor;unfold ue5.bZBe;rw [show za+zh-2*zo=zy by omega];exact tr.1)
  (by have t:=cell.data.second_factor;unfold ue5.bZCb;rw [show zo-2*zd=zF by omega];exact tr.2.1)
  (by have t:=cell.data.factor;have u:=cell.data.second_factor;unfold ue5.bZCs;rw [show za+zh-2*zo=zy by omega,show zo-2*zd=zF by omega];exact tr.2.2 trivial)
  sdef
  (by unfold ue5.bZCU;rw[sub_add_cancel];exact joint.1)
  joint.2.1
  (by unfold ue5.bZAe;rw[sub_add_cancel,sub_add_cancel];exact joint.2.2.1)
  pol.1
  (by rw[sub_add_cancel];exact pol.2.2)
theorem uDN8 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ} {bactive bflag:Bool}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%8=0)
 (sg:zg1%2=0) (sz:zzd%2=0)
 (debt:zR-zT-(zR-zT)%16≤zPay)
 (down:zg1-zg1%4≤zsec) (con:upC 2 zg1 zzd zsec zR zT zoPhi2)
 (g73:0≤grade .nq zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g74:0≤ufS .nq zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g75:0≤ufQ .nq bflag true true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g76:0≤ufP .nq bflag zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee)
 (g77:0≤ufT .nq bflag bactive zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g79:0≤ufb .nq bflag bactive zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g80:0≤ufH .nq bflag true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g82:0≤ufL .nq bflag true true false true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 :0≤((((((((((((0+(2*zk))+((-1)*zl))+((-2)*zs))+(1*zd))+(1*zo))+(9*zi))+(3*zP))+((-2)*zR))+(2*zH))+(1*zT))+(2*zw))+(1*zexc)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 exact uBcX (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zexc:=zexc) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zoPhi2:=zoPhi2) (zpi:=zpi) (zs:=zs) (zth:=zth) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  (fun h => cell.data.parity37 h.1 h.2)
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.g1
  cell.node
  cell.par
  cell.s0
  cell.tp
  cell.ro
  cell.sharp
  cell.sharper
  cell.yr
  cell.red
  cx
  cy
  cu
  cz
  cf
  cg
  exc0
  (fun h => exc1 h.1 h.2.1 h.2.2.1 h.2.2.2)
  red2
  non.1
  non.2.1
  non.2.2.1
  non.2.2.2
  gd
  (prior.1 rfl)
  (by clear * - root;omega)
  (by clear * - root;omega)
  new.2.1
  new.2.2.x₀
  new.2.2.y₀
  g73
  g74
  g75
  g76
  g77
  g79
  g80
  g82
  joint.2.2.2
  choice
  (by clear * - sg sz;omega)
  (by clear * - sg sz;omega)
  (by have t:=cell.data.factor;unfold ue5.bZBe;rw [show za+zh-2*zo=zy by omega];exact tr.1)
  (by have t:=cell.data.second_factor;unfold ue5.bZCb;rw [show zo-2*zd=zF by omega];exact tr.2.1)
  (by have t:=cell.data.factor;have u:=cell.data.second_factor;unfold ue5.bZCs;rw [show za+zh-2*zo=zy by omega,show zo-2*zd=zF by omega];exact tr.2.2 trivial)
  sdef
  (by unfold ue5.bZCU;rw[sub_add_cancel];exact joint.1)
  joint.2.1
  (by unfold ue5.bZAe;rw[sub_add_cancel,sub_add_cancel];exact joint.2.2.1)
  con.2.2.1
  pol.1
  (by rw[sub_add_cancel];exact pol.2.2)
theorem uDN9 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%8=0)
 (sg:zg1%4=0) (sz:zzd%4=0)
 (debt:zR-zT-(zR-zT)%16≤zPay)
 (down:zg1-zg1%8≤zsec) (con:upC 4 zg1 zzd zsec zR zT zoPhi2)
 :0≤((((((((((0+(2*zk))+((-1)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(9*zi))+((-2)*zb))+(1*zP))+(2*zT))+(1*zPay)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 exact uBcY (zF:=zF) (zH:=zH) (zP:=zP) (zPay:=zPay) (zQ:=zQ) (zR:=zR) (zT:=zT) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.g1
  cell.node
  (fun h => cell.boost h.1 h.2)
  cell.sharper
  cell.yr
  (by intro h;exact pair h.1 h.2.1 (zo/2) (by clear * - h;omega))
  (by clear * - root;omega)
  debt
  joint.2.2.2
  (by clear * - sg sz;omega)
theorem uDN977 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%8=0)
 (sg:zg1%4=0) (sz:zzd%4=0)
 (debt:zR-zT-(zR-zT)%16≤zPay)
 (down:zg1-zg1%8≤zsec) (con:upC 4 zg1 zzd zsec zR zT zoPhi2)
 :0≤(((((((((((0+(3*zk))+((-4)*zs))+(2*za))+(2*zd))+(1*zo))+((-2)*(za%2)))+(16*zi))+((-4)*zb))+(3*zP))+(2*zT))+(1*zPay)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 have oji:0≤zo+zi:=by have a:=cell.data.leading;have m:=cell.data.middle;have y:=cell.data.source;have g:=cell.data.factor;have e:=cell.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have z:=cell.data.second_source;have bs:=cell.bs;clear * - bs e z oji;omega
 exact uBcYN77v (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (zl:=zl) (zoPhi2:=zoPhi2) (zexc:=zexc) (zF:=zF) (zH:=zH) (zP:=zP) (zPay:=zPay) (zQ:=zQ) (zR:=zR) (zT:=zT) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  red2
  non.1
  tr.1
  tr.2.1
  cell.tp
  (by have p:=cell.data.second_source;clear * - p;omega)
  cell.data.polar_lower
  cell.red
  dji
  pol.2.2
  non.2.2.2
  cell.ke
  cell.node
  oji
  cell.ro
  cell.sharper
  (fun he hi hf => pair he hi zd (by have e:=cell.data.second_factor;clear * - e hf;omega))
  joint.2.2.2
  cg
  joint.1
  sdef
  cx
  cu
  cz
  cf
  non.2.1
  cell.data.second_factor
  cell.data.polar
  cell.data.quartic
  cell.boost
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.g1
  cell.node
  (fun h => cell.boost h.1 h.2)
  cell.sharper
  cell.yr
  (by intro h;exact pair h.1 h.2.1 (zo/2) (by clear * - h;omega))
  (by clear * - root;omega)
  debt
  joint.2.2.2
  (by clear * - sg sz;omega)
theorem uDOA {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%8=0)
 (sg:zg1%4=0) (sz:zzd%4=0)
 (debt:zR-zT-(zR-zT)%16≤zPay)
 (down:zg1-zg1%8≤zsec) (con:upC 4 zg1 zzd zsec zR zT zoPhi2)
 (g73:0≤grade .nq zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 :0≤(((((((0+(2*zk))+((-1)*zl))+((-1)*zs))+(6*zi))+((-1)*zR))+(1*zH))+(1*zw)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 exact uBcZ (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.leading_odd
  cell.data.quartic
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g1
  cell.node
  cell.s0
  cell.tp
  cell.yr
  cx
  cy
  cu
  cz
  cf
  cg
  (by clear * - root;omega)
  new.2.1
  new.2.2.x₀
  g73
  joint.2.2.2
  (by clear * - sg sz;omega)
theorem uDN5 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%8=0)
 (sg:zg1%8=0) (sz:zzd%8=0)
 (debt:zR-zT-(zR-zT)%16≤zPay)
 :0≤(((((((((0+(2*zk))+((-1)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(7*zi))+(1*zP))+(2*zT))+(1*zPay)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 exact uBcU (zF:=zF) (zH:=zH) (zP:=zP) (zPay:=zPay) (zQ:=zQ) (zR:=zR) (zT:=zT) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zy:=zy) (zzd:=zzd) st
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.node
  cell.sharper
  (by intro h;exact pair h.1 h.2.1 (zo/2) (by clear * - h;omega))
  non.1
  non.2.1
  non.2.2.2
  (by clear * - root;omega)
  debt
  (by clear * - sg sz;omega)
theorem uDN5v {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%8=0)
 (sg:zg1%8=0) (sz:zzd%8=0)
 (debt:zR-zT-(zR-zT)%16≤zPay)
 :0≤(((((((((((0+(6*zk))+((-1)*zl))+((-3)*zs))+(4*za))+(3*zd))+(1*zo))+((-4)*(za%2)))+(24*zi))+(5*zP))+(6*zT))+(3*zPay)):=by
 have st:uev ze zi zb zH:=by
  have b:=cell.bs
  have H:=cell.h0
  have h:=cell.hc
  have e:=cell.hh
  have U:=cell.data.site
  unfold uev
  omega
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 exact uBcUv (zF:=zF) (zH:=zH) (zP:=zP) (zPay:=zPay) (zQ:=zQ) (zR:=zR) (zT:=zT) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zy:=zy) (zzd:=zzd) (zl:=zl) (zyy:=zyy) (zX:=zX) (zY:=zY) (zU:=zU) (zZz:=zZz) (zoPhi2:=zoPhi2) (zexc:=zexc) st pol.2.1 gd red2 cell.yr cell.g0 cell.g1 cell.s0 tr.2.1 cf cg joint.2.1 sdef cell.data.wronskian cell.data.companion cx cy cu cz pol.1 joint.2.2.2 (tr.2.2 trivial) joint.1 joint.2.2.1 cell.data.factor tr.1 cell.tr cell.data.second_factor
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.node
  cell.sharper
  (by intro h;exact pair h.1 h.2.1 (zo/2) (by clear * - h;omega))
  non.1
  non.2.1
  non.2.2.2
  (by clear * - root;omega)
  debt
  (by clear * - sg sz;omega)
theorem uDN6 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%8=0)
 (sg:zg1%8=0) (sz:zzd%8=0)
 (debt:zR-zT-(zR-zT)%16≤zPay)
 :0≤(((((((0+(2*zk))+((-1)*zl))+((-1)*zs))+(6*zi))+((-1)*zR))+(1*zH))+(1*zw)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 exact uBcV (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zw:=zw) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.g1
  cell.yr
  cx
  cy
  cu
  cz
  cf
  cg
  (by clear * - root;omega)
  new.2.1
  new.2.2.x₀
  (by clear * - sg sz;omega)
theorem uDOC {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%4=0)
 (sg:zg1%1=0) (sz:zzd%1=0)
 (debt:zR-zT-(zR-zT)%8≤zPay)
 (down:zg1-zg1%2≤zsec) (con:upC 1 zg1 zzd zsec zR zT zoPhi2)
 :0≤(((((((0+((-1)*zl))+(1*za))+(2*zd))+((-1)*(za%2)))+(3*zi))+(2*zP))+(3*zsec)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 exact uBcb (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zl:=zl) (zm:=zm) (zo:=zo) (zsec:=zsec) (zth:=zth) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.leading_odd
  cell.g1
  cell.node
  cell.sharper
  cy
  cu
  cz
  cg
  non.2.2.2
  (by clear * - root;omega)
  joint.2.2.2
  down
  (by have t:=cell.data.factor;unfold ue5.bZBe;rw [show za+zh-2*zo=zy by omega];exact tr.1)
theorem uDOC77F {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%1=0)
 (debt:zR-zT-(zR-zT)%4≤zPay)
 :0≤(((((((0+(1*zk))+((-2)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(4*zi))+(1*zP)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 have oji:0≤zo+zi:=by have a:=cell.data.leading;have m:=cell.data.middle;have y:=cell.data.source;have g:=cell.data.factor;have e:=cell.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have z:=cell.data.second_source;have bs:=cell.bs;clear * - bs e z oji;omega
 exact uBcbFN77v (zPay:=zPay) (zX:=zX) (zk:=zk) (zoPhi2:=zoPhi2) (zpi:=zpi) (zs:=zs) (zw:=zw) (zexc:=zexc) (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zl:=zl) (zm:=zm) (zo:=zo) (zsec:=zsec) (zth:=zth) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  non.1
  (prior.1 rfl)
  tr.1
  joint.1
  joint.2.1
  joint.2.2.1
  sdef
  cell.data.factor
  cx
  cell.tp
  cell.data.determinant
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  cell.data.fourth
  cell.data.second_companion
  cf
  dji
  oji
  pol.2.2
  gd
  cell.tr
  cg
  cell.data.companion
  cz
  cell.red
  cell.node
  cell.ro
  (by have a:=cell.data.source;clear * - a;omega)
  cell.sharp
  (fun he hi hf => pair he hi zd (by have e:=cell.data.second_factor;clear * - e hf;omega))
  joint.2.2.2
  cell.ke
  non.2.1
  (tr.2.2 trivial)
  cell.boost
  cell.sharper
  non.2.2.2
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.leading_odd
  cell.g1
  cell.node
  cell.sharper
  cy
  cu
  cz
  cg
  non.2.2.2
  (by omega)
  joint.2.2.2
  (by omega)
  (by have t:=cell.data.factor;unfold ue5.bZBe;rw [show za+zh-2*zo=zy by omega];exact tr.1)
theorem uDOC77 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%4=0)
 (sg:zg1%1=0) (sz:zzd%1=0)
 (debt:zR-zT-(zR-zT)%8≤zPay)
 (down:zg1-zg1%2≤zsec) (con:upC 1 zg1 zzd zsec zR zT zoPhi2)
 :0≤((((((((((0+(3*zk))+((-2)*zl))+((-2)*zs))+(10*zd))+((-2)*zo))+(20*zi))+((-6)*zb))+(6*zP))+(2*zT))+(3*zsec)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 have oji:0≤zo+zi:=by have a:=cell.data.leading;have m:=cell.data.middle;have y:=cell.data.source;have g:=cell.data.factor;have e:=cell.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have z:=cell.data.second_source;have bs:=cell.bs;clear * - bs e z oji;omega
 exact uBcbN77v (zX:=zX) (zk:=zk) (zoPhi2:=zoPhi2) (zpi:=zpi) (zs:=zs) (zexc:=zexc) (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zl:=zl) (zm:=zm) (zo:=zo) (zsec:=zsec) (zth:=zth) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.ke
  cell.par
  red2
  cell.yr
  cell.g0
  non.1
  tr.2.1
  cf
  cg
  joint.1
  sdef
  cell.data.factor
  cx
  cz
  cell.tp
  cell.data.determinant
  cell.data.quartic
  cell.data.fourth
  cell.red
  dji
  oji
  cell.ro
  (by have a:=cell.data.source;clear * - a;omega)
  pol.2.2
  cell.tr
  joint.2.2.2
  joint.2.1
  joint.2.2.1
  cell.node
  (fun he hi hf => pair he hi zd (by have e:=cell.data.second_factor;clear * - e hf;omega))
  non.2.2.1
  gd
  non.2.1
  non.2.2.2
  (tr.2.2 trivial)
  cell.data.polar
  cell.data.polar_lower
  cell.boost
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.leading_odd
  cell.g1
  cell.node
  cell.sharper
  cy
  cu
  cz
  cg
  non.2.2.2
  (by clear * - root;omega)
  joint.2.2.2
  down
  (by have t:=cell.data.factor;unfold ue5.bZBe;rw [show za+zh-2*zo=zy by omega];exact tr.1)
theorem uDOB {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%4=0)
 (sg:zg1%2=0) (sz:zzd%2=0)
 (debt:zR-zT-(zR-zT)%8≤zPay)
 :0≤(((((((((0+(2*zk))+((-1)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(7*zi))+(1*zP))+(2*zT))+(1*zPay)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 exact uBca (zF:=zF) (zH:=zH) (zP:=zP) (zPay:=zPay) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.g1
  cell.node
  cell.tp
  cell.sharper
  cell.yr
  cx
  cu
  cz
  cf
  cg
  non.1
  non.2.1
  non.2.2.2
  (by clear * - root;omega)
  debt
  joint.2.2.2
  (by clear * - sg sz;omega)
theorem uDOD {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ} {bactive bflag:Bool}
 (cell:Cell .nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%32=0)
 (sg:zg1%8=0) (sz:zzd%8=0)
 (debt:zR-zT-(zR-zT)%64≤zPay)
 (down:zg1-zg1%16≤zsec) (con:upC 8 zg1 zzd zsec zR zT zoPhi2)
 (g71:0≤grade .nr zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g72:0≤ue7 .nr zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g74:0≤ufQ .nr bflag true true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g75:0≤ufT .nr bflag bactive zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g76:0≤ufK .nr bflag bactive zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g77:0≤ufb .nr bflag bactive zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g78:0≤ufH .nr bflag true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g80:0≤ufL .nr bflag true true true true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 :0≤(((((((((((((((0+(2*zk))+((-1)*zl))+((-3)*zs))+(1*za))+(3*zd))+(1*zo))+((-1)*(za%2)))+(8*zi))+(4*zyy))+(1*zP))+((-1)*zR))+(2*zH))+(2*zv))+(2*zexc))+(2*zsec)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 exact uBcc (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zexc:=zexc) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zoPhi2:=zoPhi2) (zpi:=zpi) (zs:=zs) (zsec:=zsec) (zth:=zth) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  (fun h => cell.data.parity37 h.1 h.2)
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.g1
  cell.node
  cell.par
  cell.tp
  cell.ro
  cell.sharp
  cell.sharper
  cell.yr
  cell.red
  cx
  cy
  cu
  cz
  cf
  cg
  exc0
  (fun h => exc1 h.1 h.2.1 h.2.2.1 h.2.2.2)
  red2
  non.1
  non.2.1
  non.2.2.1
  non.2.2.2
  gd
  (prior.1 rfl)
  new.2.1
  new.2.2.a
  new.2.2.b
  (pick.quo rfl)
  g71
  g72
  g74
  g75
  g76
  g77
  g78
  g80
  joint.2.2.2
  choice
  (by clear * - root;omega)
  (by clear * - sg sz;omega)
  (by clear * - sg sz;omega)
  down
  (by have t:=cell.data.factor;unfold ue5.bZBe;rw [show za+zh-2*zo=zy by omega];exact tr.1)
  (by have t:=cell.data.second_factor;unfold ue5.bZCb;rw [show zo-2*zd=zF by omega];exact tr.2.1)
  (max_le con.2.1 (by rw[sdef];exact con.2.2.2.2))
  sdef
  (by unfold ue5.bZCU;rw[sub_add_cancel];exact joint.1)
  joint.2.1
  (by unfold ue5.bZAe;rw[sub_add_cancel,sub_add_cancel];exact joint.2.2.1)
  con.2.2.1
  con.2.2.2.1
  pol.1
  pol.2.1
  (by rw[sub_add_cancel];exact pol.2.2)
theorem uDOF {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%8=0)
 (sg:zg1%1=0) (sz:zzd%1=0)
 (debt:zR-zT-(zR-zT)%16≤zPay)
 (down:zg1-zg1%2≤zsec) (con:upC 1 zg1 zzd zsec zR zT zoPhi2)
 :0≤((((((((((0+((-1)*zs))+(1*za))+((-1)*zd))+(2*zo))+((-1)*(za%2)))+(1*zi))+(2*zyy))+(1*zH))+(1*zv))+(3*zsec)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 exact uBce (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zsec:=zsec) (zth:=zth) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g1
  cell.node
  cell.sharp
  cell.sharper
  cell.yr
  cx
  cu
  cz
  cf
  cg
  (by clear * - root;omega)
  new.2.2.a
  (pick.quo rfl)
  down
theorem uDOF77P17 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%64=0)
 (sg:zg1%2=0) (sz:zzd%2=0)
 (M239:0≤zk-5*zs+12*zd-zo+6*zi+4*zyy+5*zP-zR+2*zH+2*zv)
 (P239:0≤35*zk-67*zs+17*za+34*zd-zo-17*(za%2)+138*zi-21*zb+32*zP+zR+zH)
 (g60Q:0≤4*zk-zl-5*zs+za+zd+2*zo-za%2+16*zi-3*zb+zP-zR+2*(zv+2*zyy))
 :0≤(((((((((((0+(22*zk))+((-44)*zs))+(5*za))+(25*zd))+(2*zo))+((-5)*(za%2)))+(90*zi))+(26*zyy))+(15*zP))+((-2)*zR))+(13*zv)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 have oji:0≤zo+zi:=by have a:=cell.data.leading;have m:=cell.data.middle;have y:=cell.data.source;have g:=cell.data.factor;have e:=cell.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have z:=cell.data.second_source;have bs:=cell.bs;clear * - bs e z oji;omega
 exact uBceP17N77v (zP:=zP) (zl:=zl) (zoPhi2:=zoPhi2) (zexc:=zexc) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zsec:=zsec) (zth:=zth) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  gd
  cy
  root
  non.1
  red2
  (prior.1 rfl)
  joint.2.2.2
  tr.1
  tr.2.1
  (tr.2.2 trivial)
  cell.par
  non.2.2.1
  new.2.2.b
  cf
  cg
  cell.data.factor
  cell.data.second_factor
  cell.data.companion
  cx
  cell.tp
  (by have p:=cell.data.source;clear * - p;omega)
  cell.data.quartic
  cell.red
  dji
  cell.ro
  (by have a:=cell.data.second_source;clear * - a;omega)
  pol.2.2
  non.2.2.2
  M239
  P239
  g60Q
  sg
  joint.1
  joint.2.1
  sdef
  cell.data.polar_lower
  cell.node
  oji
  new.2.1
  cell.data.second_wronskian
  non.2.1
  cell.data.polar
  joint.2.2.1
  cell.data.wronskian
  cell.data.companion
  cell.boost
  cell.large.2
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g1
  cell.node
  cell.sharp
  cell.sharper
  cell.yr
  cx
  cu
  cz
  cf
  cg
  (by clear * - root;omega)
  new.2.2.a
  (pick.quo rfl)
  (by omega)
theorem uDOF77P14 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%64=0)
 (sg:zg1%2=0) (sz:zzd%2=0)
 (M239:0≤zk-5*zs+12*zd-zo+6*zi+4*zyy+5*zP-zR+2*zH+2*zv)
 (P239:0≤35*zk-67*zs+17*za+34*zd-zo-17*(za%2)+138*zi-21*zb+32*zP+zR+zH)
 :0≤((((((((((((0+(11*zk))+((-26)*zs))+(4*za))+(16*zd))+(2*zo))+((-4)*(za%2)))+(46*zi))+((-31)*zb))+(14*zyy))+(13*zP))+((-2)*zR))+(7*zv)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 have oji:0≤zo+zi:=by have a:=cell.data.leading;have m:=cell.data.middle;have y:=cell.data.source;have g:=cell.data.factor;have e:=cell.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have z:=cell.data.second_source;have bs:=cell.bs;clear * - bs e z oji;omega
 exact uBceP14N77v (zP:=zP) (zl:=zl) (zoPhi2:=zoPhi2) (zexc:=zexc) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zsec:=zsec) (zth:=zth) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  gd
  cy
  root
  non.1
  (prior.1 rfl)
  tr.1
  non.2.2.1
  new.2.2.b
  joint.2.2.1
  sdef
  cell.data.second_factor
  cell.data.companion
  cx
  cell.tp
  (by have p:=cell.data.source;clear * - p;omega)
  cell.data.polar
  cell.data.polar_lower
  cell.red
  dji
  (by have a:=cell.data.second_source;clear * - a;omega)
  pol.2.2
  non.2.2.2
  M239
  P239
  red2
  (tr.2.2 trivial)
  joint.1
  cell.data.quartic
  cell.node
  oji
  cell.ro
  joint.2.2.2
  cf
  cell.data.wronskian
  sg
  non.2.1
  cell.ke
  new.2.1
  cell.data.factor
  cell.boost
  cell.sharper
  cell.one
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g1
  cell.node
  cell.sharp
  cell.sharper
  cell.yr
  cx
  cu
  cz
  cf
  cg
  (by clear * - root;omega)
  new.2.2.a
  (pick.quo rfl)
  (by omega)
theorem uDOF77P13 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%64=0)
 (sg:zg1%2=0) (sz:zzd%2=0)
 (P239:0≤35*zk-67*zs+17*za+34*zd-zo-17*(za%2)+138*zi-21*zb+32*zP+zR+zH)
 :0≤(((((((0+(1*zk))+((-2)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(4*zi))+(1*zP)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 have oji:0≤zo+zi:=by have a:=cell.data.leading;have m:=cell.data.middle;have y:=cell.data.source;have g:=cell.data.factor;have e:=cell.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have z:=cell.data.second_source;have bs:=cell.bs;clear * - bs e z oji;omega
 exact uBceP13N77v (zP:=zP) (zl:=zl) (zoPhi2:=zoPhi2) (zexc:=zexc) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zsec:=zsec) (zth:=zth) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cy
  non.1
  (prior.1 rfl)
  joint.2.2.2
  joint.2.2.1
  sdef
  cell.data.second_factor
  cell.data.second_wronskian
  cx
  cell.tp
  cell.data.leading_odd
  cell.data.quartic
  dji
  (by have a:=cell.data.second_source;clear * - a;omega)
  non.2.2.2
  P239
  cf
  joint.2.1
  cell.data.companion
  cell.data.polar
  cell.node
  oji
  cell.sharp
  pol.2.2
  gd
  red2
  (tr.2.2 trivial)
  cell.ke
  (fun he hi hf => pair he hi zd (by have e:=cell.data.second_factor;clear * - e hf;omega))
  non.2.1
  joint.1
  cell.data.second_companion
  cell.boost
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g1
  cell.node
  cell.sharp
  cell.sharper
  cell.yr
  cx
  cu
  cz
  cf
  cg
  (by clear * - root;omega)
  new.2.2.a
  (pick.quo rfl)
  (by omega)
theorem uDOF77P1 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%64=0)
 (sg:zg1%2=0) (sz:zzd%2=0)
 (M239:0≤zk-5*zs+12*zd-zo+6*zi+4*zyy+5*zP-zR+2*zH+2*zv)
 (P239:0≤35*zk-67*zs+17*za+34*zd-zo-17*(za%2)+138*zi-21*zb+32*zP+zR+zH)
 (g60Q:0≤4*zk-zl-5*zs+za+zd+2*zo-za%2+16*zi-3*zb+zP-zR+2*(zv+2*zyy))
 :0≤(((((((((((((0+(74*zk))+((-5)*zl))+((-120)*zs))+(24*za))+(61*zd))+((-5)*zo))+((-24)*(za%2)))+(300*zi))+((-62)*zb))+(2*zyy))+(47*zP))+(1*zv))+(9*zexc)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 have oji:0≤zo+zi:=by have a:=cell.data.leading;have m:=cell.data.middle;have y:=cell.data.source;have g:=cell.data.factor;have e:=cell.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have z:=cell.data.second_source;have bs:=cell.bs;clear * - bs e z oji;omega
 exact uBceP1N77v (zP:=zP) (zl:=zl) (zoPhi2:=zoPhi2) (zexc:=zexc) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zsec:=zsec) (zth:=zth) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  exc0
  gd
  cy
  root
  non.1
  red2
  (prior.1 rfl)
  joint.2.2.2
  tr.1
  tr.2.1
  cell.ke
  non.2.2.1
  new.2.2.b
  cf
  cg
  joint.1
  joint.2.1
  sdef
  cell.data.factor
  cell.data.second_factor
  cell.data.companion
  cx
  cell.tp
  (by have p:=cell.data.source;clear * - p;omega)
  cell.data.polar
  cell.data.quartic
  cell.red
  dji
  (by have a:=cell.data.second_source;clear * - a;omega)
  pol.2.2
  non.2.2.2
  M239
  P239
  g60Q
  exc1
  (tr.2.2 trivial)
  cell.node
  oji
  cell.ro
  (fun he hi hf => pair he hi zd (by have e:=cell.data.second_factor;clear * - e hf;omega))
  sg
  cell.data.wronskian
  cu
  non.2.1
  cell.data.polar_lower
  cell.data.leading_odd
  cell.boost
  cell.one
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g1
  cell.node
  cell.sharp
  cell.sharper
  cell.yr
  cx
  cu
  cz
  cf
  cg
  (by clear * - root;omega)
  new.2.2.a
  (pick.quo rfl)
  (by omega)
theorem uDOF77T {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%4=0)
 (debt:zR-zT-(zR-zT)%8≤zPay)
 :0≤((((((0+(6*zk))+((-8)*zs))+(1*za))+(3*zo))+((-1)*(za%2)))+(21*zi)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 have oji:0≤zo+zi:=by have a:=cell.data.leading;have m:=cell.data.middle;have y:=cell.data.source;have g:=cell.data.factor;have e:=cell.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have z:=cell.data.second_source;have bs:=cell.bs;clear * - bs e z oji;omega
 exact uBceTN77v (zP:=zP) (zPay:=zPay) (zl:=zl) (zoPhi2:=zoPhi2) (zexc:=zexc) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zsec:=zsec) (zth:=zth) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cy
  tr.1
  cg
  cell.data.companion
  cx
  cell.tp
  cell.data.polar
  cell.data.leading_odd
  cell.data.quartic
  cell.red
  oji
  cell.sharper
  pol.2.2
  cell.ke
  cell.data.second_factor
  cell.data.polar_lower
  cell.node
  dji
  cell.ro
  (fun he hi hf => pair he hi zd (by have e:=cell.data.second_factor;clear * - e hf;omega))
  non.1
  cf
  joint.2.2.1
  sdef
  non.2.1
  joint.2.2.2
  cell.data.second_companion
  cell.large.1
  cell.boost
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g1
  cell.node
  cell.sharp
  cell.sharper
  cell.yr
  cx
  cu
  cz
  cf
  cg
  (by omega)
  new.2.2.a
  (pick.quo rfl)
  (by omega)
theorem uDOF77M {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%32=0)
 (sg:zg1%2=0) (sz:zzd%2=0)
 (debt:zR-zT-(zR-zT)%64≤zPay)
 :0≤((((((((((0+(1*zk))+((-5)*zs))+(12*zd))+((-1)*zo))+(6*zi))+(4*zyy))+(5*zP))+((-1)*zR))+(2*zH))+(2*zv)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 have oji:0≤zo+zi:=by have a:=cell.data.leading;have m:=cell.data.middle;have y:=cell.data.source;have g:=cell.data.factor;have e:=cell.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have z:=cell.data.second_source;have bs:=cell.bs;clear * - bs e z oji;omega
 exact uBceMN77v (zP:=zP) (zPay:=zPay) (zl:=zl) (zoPhi2:=zoPhi2) (zexc:=zexc) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zsec:=zsec) (zth:=zth) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cy
  root
  non.1
  (prior.1 rfl)
  joint.2.2.2
  tr.1
  tr.2.1
  (tr.2.2 trivial)
  cell.ke
  cell.par
  new.2.1
  new.2.2.b
  cell.s0
  cf
  cg
  joint.1
  sdef
  cell.data.factor
  cell.data.second_factor
  cell.data.companion
  cx
  cell.tp
  (by have p:=cell.data.source;clear * - p;omega)
  cell.data.quartic
  cell.red
  red2
  dji
  (by have a:=cell.data.second_source;clear * - a;omega)
  pol.2.2
  non.2.2.2
  gd
  sg
  non.2.2.1
  cu
  cell.node
  oji
  cell.ro
  cell.sharper
  (fun he hi hf => pair he hi zd (by have e:=cell.data.second_factor;clear * - e hf;omega))
  non.2.1
  cell.data.polar
  cell.data.wronskian
  cell.boost
  cell.large.1
  cell.one
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g1
  cell.node
  cell.sharp
  cell.sharper
  cell.yr
  cx
  cu
  cz
  cf
  cg
  (by clear * - root;omega)
  new.2.2.a
  (pick.quo rfl)
  (by omega)
theorem uDOF77 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%8=0)
 (sg:zg1%1=0) (sz:zzd%1=0)
 (debt:zR-zT-(zR-zT)%16≤zPay)
 (down:zg1-zg1%2≤zsec) (con:upC 1 zg1 zzd zsec zR zT zoPhi2)
 :0≤(((((((((((((0+(2*zk))+((-2)*zl))+(1*za))+(8*zd))+((-2)*zo))+((-1)*(za%2)))+(17*zi))+((-6)*zb))+(1*zyy))+(3*zP))+(8*zH))+(2*zT))+(8*zsec)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 have oji:0≤zo+zi:=by have a:=cell.data.leading;have m:=cell.data.middle;have y:=cell.data.source;have g:=cell.data.factor;have e:=cell.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have z:=cell.data.second_source;have bs:=cell.bs;clear * - bs e z oji;omega
 exact uBceN77v (zP:=zP) (zl:=zl) (zoPhi2:=zoPhi2) (zexc:=zexc) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zsec:=zsec) (zth:=zth) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.ke
  cell.par
  gd
  red2
  cell.g0
  non.1
  tr.1
  tr.2.1
  cg
  cell.data.factor
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.companion
  cy
  cell.tp
  (by have p:=cell.data.source;clear * - p;omega)
  cell.red
  dji
  (by have a:=cell.data.second_source;clear * - a;omega)
  pol.2.2
  non.2.2.2
  non.2.2.1
  joint.2.2.2
  cf
  cu
  cell.node
  cell.data.polar
  non.2.1
  cell.data.wronskian
  cell.data.companion
  cell.data.quartic
  cell.boost
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g1
  cell.node
  cell.sharp
  cell.sharper
  cell.yr
  cx
  cu
  cz
  cf
  cg
  (by clear * - root;omega)
  new.2.2.a
  (pick.quo rfl)
  down
theorem uDOG {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ} {bactive bflag:Bool}
 (cell:Cell .nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%8=0)
 (sg:zg1%2=0) (sz:zzd%2=0)
 (debt:zR-zT-(zR-zT)%16≤zPay)
 (down:zg1-zg1%4≤zsec) (con:upC 2 zg1 zzd zsec zR zT zoPhi2)
 (g69:0≤grade .nr zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g72:0≤ufQ .nr bflag true true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g74:0≤ufK .nr bflag bactive zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g76:0≤ufH .nr bflag true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g78:0≤ufL .nr bflag true true false true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 :0≤(((((((((0+(1*zk))+((-2)*zs))+(1*za))+(1*zo))+((-1)*(za%2)))+(4*zi))+(2*zyy))+(1*zv))+(1*zsec)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 exact uBcf (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zoPhi2:=zoPhi2) (zpi:=zpi) (zs:=zs) (zsec:=zsec) (zth:=zth) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  (fun h => cell.data.parity37 h.1 h.2)
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.g1
  cell.node
  cell.s0
  cell.tp
  cell.sharp
  cell.sharper
  cell.yr
  cell.red
  cx
  cy
  cu
  cz
  cf
  cg
  red2
  non.2.1
  non.2.2.1
  non.2.2.2
  gd
  (prior.1 rfl)
  (by clear * - root;omega)
  (by clear * - root;omega)
  (by clear * - root;omega)
  new.2.1
  new.2.2.a
  new.2.2.b
  (pick.quo rfl)
  g69
  g72
  g74
  g76
  g78
  joint.2.2.2
  (by clear * - sg sz;omega)
  down
  (by have t:=cell.data.factor;unfold ue5.bZBe;rw [show za+zh-2*zo=zy by omega];exact tr.1)
  (by have t:=cell.data.second_factor;unfold ue5.bZCb;rw [show zo-2*zd=zF by omega];exact tr.2.1)
  (by have t:=cell.data.factor;have u:=cell.data.second_factor;unfold ue5.bZCs;rw [show za+zh-2*zo=zy by omega,show zo-2*zd=zF by omega];exact tr.2.2 trivial)
  (max_le con.2.1 (by rw[sdef];exact con.2.2.2.2))
  sdef
  (by unfold ue5.bZCU;rw[sub_add_cancel];exact joint.1)
  (by unfold ue5.bZAe;rw[sub_add_cancel,sub_add_cancel];exact joint.2.2.1)
  con.2.2.1
  con.2.2.2.1
  pol.1
  pol.2.1
  (by rw[sub_add_cancel];exact pol.2.2)
theorem uDOG77 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ} {bactive bflag:Bool}
 (cell:Cell .nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%8=0)
 (sg:zg1%2=0) (sz:zzd%2=0)
 (debt:zR-zT-(zR-zT)%16≤zPay)
 (down:zg1-zg1%4≤zsec) (con:upC 2 zg1 zzd zsec zR zT zoPhi2)
 (g69:0≤grade .nr zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw)
 (g72:0≤ufQ .nr bflag true true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g74:0≤ufK .nr bflag bactive zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zexc)
 (g76:0≤ufH .nr bflag true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay)
 (g78:0≤ufL .nr bflag true true false true zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 :0≤((((((((((((0+(2*zk))+((-1)*zl))+((-3)*zs))+(1*za))+(5*zd))+((-1)*(za%2)))+(8*zi))+(4*zyy))+(1*zP))+((-1)*zR))+(2*zv))+(3*zsec)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 have oji:0≤zo+zi:=by have a:=cell.data.leading;have m:=cell.data.middle;have y:=cell.data.source;have g:=cell.data.factor;have e:=cell.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have z:=cell.data.second_source;have bs:=cell.bs;clear * - bs e z oji;omega
 exact uBcfN77v (zexc:=zexc) (zF:=zF) (zH:=zH) (zP:=zP) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zoPhi2:=zoPhi2) (zpi:=zpi) (zs:=zs) (zsec:=zsec) (zth:=zth) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.s0
  non.1
  joint.2.2.2
  tr.2.1
  cf
  cg
  joint.1
  sdef
  dji
  oji
  gd
  joint.2.2.1
  cy
  cell.data.polar_lower
  cell.node
  new.2.1
  cu
  cell.red
  cell.sharper
  cell.par
  red2
  cell.g0
  cell.data.second_wronskian
  cell.ke
  non.2.1
  cell.data.wronskian
  cz
  cell.data.companion
  cell.boost
  pol.2.2
  (fun h => cell.data.parity37 h.1 h.2)
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  cell.data.companion
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.g1
  cell.node
  cell.s0
  cell.tp
  cell.sharp
  cell.sharper
  cell.yr
  cell.red
  cx
  cy
  cu
  cz
  cf
  cg
  red2
  non.2.1
  non.2.2.1
  non.2.2.2
  gd
  (prior.1 rfl)
  (by clear * - root;omega)
  (by clear * - root;omega)
  (by clear * - root;omega)
  new.2.1
  new.2.2.a
  new.2.2.b
  (pick.quo rfl)
  g69
  g72
  g74
  g76
  g78
  joint.2.2.2
  (by clear * - sg sz;omega)
  down
  (by have t:=cell.data.factor;unfold ue5.bZBe;rw [show za+zh-2*zo=zy by omega];exact tr.1)
  (by have t:=cell.data.second_factor;unfold ue5.bZCb;rw [show zo-2*zd=zF by omega];exact tr.2.1)
  (by have t:=cell.data.factor;have u:=cell.data.second_factor;unfold ue5.bZCs;rw [show za+zh-2*zo=zy by omega,show zo-2*zd=zF by omega];exact tr.2.2 trivial)
  (max_le con.2.1 (by rw[sdef];exact con.2.2.2.2))
  sdef
  (by unfold ue5.bZCU;rw[sub_add_cancel];exact joint.1)
  (by unfold ue5.bZAe;rw[sub_add_cancel,sub_add_cancel];exact joint.2.2.1)
  con.2.2.1
  con.2.2.2.1
  pol.1
  pol.2.1
  (by rw[sub_add_cancel];exact pol.2.2)
theorem uDOE {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%8=0)
 (sg:zg1%4=0) (sz:zzd%4=0)
 (debt:zR-zT-(zR-zT)%16≤zPay)
 :0≤((((((((((0+(2*zk))+((-1)*zs))+(1*za))+((-1)*zd))+(1*zo))+((-1)*(za%2)))+(8*zi))+(1*zP))+(2*zT))+(1*zPay)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 exact uBcd (zF:=zF) (zH:=zH) (zP:=zP) (zPay:=zPay) (zQ:=zQ) (zR:=zR) (zT:=zT) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.g1
  cell.sharper
  cell.yr
  (by intro h;exact pair h.1 h.2.1 (zo/2) (by clear * - h;omega))
  (by clear * - root;omega)
  debt
  joint.2.2.2
  (by clear * - sg sz;omega)
theorem uDOE77 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell .nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd True)
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:(zR-zT)%8=0)
 (sg:zg1%4=0) (sz:zzd%4=0)
 (debt:zR-zT-(zR-zT)%16≤zPay)
 :0≤(((((((((((0+(5*zk))+((-5)*zs))+(3*za))+(6*zd))+((-3)*(za%2)))+(28*zi))+((-14)*zb))+(4*zP))+(1*zR))+(4*zT))+(2*zPay)):=by
 have st:=cell_st cell
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
  have tr0:=joint.1
  unfold Tri at tr0
  clear * - tr0 sdef
  omega
 have oji:0≤zo+zi:=by have a:=cell.data.leading;have m:=cell.data.middle;have y:=cell.data.source;have g:=cell.data.factor;have e:=cell.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have z:=cell.data.second_source;have bs:=cell.bs;clear * - bs e z oji;omega
 exact uBcdN77v (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (zl:=zl) (zoPhi2:=zoPhi2) (zv:=zv) (zexc:=zexc) (zF:=zF) (zH:=zH) (zP:=zP) (zPay:=zPay) (zQ:=zQ) (zR:=zR) (zT:=zT) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
  red2
  non.1
  joint.2.2.2
  tr.1
  tr.2.1
  (tr.2.2 trivial)
  cf
  cg
  joint.1
  sdef
  cell.data.second_factor
  cell.data.companion
  cx
  cy
  cu
  cz
  cell.tp
  cell.red
  dji
  oji
  (by have a:=cell.data.second_source;clear * - a;omega)
  pol.2.2
  non.2.2.2
  non.2.2.1
  new.2.1
  cell.data.factor
  (by have p:=cell.data.source;clear * - p;omega)
  cell.data.quartic
  cell.node
  cell.ro
  (fun he hi hf => pair he hi zd (by have e:=cell.data.second_factor;clear * - e hf;omega))
  non.2.1
  cell.data.polar
  cell.data.leading_odd
  cell.ke
  cell.tr
  cell.boost
  cell.one
  (prior.1 rfl)
  cell.large.1
  cell.data.leading
  cell.data.middle
  cell.data.factor
  cell.data.wronskian
  cell.data.plane
  cell.data.plane_upper
  cell.data.determinant
  (by have a:=cell.data.source;omega)
  (by have a:=cell.data.second_source;omega)
  cell.data.denominator
  cell.data.second_factor
  cell.data.second_wronskian
  cell.data.polar
  cell.data.polar_lower
  cell.data.leading_odd
  cell.data.quartic
  (by have a:=cell.data.fourth;omega)
  (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
  cell.g0
  cell.g1
  cell.sharper
  cell.yr
  (by intro h;exact pair h.1 h.2.1 (zo/2) (by clear * - h;omega))
  (by clear * - root;omega)
  debt
  joint.2.2.2
  (by clear * - sg sz;omega)
def uAZC (even pure fine:Bool) (tier:SecTier73) (g z cost R T u:ℤ):Prop:=
 if even then match tier with
 | .two => upC 2 g z cost R T u
 | .four => pure=true → upC 4 g z cost R T u
 | .eight => pure=true → fine=true → upC 8 g z cost R T u
 | .full => True
 else upC 1 g z cost R T u
structure Grades74 (c:Tag) (flag active flat pure fine even deeper top:Bool) (tier:SecTier73) (k l s a d o z i b yy P R H T v w fee Pay exc sec:ℤ) : Prop where
 g60:0≤grade c k l s a d o z i b yy P R H T v w
 g61:0≤ue7 c k l s a d o z i b yy P R H T v w
 g62:0≤ufS c k l s a d o z i b yy P R H T v w
 g63:0≤ufP c flag k l s a d o z i b yy P R H T v w fee
 g64:0≤ufT c flag active k l s a d o z i b yy P R H T v w fee exc
 g65:0≤ufK c flag active k l s a d o z i b yy P R H T v w fee exc
 g66:0≤ufb c flag active k l s a d o z i b yy P R H T v w fee exc
 g66b:0≤ufp c flag active k l s a d o z i b yy P R H T v w fee exc
 g67b:0≤ufh c flag active k l s a d o z i b yy P R H T v w fee exc
 g67:0≤ufH c flag flat k l s a d o z i b yy P R H T v w fee Pay
 g68:0≤ufQ c flag flat pure k l s a d o z i b yy P R H T v w fee Pay
 g69:0≤ufi c flag flat pure fine even k l s a d o z i b yy P R H T v w fee Pay exc sec
 g70:0≤ufL c flag flat pure fine even k l s a d o z i b yy P R H T v w fee Pay exc sec
 g71:∀ alt:Bool, 0≤ufY c flag active flat pure fine even alt deeper top tier k l s a d o z i b yy P R H T v w fee Pay exc sec
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000
theorem checkgN75 {flag active:Bool}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}

 (cell:Cell Tag.nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nr flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nr.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nr.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nr.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nr=.nq∨Tag.nr=.nr)→uwk true true true zR zT zPay)
 (layer:true=true→if true then (zR-zT)%32=0 ∧ (if false then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if true then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:true=true→utv .eight zg1 zzd zsec)
 (contract:(Tag.nr=.nq∨Tag.nr=.nr)→true=true→uAZC true true true .eight zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.nr flag active true true true true true false .eight zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤2*zk+(-1)*zl+(-5)*zs+1*za+9*zd+(-1)*(za%2)+13*zi+(-1)*zb+6*zyy+3*zP+(-2)*zR+1*zH+3*zv+5*zsec:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have aux104:=g.g60
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux104
 have aux105:=g.g61
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux105
 have aux107:=g.g64
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux107
 have aux108:=g.g65
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux108
 have aux111:=g.g67
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux111
 have aux112:=g.g68
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux112
 have aux113:=g.g70
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux113
 have aux114:=g.g71 false
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux114
 have aux115:=g.g71 true
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux115
 suffices ans:0≤((((((((((((((0+(2*zk))+((-1)*zl))+((-5)*zs))+(1*za))+(9*zd))+((-1)*(za%2)))+(13*zi))+((-1)*zb))+(6*zyy))+(3*zP))+((-2)*zR))+(1*zH))+(3*zv))+(5*zsec)) by omega
 refine ubP.Trace75.AgN.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zv:=zv) (zPay:=zPay) (zsec:=zsec) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·rfl
 ·exact fun h=>cell.data.parity37 h.1 h.2
 ·first | exact cell.data.leading | (have w0:=cell.data.leading; clear * - w0; omega)
 ·first | exact cell.data.middle | (have w0:=cell.data.middle; clear * - w0; omega)
 ·first | exact cell.data.factor | (have w0:=cell.data.factor; clear * - w0; omega)
 ·first | exact cell.data.wronskian | (have w0:=cell.data.wronskian; clear * - w0; omega)
 ·first | exact cell.data.plane | (have w0:=cell.data.plane; clear * - w0; omega)
 ·first | exact cell.data.plane_upper | (have w0:=cell.data.plane_upper; clear * - w0; omega)
 ·first | exact cell.data.determinant | (have w0:=cell.data.determinant; clear * - w0; omega)
 ·first | exact cell.data.companion | (have w0:=cell.data.companion; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.denominator | (have w0:=cell.data.denominator; clear * - w0; omega)
 ·first | exact cell.data.second_factor | (have w0:=cell.data.second_factor; clear * - w0; omega)
 ·first | exact cell.data.second_wronskian | (have w0:=cell.data.second_wronskian; clear * - w0; omega)
 ·first | exact cell.data.polar | (have w0:=cell.data.polar; clear * - w0; omega)
 ·first | exact cell.data.polar_lower | (have w0:=cell.data.polar_lower; clear * - w0; omega)
 ·first | exact cell.data.quartic | (have w0:=cell.data.quartic; clear * - w0; omega)
 ·first | exact cell.data.fourth | (have w0:=cell.data.fourth; clear * - w0; omega)
 ·intro t;have q:=cell.data.second_companion t;clear * - q;omega
 ·first | exact cell.bs.1 | (have w0:=cell.bs.1; clear * - w0; omega)
 ·first | exact cell.bs.2 | (have w0:=cell.bs.2; clear * - w0; omega)
 ·first | exact cell.g0 | (have w0:=cell.g0; clear * - w0; omega)
 ·first | exact cell.g1 | (have w0:=cell.g1; clear * - w0; omega)
 ·first | exact cell.node | (have w0:=cell.node; clear * - w0; omega)
 ·first | exact cell.s0 | (have w0:=cell.s0; clear * - w0; omega)
 ·exact fun h=>cell.boost h.1 h.2
 ·first | exact cell.h0 | (have w0:=cell.h0; clear * - w0; omega)
 ·first | exact cell.hc | (have w0:=cell.hc; clear * - w0; omega)
 ·first | exact cell.hh | (have w0:=cell.hh; clear * - w0; omega)
 ·first | exact cell.tp | (have w0:=cell.tp; clear * - w0; omega)
 ·first | exact cell.ro | (have w0:=cell.ro; clear * - w0; omega)
 ·first | exact cell.sharp | (have w0:=cell.sharp; clear * - w0; omega)
 ·first | exact cell.sharper | (have w0:=cell.sharper; clear * - w0; omega)
 ·first | exact cell.yr | (have w0:=cell.yr; clear * - w0; omega)
 ·first | exact cell.red | (have w0:=cell.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact red2 | (have w0:=red2; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact gd rfl | (have w0:=gd rfl; clear * - w0; omega)
 ·first | exact prior.1 rfl | (have w0:=prior.1 rfl; clear * - w0; omega)
 ·first | exact pol.1 | (have w0:=pol.1; clear * - w0; omega)
 ·first | exact pol.2.1 | (have w0:=pol.2.1; clear * - w0; omega)
 ·first | exact pol.2.2 | (have w0:=pol.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.1.2.2 | (have w0:=tr.1.2.2; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).1 | (have w0:=(tr.2.2 rfl).1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.1 | (have w0:=(tr.2.2 rfl).2.1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.2 | (have w0:=(tr.2.2 rfl).2.2; clear * - w0; omega)
 ·first | exact sdef | (have w0:=sdef; clear * - w0; omega)
 ·first | exact j0.1.1 | (have w0:=j0.1.1; clear * - w0; omega)
 ·first | exact j0.1.2.1 | (have w0:=j0.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.1 | (have w0:=j0.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.1 | (have w0:=j0.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.1.1 | (have w0:=j0.2.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.1 | (have w0:=j0.2.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.2 | (have w0:=j0.2.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.1 | (have w0:=j0.2.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.2 | (have w0:=j0.2.2.2.2.2; clear * - w0; omega)
 ·first | exact new.2.1 | (have w0:=new.2.1; clear * - w0; omega)
 ·first | exact pick.quo rfl | (have w0:=pick.quo rfl; clear * - w0; omega)
 ·first | exact new.2.2.a | (have w0:=new.2.2.a; clear * - w0; omega)
 ·first | exact new.2.2.b | (have w0:=new.2.2.b; clear * - w0; omega)
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·first | exact aux104 | (have w0:=aux104; clear * - w0; omega)
 ·first | exact aux105 | (have w0:=aux105; clear * - w0; omega)
 ·first | exact aux107 | (have w0:=aux107; clear * - w0; omega)
 ·first | exact aux108 | (have w0:=aux108; clear * - w0; omega)
 ·first | exact aux111 | (have w0:=aux111; clear * - w0; omega)
 ·first | exact aux112 | (have w0:=aux112; clear * - w0; omega)
 ·first | exact aux113 | (have w0:=aux113; clear * - w0; omega)
 ·first | exact aux114 | (have w0:=aux114; clear * - w0; omega)
 ·first | exact aux115 | (have w0:=aux115; clear * - w0; omega)
theorem checkgS75 {flag active deeper top:Bool}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}

 (cell:Cell Tag.nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nr flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nr.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nr.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nr.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nr=.nq∨Tag.nr=.nr)→uwk true true false zR zT zPay)
 (layer:false=true→if deeper then (zR-zT)%32=0 ∧ (if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if true then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:true=true→utv .two zg1 zzd zsec)
 (contract:(Tag.nr=.nq∨Tag.nr=.nr)→true=true→uAZC true true false .two zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.nr flag active true true false true deeper top .two zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤1*zk+(-2)*zs+1*za+2*zd+(-1)*(za%2)+4*zi+2*zyy+1*zv+2*zsec:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have aux104:=g.g60
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux104
 have aux107:=g.g64
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux107
 have aux108:=g.g65
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux108
 have aux110:0≤ufq .nr6_s2_0 zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec:=by
   exact uDOG (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflag:=flag) (bactive:=active) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inr rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inr rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inr rfl) rfl) g.g60 g.g68 g.g65 g.g67 g.g70
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux110
 have aux113:=g.g70
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux113
 suffices ans:0≤(((((((((0+(1*zk))+((-2)*zs))+(1*za))+(2*zd))+((-1)*(za%2)))+(4*zi))+(2*zyy))+(1*zv))+(2*zsec)) by omega
 refine ubP.Trace75.AgS.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zv:=zv) (zPay:=zPay) (zsec:=zsec) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact cell.data.leading | (have w0:=cell.data.leading; clear * - w0; omega)
 ·first | exact cell.data.middle | (have w0:=cell.data.middle; clear * - w0; omega)
 ·first | exact cell.data.factor | (have w0:=cell.data.factor; clear * - w0; omega)
 ·first | exact cell.data.wronskian | (have w0:=cell.data.wronskian; clear * - w0; omega)
 ·first | exact cell.data.plane | (have w0:=cell.data.plane; clear * - w0; omega)
 ·first | exact cell.data.plane_upper | (have w0:=cell.data.plane_upper; clear * - w0; omega)
 ·first | exact cell.data.determinant | (have w0:=cell.data.determinant; clear * - w0; omega)
 ·first | exact cell.data.companion | (have w0:=cell.data.companion; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.denominator | (have w0:=cell.data.denominator; clear * - w0; omega)
 ·first | exact cell.data.second_factor | (have w0:=cell.data.second_factor; clear * - w0; omega)
 ·first | exact cell.data.second_wronskian | (have w0:=cell.data.second_wronskian; clear * - w0; omega)
 ·first | exact cell.data.polar | (have w0:=cell.data.polar; clear * - w0; omega)
 ·first | exact cell.data.polar_lower | (have w0:=cell.data.polar_lower; clear * - w0; omega)
 ·first | exact cell.data.quartic | (have w0:=cell.data.quartic; clear * - w0; omega)
 ·first | exact cell.data.fourth | (have w0:=cell.data.fourth; clear * - w0; omega)
 ·intro t;have q:=cell.data.second_companion t;clear * - q;omega
 ·first | exact cell.bs.1 | (have w0:=cell.bs.1; clear * - w0; omega)
 ·first | exact cell.bs.2 | (have w0:=cell.bs.2; clear * - w0; omega)
 ·first | exact cell.g0 | (have w0:=cell.g0; clear * - w0; omega)
 ·first | exact cell.g1 | (have w0:=cell.g1; clear * - w0; omega)
 ·first | exact cell.node | (have w0:=cell.node; clear * - w0; omega)
 ·first | exact cell.par | (have w0:=cell.par; clear * - w0; omega)
 ·first | exact cell.s0 | (have w0:=cell.s0; clear * - w0; omega)
 ·first | exact cell.h0 | (have w0:=cell.h0; clear * - w0; omega)
 ·first | exact cell.hc | (have w0:=cell.hc; clear * - w0; omega)
 ·first | exact cell.hh | (have w0:=cell.hh; clear * - w0; omega)
 ·first | exact cell.tp | (have w0:=cell.tp; clear * - w0; omega)
 ·first | exact cell.sharp | (have w0:=cell.sharp; clear * - w0; omega)
 ·first | exact cell.sharper | (have w0:=cell.sharper; clear * - w0; omega)
 ·first | exact cell.yr | (have w0:=cell.yr; clear * - w0; omega)
 ·first | exact cell.red | (have w0:=cell.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact red2 | (have w0:=red2; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.1 | (have w0:=non.2.2.1; clear * - w0; omega)
 ·first | exact gd rfl | (have w0:=gd rfl; clear * - w0; omega)
 ·first | exact prior.1 rfl | (have w0:=prior.1 rfl; clear * - w0; omega)
 ·first | exact pol.1 | (have w0:=pol.1; clear * - w0; omega)
 ·first | exact pol.2.2 | (have w0:=pol.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).1 | (have w0:=(tr.2.2 rfl).1; clear * - w0; omega)
 ·first | exact sdef | (have w0:=sdef; clear * - w0; omega)
 ·first | exact j0.1.1 | (have w0:=j0.1.1; clear * - w0; omega)
 ·first | exact j0.1.2.1 | (have w0:=j0.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.1 | (have w0:=j0.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.1 | (have w0:=j0.2.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.2 | (have w0:=j0.2.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.2 | (have w0:=j0.2.2.2.2.2; clear * - w0; omega)
 ·first | exact new.2.1 | (have w0:=new.2.1; clear * - w0; omega)
 ·first | exact pick.quo rfl | (have w0:=pick.quo rfl; clear * - w0; omega)
 ·first | exact new.2.2.a | (have w0:=new.2.2.a; clear * - w0; omega)
 ·first | exact new.2.2.b | (have w0:=new.2.2.b; clear * - w0; omega)
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·first | exact aux104 | (have w0:=aux104; clear * - w0; omega)
 ·first | exact aux107 | (have w0:=aux107; clear * - w0; omega)
 ·first | exact aux108 | (have w0:=aux108; clear * - w0; omega)
 ·first | exact aux110 | (have w0:=aux110; clear * - w0; omega)
 ·first | exact aux113 | (have w0:=aux113; clear * - w0; omega)
theorem checkf175 {active flat pure fine even deeper top:Bool} {tier:SecTier73}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}

 (cell:Cell Tag.four zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.four zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.four true active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.four.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.four.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.four.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.four=.nq∨Tag.four=.nr)→uwk flat pure fine zR zT zPay)
 (layer:fine=true→if deeper then (zR-zT)%32=0 ∧ (if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if even then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:even=true→utv tier zg1 zzd zsec)
 (contract:(Tag.four=.nq∨Tag.four=.nr)→flat=true→uAZC even pure fine tier zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.four true active flat pure fine even deeper top tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤6*zk+(-2)*zl+20*zi+(-2)*zR+2*zv+8*zfee+1*za+(-3)*(za%2)+2*zH:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have aux90:=g.g60
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux90
 have aux91:=g.g62
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux91
 have aux92:0≤ufq .fourth0_0 zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec:=by
   exact uDNt (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bactive:=active) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 g.g64 g.g66
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux92
 have aux95:=g.g65
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux95
 have aux96:=g.g66
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux96
 have aux97:=g.g68
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux97
 have aux98:=g.g71 false
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux98
 have key75:=uDBO cell prior det
 obtain ⟨xa,ya,ua,zaa,x1,y1,u1,z1,dt⟩:=det
 have hx:xa=zX:=by omega
 have hy:ya=zY:=by omega
 have hu:ua=zU:=by omega
 have hz:zaa=zZz:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,if_false,Bool.false_eq_true] at dt
 suffices ans:0≤(((((((((0+(6*zk))+((-2)*zl))+(20*zi))+((-2)*zR))+(2*zv))+(8*zfee))+(1*za))+((-3)*(za%2)))+(2*zH)) by omega
 refine ubP.Trace75.Af1.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zv:=zv) (zfee:=zfee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·rfl
 ·exact fun h=>cell.data.parity37 h.1 h.2
 ·first | exact cell.data.leading | (have w0:=cell.data.leading; clear * - w0; omega)
 ·first | exact cell.data.middle | (have w0:=cell.data.middle; clear * - w0; omega)
 ·first | exact cell.data.factor | (have w0:=cell.data.factor; clear * - w0; omega)
 ·first | exact cell.data.wronskian | (have w0:=cell.data.wronskian; clear * - w0; omega)
 ·first | exact cell.data.plane | (have w0:=cell.data.plane; clear * - w0; omega)
 ·first | exact cell.data.plane_upper | (have w0:=cell.data.plane_upper; clear * - w0; omega)
 ·first | exact cell.data.determinant | (have w0:=cell.data.determinant; clear * - w0; omega)
 ·first | exact cell.data.companion | (have w0:=cell.data.companion; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.denominator | (have w0:=cell.data.denominator; clear * - w0; omega)
 ·first | exact cell.data.second_factor | (have w0:=cell.data.second_factor; clear * - w0; omega)
 ·first | exact cell.data.second_wronskian | (have w0:=cell.data.second_wronskian; clear * - w0; omega)
 ·first | exact cell.data.polar | (have w0:=cell.data.polar; clear * - w0; omega)
 ·first | exact cell.data.polar_lower | (have w0:=cell.data.polar_lower; clear * - w0; omega)
 ·first | exact cell.data.quartic | (have w0:=cell.data.quartic; clear * - w0; omega)
 ·first | exact cell.data.fourth | (have w0:=cell.data.fourth; clear * - w0; omega)
 ·intro t;have q:=cell.data.second_companion t;clear * - q;omega
 ·first | exact cell.bs.1 | (have w0:=cell.bs.1; clear * - w0; omega)
 ·first | exact cell.bs.2 | (have w0:=cell.bs.2; clear * - w0; omega)
 ·first | exact cell.g0 | (have w0:=cell.g0; clear * - w0; omega)
 ·first | exact cell.g1 | (have w0:=cell.g1; clear * - w0; omega)
 ·first | exact cell.node | (have w0:=cell.node; clear * - w0; omega)
 ·first | exact cell.par | (have w0:=cell.par; clear * - w0; omega)
 ·first | exact cell.s0 | (have w0:=cell.s0; clear * - w0; omega)
 ·first | exact cell.h0 | (have w0:=cell.h0; clear * - w0; omega)
 ·first | exact cell.tp | (have w0:=cell.tp; clear * - w0; omega)
 ·first | exact cell.ro | (have w0:=cell.ro; clear * - w0; omega)
 ·first | exact cell.sharp | (have w0:=cell.sharp; clear * - w0; omega)
 ·first | exact cell.red | (have w0:=cell.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact red2 | (have w0:=red2; clear * - w0; omega)
 ·first | exact zer | (have w0:=zer; clear * - w0; omega)
 ·first | exact zer | (have w0:=zer; clear * - w0; omega)
 ·first | exact zer | (have w0:=zer; clear * - w0; omega)
 ·first | exact zer | (have w0:=zer; clear * - w0; omega)
 ·first | exact zer | (have w0:=zer; clear * - w0; omega)
 ·first | exact pol.1 | (have w0:=pol.1; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.1.2.2 | (have w0:=tr.1.2.2; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·have w0:=pick.old rfl;clear * - w0;simp only [Tag.route,Route.point] at w0 <;> omega
 ·have w0:=pick.old rfl;clear * - w0;simp only [Tag.route,Route.point] at w0 <;> omega
 ·have w0:=pick.old rfl;clear * - w0;simp only [Tag.route,Route.point] at w0 <;> omega
 ·have w0:=pick.old rfl;clear * - w0;simp only [Tag.route,Route.point] at w0 <;> omega
 ·have w0:=pick.old rfl;clear * - w0;simp only [Tag.route,Route.point] at w0 <;> omega
 ·have w0:=pick.old rfl;clear * - w0;simp only [Tag.route,Route.point] at w0 <;> omega
 ·first | exact dt.1 | (have w0:=dt.1; clear * - w0; omega)
 ·first | exact dt.2.1 | (have w0:=dt.2.1; clear * - w0; omega)
 ·first | exact dt.2.2.u₀ | (have w0:=dt.2.2.u₀; clear * - w0; omega)
 ·first | exact dt.2.2.x₀ | (have w0:=dt.2.2.x₀; clear * - w0; omega)
 ·first | exact dt.2.2.y₀ | (have w0:=dt.2.2.y₀; clear * - w0; omega)
 ·first | exact dt.2.2.u₁ | (have w0:=dt.2.2.u₁; clear * - w0; omega)
 ·first | exact key75 | (have w0:=key75; clear * - w0; omega)
 ·first | exact aux90 | (have w0:=aux90; clear * - w0; omega)
 ·first | exact aux91 | (have w0:=aux91; clear * - w0; omega)
 ·first | exact aux92 | (have w0:=aux92; clear * - w0; omega)
 ·first | exact aux95 | (have w0:=aux95; clear * - w0; omega)
 ·first | exact aux96 | (have w0:=aux96; clear * - w0; omega)
 ·first | exact aux97 | (have w0:=aux97; clear * - w0; omega)
 ·first | exact aux98 | (have w0:=aux98; clear * - w0; omega)
theorem checkgW75 {active flat pure fine even deeper top:Bool} {tier:SecTier73}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}

 (cell:Cell Tag.pa zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.pa zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.pa false active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.pa.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.pa.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.pa.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.pa=.nq∨Tag.pa=.nr)→uwk flat pure fine zR zT zPay)
 (layer:fine=true→if deeper then (zR-zT)%32=0 ∧ (if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if even then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:even=true→utv tier zg1 zzd zsec)
 (contract:(Tag.pa=.nq∨Tag.pa=.nr)→flat=true→uAZC even pure fine tier zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.pa false active flat pure fine even deeper top tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤2*zk+(-1)*zs+1*za+(-1)*(za%2)+7*zi+1*zv:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have aux83:0≤ufq .product0_0 zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec:=by
   exact uDOH (active:=active) cell det
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux83
 have aux84:=g.g69
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux84
 obtain ⟨xa,ya,ua,zaa,x1,y1,u1,z1,dt⟩:=det
 have hx:xa=zX:=by omega
 have hy:ya=zY:=by omega
 have hu:ua=zU:=by omega
 have hz:zaa=zZz:=by omega
 rw[hx,hy,hu,hz] at dt
 simp only [unC,ujk,if_true,if_false,Bool.false_eq_true] at dt
 suffices ans:0≤((((((0+(2*zk))+((-1)*zs))+(1*za))+((-1)*(za%2)))+(7*zi))+(1*zv)) by omega
 refine ubP.Trace75.AgW.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zv:=zv) (zw:=zw) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact cell.data.leading | (have w0:=cell.data.leading; clear * - w0; omega)
 ·first | exact cell.data.middle | (have w0:=cell.data.middle; clear * - w0; omega)
 ·first | exact cell.data.factor | (have w0:=cell.data.factor; clear * - w0; omega)
 ·first | exact cell.data.wronskian | (have w0:=cell.data.wronskian; clear * - w0; omega)
 ·first | exact cell.data.plane | (have w0:=cell.data.plane; clear * - w0; omega)
 ·first | exact cell.data.plane_upper | (have w0:=cell.data.plane_upper; clear * - w0; omega)
 ·first | exact cell.data.determinant | (have w0:=cell.data.determinant; clear * - w0; omega)
 ·first | exact cell.data.companion | (have w0:=cell.data.companion; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.denominator | (have w0:=cell.data.denominator; clear * - w0; omega)
 ·first | exact cell.data.second_factor | (have w0:=cell.data.second_factor; clear * - w0; omega)
 ·first | exact cell.data.second_wronskian | (have w0:=cell.data.second_wronskian; clear * - w0; omega)
 ·first | exact cell.data.polar | (have w0:=cell.data.polar; clear * - w0; omega)
 ·first | exact cell.data.polar_lower | (have w0:=cell.data.polar_lower; clear * - w0; omega)
 ·first | exact cell.data.quartic | (have w0:=cell.data.quartic; clear * - w0; omega)
 ·first | exact cell.data.fourth | (have w0:=cell.data.fourth; clear * - w0; omega)
 ·intro t;have q:=cell.data.second_companion t;clear * - q;omega
 ·first | exact cell.bs.1 | (have w0:=cell.bs.1; clear * - w0; omega)
 ·first | exact cell.g0 | (have w0:=cell.g0; clear * - w0; omega)
 ·first | exact cell.node | (have w0:=cell.node; clear * - w0; omega)
 ·first | exact cell.h0 | (have w0:=cell.h0; clear * - w0; omega)
 ·first | exact cell.hc | (have w0:=cell.hc; clear * - w0; omega)
 ·first | exact cell.hh | (have w0:=cell.hh; clear * - w0; omega)
 ·first | exact cell.tp | (have w0:=cell.tp; clear * - w0; omega)
 ·first | exact cell.ro | (have w0:=cell.ro; clear * - w0; omega)
 ·first | exact cell.sharp | (have w0:=cell.sharp; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact red2 | (have w0:=red2; clear * - w0; omega)
 ·first | exact zer | (have w0:=zer; clear * - w0; omega)
 ·first | exact zer | (have w0:=zer; clear * - w0; omega)
 ·first | exact zer | (have w0:=zer; clear * - w0; omega)
 ·first | exact zer | (have w0:=zer; clear * - w0; omega)
 ·first | exact zer | (have w0:=zer; clear * - w0; omega)
 ·first | exact (prior.2 rfl).1 | (have w0:=(prior.2 rfl).1; clear * - w0; omega)
 ·first | exact pol.1 | (have w0:=pol.1; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·have w0:=pick.old rfl;clear * - w0;simp only [Tag.route,Route.point] at w0 <;> omega
 ·first | exact dt | (have w0:=dt; clear * - w0; omega)
 ·first | exact dt | (have w0:=dt; clear * - w0; omega)
 ·first | exact aux83 | (have w0:=aux83; clear * - w0; omega)
 ·first | exact aux84 | (have w0:=aux84; clear * - w0; omega)
theorem checkf875 {flag active:Bool} {tier:SecTier73} (lv:utO tier)
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}

 (cell:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nq.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nq.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true true zR zT zPay)
 (layer:true=true→if true then (zR-zT)%32=0 ∧ (if false then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if true then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:true=true→utv tier zg1 zzd zsec)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→uAZC true true true tier zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.nq flag active true true true true true false tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤5*zk+(-1)*zl+(-6)*zs+1*za+4*zd+(-1)*zo+(-1)*(za%2)+18*zi+2*zP:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 suffices ans:0≤(((((((((0+(5*zk))+((-1)*zl))+((-6)*zs))+(1*za))+(4*zd))+((-1)*zo))+((-1)*(za%2)))+(18*zi))+(2*zP)) by omega
 refine ubP.Trace75.Af8.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zw:=zw) (zPay:=zPay) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact cell.data.leading | (have w0:=cell.data.leading; clear * - w0; omega)
 ·first | exact cell.data.middle | (have w0:=cell.data.middle; clear * - w0; omega)
 ·first | exact cell.data.factor | (have w0:=cell.data.factor; clear * - w0; omega)
 ·first | exact cell.data.wronskian | (have w0:=cell.data.wronskian; clear * - w0; omega)
 ·first | exact cell.data.plane | (have w0:=cell.data.plane; clear * - w0; omega)
 ·first | exact cell.data.plane_upper | (have w0:=cell.data.plane_upper; clear * - w0; omega)
 ·first | exact cell.data.determinant | (have w0:=cell.data.determinant; clear * - w0; omega)
 ·first | exact cell.data.companion | (have w0:=cell.data.companion; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.denominator | (have w0:=cell.data.denominator; clear * - w0; omega)
 ·first | exact cell.data.second_factor | (have w0:=cell.data.second_factor; clear * - w0; omega)
 ·first | exact cell.data.second_wronskian | (have w0:=cell.data.second_wronskian; clear * - w0; omega)
 ·first | exact cell.data.polar | (have w0:=cell.data.polar; clear * - w0; omega)
 ·first | exact cell.data.polar_lower | (have w0:=cell.data.polar_lower; clear * - w0; omega)
 ·first | exact cell.data.quartic | (have w0:=cell.data.quartic; clear * - w0; omega)
 ·first | exact cell.data.fourth | (have w0:=cell.data.fourth; clear * - w0; omega)
 ·intro t;have q:=cell.data.second_companion t;clear * - q;omega
 ·first | exact cell.bs.1 | (have w0:=cell.bs.1; clear * - w0; omega)
 ·first | exact cell.g0 | (have w0:=cell.g0; clear * - w0; omega)
 ·first | exact cell.g1 | (have w0:=cell.g1; clear * - w0; omega)
 ·first | exact cell.node | (have w0:=cell.node; clear * - w0; omega)
 ·first | exact cell.par | (have w0:=cell.par; clear * - w0; omega)
 ·first | exact cell.h0 | (have w0:=cell.h0; clear * - w0; omega)
 ·first | exact cell.hc | (have w0:=cell.hc; clear * - w0; omega)
 ·first | exact cell.hh | (have w0:=cell.hh; clear * - w0; omega)
 ·first | exact cell.tp | (have w0:=cell.tp; clear * - w0; omega)
 ·first | exact cell.ro | (have w0:=cell.ro; clear * - w0; omega)
 ·first | exact cell.sharp | (have w0:=cell.sharp; clear * - w0; omega)
 ·first | exact cell.sharper | (have w0:=cell.sharper; clear * - w0; omega)
 ·first | exact cell.yr | (have w0:=cell.yr; clear * - w0; omega)
 ·first | exact cell.red | (have w0:=cell.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact red2 | (have w0:=red2; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact gd rfl | (have w0:=gd rfl; clear * - w0; omega)
 ·first | exact prior.1 rfl | (have w0:=prior.1 rfl; clear * - w0; omega)
 ·intro h;exact pair h.1 h.2.1 (zo/2) (by omega)
 ·first | exact pol.1 | (have w0:=pol.1; clear * - w0; omega)
 ·first | exact pol.2.2 | (have w0:=pol.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.1.2.2 | (have w0:=tr.1.2.2; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).1 | (have w0:=(tr.2.2 rfl).1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.1 | (have w0:=(tr.2.2 rfl).2.1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.2 | (have w0:=(tr.2.2 rfl).2.2; clear * - w0; omega)
 ·first | exact sdef | (have w0:=sdef; clear * - w0; omega)
 ·first | exact j0.1.1 | (have w0:=j0.1.1; clear * - w0; omega)
 ·first | exact j0.1.2.1 | (have w0:=j0.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.1 | (have w0:=j0.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.1 | (have w0:=j0.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.1.1 | (have w0:=j0.2.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.2 | (have w0:=j0.2.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.1 | (have w0:=j0.2.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.2 | (have w0:=j0.2.2.2.2.2; clear * - w0; omega)
theorem checkgA75 {flag active:Bool} {tier:SecTier73} (lv:utO tier)
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}

 (cell:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nq.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nq.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true true zR zT zPay)
 (layer:true=true→if true then (zR-zT)%32=0 ∧ (if true then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if true then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:true=true→utv tier zg1 zzd zsec)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→uAZC true true true tier zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.nq flag active true true true true true true tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤38*zk+(-75)*zs+19*za+38*zd+(-19)*(za%2)+152*zi+(-21)*zb+38*zP+1*zR:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 suffices ans:0≤(((((((((0+(38*zk))+((-75)*zs))+(19*za))+(38*zd))+((-19)*(za%2)))+(152*zi))+((-21)*zb))+(38*zP))+(1*zR)) by omega
 refine ubP.Trace75.AgA.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zw:=zw) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact cell.data.leading | (have w0:=cell.data.leading; clear * - w0; omega)
 ·first | exact cell.data.middle | (have w0:=cell.data.middle; clear * - w0; omega)
 ·first | exact cell.data.factor | (have w0:=cell.data.factor; clear * - w0; omega)
 ·first | exact cell.data.wronskian | (have w0:=cell.data.wronskian; clear * - w0; omega)
 ·first | exact cell.data.plane | (have w0:=cell.data.plane; clear * - w0; omega)
 ·first | exact cell.data.plane_upper | (have w0:=cell.data.plane_upper; clear * - w0; omega)
 ·first | exact cell.data.determinant | (have w0:=cell.data.determinant; clear * - w0; omega)
 ·first | exact cell.data.companion | (have w0:=cell.data.companion; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.denominator | (have w0:=cell.data.denominator; clear * - w0; omega)
 ·first | exact cell.data.second_factor | (have w0:=cell.data.second_factor; clear * - w0; omega)
 ·first | exact cell.data.second_wronskian | (have w0:=cell.data.second_wronskian; clear * - w0; omega)
 ·first | exact cell.data.polar | (have w0:=cell.data.polar; clear * - w0; omega)
 ·first | exact cell.data.polar_lower | (have w0:=cell.data.polar_lower; clear * - w0; omega)
 ·first | exact cell.data.quartic | (have w0:=cell.data.quartic; clear * - w0; omega)
 ·first | exact cell.data.fourth | (have w0:=cell.data.fourth; clear * - w0; omega)
 ·intro t;have q:=cell.data.second_companion t;clear * - q;omega
 ·first | exact cell.bs.1 | (have w0:=cell.bs.1; clear * - w0; omega)
 ·first | exact cell.bs.2 | (have w0:=cell.bs.2; clear * - w0; omega)
 ·first | exact cell.g0 | (have w0:=cell.g0; clear * - w0; omega)
 ·first | exact cell.g1 | (have w0:=cell.g1; clear * - w0; omega)
 ·first | exact cell.node | (have w0:=cell.node; clear * - w0; omega)
 ·first | exact cell.par | (have w0:=cell.par; clear * - w0; omega)
 ·exact fun h=>cell.boost h.1 h.2
 ·first | exact cell.h0 | (have w0:=cell.h0; clear * - w0; omega)
 ·first | exact cell.hc | (have w0:=cell.hc; clear * - w0; omega)
 ·first | exact cell.hh | (have w0:=cell.hh; clear * - w0; omega)
 ·first | exact cell.tp | (have w0:=cell.tp; clear * - w0; omega)
 ·first | exact cell.ro | (have w0:=cell.ro; clear * - w0; omega)
 ·exact fun h=>cell.one h.1 h.2.1 h.2.2
 ·first | exact cell.sharp | (have w0:=cell.sharp; clear * - w0; omega)
 ·first | exact cell.sharper | (have w0:=cell.sharper; clear * - w0; omega)
 ·first | exact cell.yr | (have w0:=cell.yr; clear * - w0; omega)
 ·first | exact cell.red | (have w0:=cell.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact red2 | (have w0:=red2; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact prior.1 rfl | (have w0:=prior.1 rfl; clear * - w0; omega)
 ·first | exact pol.1 | (have w0:=pol.1; clear * - w0; omega)
 ·first | exact pol.2.2 | (have w0:=pol.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.2 | (have w0:=tr.1.2.2; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).1 | (have w0:=(tr.2.2 rfl).1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.1 | (have w0:=(tr.2.2 rfl).2.1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.2 | (have w0:=(tr.2.2 rfl).2.2; clear * - w0; omega)
 ·first | exact sdef | (have w0:=sdef; clear * - w0; omega)
 ·first | exact j0.1.1 | (have w0:=j0.1.1; clear * - w0; omega)
 ·first | exact j0.1.2.1 | (have w0:=j0.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.1 | (have w0:=j0.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.1 | (have w0:=j0.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.1.1 | (have w0:=j0.2.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.1 | (have w0:=j0.2.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·clear * - d0 layer more site sb sdef lv
  cases tier <;> simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
theorem checkgB75 {flag active:Bool}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}

 (cell:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nq.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nq.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true true zR zT zPay)
 (layer:true=true→if true then (zR-zT)%32=0 ∧ (if true then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if true then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:true=true→utv .two zg1 zzd zsec)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→uAZC true true true .two zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.nq flag active true true true true true true .two zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤(-21)*zs+9*za+28*zd+(-9)*(za%2)+23*zi+(-1)*zb+24*zP+1*zR+19*zsec:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have aux112:0≤ufq .nq2_tpl_s2_0 zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec:=by
   exact uDN0 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (layer rfl).2 (site rfl).1 (site rfl).2.1  (site rfl).2.2 (contract (Or.inl rfl) rfl)
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux112
 suffices ans:0≤(((((((((0+((-21)*zs))+(9*za))+(28*zd))+((-9)*(za%2)))+(23*zi))+((-1)*zb))+(24*zP))+(1*zR))+(19*zsec)) by omega
 refine ubP.Trace75.AgB.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zw:=zw) (zsec:=zsec) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact cell.data.leading | (have w0:=cell.data.leading; clear * - w0; omega)
 ·first | exact cell.data.middle | (have w0:=cell.data.middle; clear * - w0; omega)
 ·first | exact cell.data.factor | (have w0:=cell.data.factor; clear * - w0; omega)
 ·first | exact cell.data.wronskian | (have w0:=cell.data.wronskian; clear * - w0; omega)
 ·first | exact cell.data.plane | (have w0:=cell.data.plane; clear * - w0; omega)
 ·first | exact cell.data.plane_upper | (have w0:=cell.data.plane_upper; clear * - w0; omega)
 ·first | exact cell.data.determinant | (have w0:=cell.data.determinant; clear * - w0; omega)
 ·first | exact cell.data.companion | (have w0:=cell.data.companion; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.denominator | (have w0:=cell.data.denominator; clear * - w0; omega)
 ·first | exact cell.data.second_factor | (have w0:=cell.data.second_factor; clear * - w0; omega)
 ·first | exact cell.data.second_wronskian | (have w0:=cell.data.second_wronskian; clear * - w0; omega)
 ·first | exact cell.data.polar | (have w0:=cell.data.polar; clear * - w0; omega)
 ·first | exact cell.data.polar_lower | (have w0:=cell.data.polar_lower; clear * - w0; omega)
 ·first | exact cell.data.quartic | (have w0:=cell.data.quartic; clear * - w0; omega)
 ·first | exact cell.data.fourth | (have w0:=cell.data.fourth; clear * - w0; omega)
 ·intro t;have q:=cell.data.second_companion t;clear * - q;omega
 ·first | exact cell.bs.1 | (have w0:=cell.bs.1; clear * - w0; omega)
 ·first | exact cell.bs.2 | (have w0:=cell.bs.2; clear * - w0; omega)
 ·first | exact cell.g0 | (have w0:=cell.g0; clear * - w0; omega)
 ·first | exact cell.g1 | (have w0:=cell.g1; clear * - w0; omega)
 ·first | exact cell.node | (have w0:=cell.node; clear * - w0; omega)
 ·first | exact cell.par | (have w0:=cell.par; clear * - w0; omega)
 ·first | exact cell.h0 | (have w0:=cell.h0; clear * - w0; omega)
 ·first | exact cell.tp | (have w0:=cell.tp; clear * - w0; omega)
 ·first | exact cell.ro | (have w0:=cell.ro; clear * - w0; omega)
 ·first | exact cell.sharp | (have w0:=cell.sharp; clear * - w0; omega)
 ·first | exact cell.sharper | (have w0:=cell.sharper; clear * - w0; omega)
 ·first | exact cell.yr | (have w0:=cell.yr; clear * - w0; omega)
 ·first | exact cell.red | (have w0:=cell.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact red2 | (have w0:=red2; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact gd rfl | (have w0:=gd rfl; clear * - w0; omega)
 ·first | exact prior.1 rfl | (have w0:=prior.1 rfl; clear * - w0; omega)
 ·first | exact pol.1 | (have w0:=pol.1; clear * - w0; omega)
 ·first | exact pol.2.1 | (have w0:=pol.2.1; clear * - w0; omega)
 ·first | exact pol.2.2 | (have w0:=pol.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.1.2.2 | (have w0:=tr.1.2.2; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).1 | (have w0:=(tr.2.2 rfl).1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.1 | (have w0:=(tr.2.2 rfl).2.1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.2 | (have w0:=(tr.2.2 rfl).2.2; clear * - w0; omega)
 ·first | exact sdef | (have w0:=sdef; clear * - w0; omega)
 ·first | exact j0.1.1 | (have w0:=j0.1.1; clear * - w0; omega)
 ·first | exact j0.1.2.1 | (have w0:=j0.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.1 | (have w0:=j0.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.1.1 | (have w0:=j0.2.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.2 | (have w0:=j0.2.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.1 | (have w0:=j0.2.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.2 | (have w0:=j0.2.2.2.2.2; clear * - w0; omega)
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·first | exact aux112 | (have w0:=aux112; clear * - w0; omega)
theorem checkgC75 {flag active top:Bool} {tier:SecTier73} (lv:utO tier)
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}

 (cell:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nq.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nq.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true true zR zT zPay)
 (layer:true=true→if false then (zR-zT)%32=0 ∧ (if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if true then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:true=true→utv tier zg1 zzd zsec)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→uAZC true true true tier zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.nq flag active true true true true false top tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤4*zk+(-1)*zl+(-5)*zs+1*za+2*zd+(-1)*(za%2)+14*zi+2*zP+(-1)*zR+1*zw:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have aux100:=g.g60
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux100
 have aux101:=g.g62
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux101
 have aux102:=g.g63
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux102
 have aux104:=g.g65
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux104
 have aux106:=g.g67
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux106
 have aux107:0≤ufq .nq3_g4_1 zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec:=by
   have d:(zg1%4=0∧zzd%4=0):=by
    have p:=site rfl
    clear * - p lv
    cases tier <;> simp only [utv,utO,uzm] at * <;> omega
   obtain ⟨sg,sz⟩:=d
   exact uDN1 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflag:=flag) (bactive:=active) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol ((deep (Or.inl rfl)).2 rfl rfl) sg sz (layer rfl) g.g60 g.g62 g.g68 g.g63 g.g65 g.g67 g.g70
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux107
 have aux108:=g.g68
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux108
 have aux109:=g.g70
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux109
 suffices ans:0≤((((((((((0+(4*zk))+((-1)*zl))+((-5)*zs))+(1*za))+(2*zd))+((-1)*(za%2)))+(14*zi))+(2*zP))+((-1)*zR))+(1*zw)) by omega
 refine ubP.Trace75.AgC.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zw:=zw) (zPay:=zPay) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact cell.data.leading | (have w0:=cell.data.leading; clear * - w0; omega)
 ·first | exact cell.data.middle | (have w0:=cell.data.middle; clear * - w0; omega)
 ·first | exact cell.data.factor | (have w0:=cell.data.factor; clear * - w0; omega)
 ·first | exact cell.data.wronskian | (have w0:=cell.data.wronskian; clear * - w0; omega)
 ·first | exact cell.data.plane | (have w0:=cell.data.plane; clear * - w0; omega)
 ·first | exact cell.data.plane_upper | (have w0:=cell.data.plane_upper; clear * - w0; omega)
 ·first | exact cell.data.determinant | (have w0:=cell.data.determinant; clear * - w0; omega)
 ·first | exact cell.data.companion | (have w0:=cell.data.companion; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.denominator | (have w0:=cell.data.denominator; clear * - w0; omega)
 ·first | exact cell.data.second_factor | (have w0:=cell.data.second_factor; clear * - w0; omega)
 ·first | exact cell.data.second_wronskian | (have w0:=cell.data.second_wronskian; clear * - w0; omega)
 ·first | exact cell.data.polar | (have w0:=cell.data.polar; clear * - w0; omega)
 ·first | exact cell.data.polar_lower | (have w0:=cell.data.polar_lower; clear * - w0; omega)
 ·first | exact cell.data.quartic | (have w0:=cell.data.quartic; clear * - w0; omega)
 ·first | exact cell.data.fourth | (have w0:=cell.data.fourth; clear * - w0; omega)
 ·intro t;have q:=cell.data.second_companion t;clear * - q;omega
 ·first | exact cell.bs.1 | (have w0:=cell.bs.1; clear * - w0; omega)
 ·first | exact cell.g0 | (have w0:=cell.g0; clear * - w0; omega)
 ·first | exact cell.g1 | (have w0:=cell.g1; clear * - w0; omega)
 ·first | exact cell.node | (have w0:=cell.node; clear * - w0; omega)
 ·first | exact cell.h0 | (have w0:=cell.h0; clear * - w0; omega)
 ·first | exact cell.hc | (have w0:=cell.hc; clear * - w0; omega)
 ·first | exact cell.hh | (have w0:=cell.hh; clear * - w0; omega)
 ·first | exact cell.tp | (have w0:=cell.tp; clear * - w0; omega)
 ·first | exact cell.ro | (have w0:=cell.ro; clear * - w0; omega)
 ·first | exact cell.sharp | (have w0:=cell.sharp; clear * - w0; omega)
 ·first | exact cell.sharper | (have w0:=cell.sharper; clear * - w0; omega)
 ·first | exact cell.yr | (have w0:=cell.yr; clear * - w0; omega)
 ·first | exact cell.red | (have w0:=cell.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact red2 | (have w0:=red2; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact gd rfl | (have w0:=gd rfl; clear * - w0; omega)
 ·first | exact prior.1 rfl | (have w0:=prior.1 rfl; clear * - w0; omega)
 ·first | exact pol.1 | (have w0:=pol.1; clear * - w0; omega)
 ·first | exact pol.2.2 | (have w0:=pol.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).1 | (have w0:=(tr.2.2 rfl).1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.1 | (have w0:=(tr.2.2 rfl).2.1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.2 | (have w0:=(tr.2.2 rfl).2.2; clear * - w0; omega)
 ·first | exact sdef | (have w0:=sdef; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.1 | (have w0:=j0.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.1 | (have w0:=j0.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.1.1 | (have w0:=j0.2.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.1 | (have w0:=j0.2.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.1 | (have w0:=j0.2.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.2 | (have w0:=j0.2.2.2.2.2; clear * - w0; omega)
 ·first | exact new.2.1 | (have w0:=new.2.1; clear * - w0; omega)
 ·first | exact new.2.2.x₀ | (have w0:=new.2.2.x₀; clear * - w0; omega)
 ·first | exact new.2.2.y₀ | (have w0:=new.2.2.y₀; clear * - w0; omega)
 ·first | exact aux100 | (have w0:=aux100; clear * - w0; omega)
 ·first | exact aux101 | (have w0:=aux101; clear * - w0; omega)
 ·first | exact aux102 | (have w0:=aux102; clear * - w0; omega)
 ·first | exact aux104 | (have w0:=aux104; clear * - w0; omega)
 ·first | exact aux106 | (have w0:=aux106; clear * - w0; omega)
 ·first | exact aux107 | (have w0:=aux107; clear * - w0; omega)
 ·first | exact aux108 | (have w0:=aux108; clear * - w0; omega)
 ·first | exact aux109 | (have w0:=aux109; clear * - w0; omega)
theorem checkgE75 {flag active deeper top:Bool} {tier:SecTier73}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}

 (cell:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nq.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nq.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true false zR zT zPay)
 (layer:false=true→if deeper then (zR-zT)%32=0 ∧ (if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if false then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:false=true→utv tier zg1 zzd zsec)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→uAZC false true false tier zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.nq flag active true true false false deeper top tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤1*zk+(-2)*zs+1*za+1*zd+(-1)*(za%2)+4*zi+1*zP:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 suffices ans:0≤(((((((0+(1*zk))+((-2)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(4*zi))+(1*zP)) by omega
 refine ubP.Trace75.AgE.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zw:=zw) (zPay:=zPay) (zsec:=zsec) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact cell.data.leading | (have w0:=cell.data.leading; clear * - w0; omega)
 ·first | exact cell.data.middle | (have w0:=cell.data.middle; clear * - w0; omega)
 ·first | exact cell.data.factor | (have w0:=cell.data.factor; clear * - w0; omega)
 ·first | exact cell.data.wronskian | (have w0:=cell.data.wronskian; clear * - w0; omega)
 ·first | exact cell.data.plane | (have w0:=cell.data.plane; clear * - w0; omega)
 ·first | exact cell.data.plane_upper | (have w0:=cell.data.plane_upper; clear * - w0; omega)
 ·first | exact cell.data.determinant | (have w0:=cell.data.determinant; clear * - w0; omega)
 ·first | exact cell.data.companion | (have w0:=cell.data.companion; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.denominator | (have w0:=cell.data.denominator; clear * - w0; omega)
 ·first | exact cell.data.second_factor | (have w0:=cell.data.second_factor; clear * - w0; omega)
 ·first | exact cell.data.second_wronskian | (have w0:=cell.data.second_wronskian; clear * - w0; omega)
 ·first | exact cell.data.polar_lower | (have w0:=cell.data.polar_lower; clear * - w0; omega)
 ·first | exact cell.data.quartic | (have w0:=cell.data.quartic; clear * - w0; omega)
 ·first | exact cell.data.fourth | (have w0:=cell.data.fourth; clear * - w0; omega)
 ·intro t;have q:=cell.data.second_companion t;clear * - q;omega
 ·first | exact cell.bs.1 | (have w0:=cell.bs.1; clear * - w0; omega)
 ·first | exact cell.g0 | (have w0:=cell.g0; clear * - w0; omega)
 ·first | exact cell.g1 | (have w0:=cell.g1; clear * - w0; omega)
 ·first | exact cell.node | (have w0:=cell.node; clear * - w0; omega)
 ·first | exact cell.h0 | (have w0:=cell.h0; clear * - w0; omega)
 ·first | exact cell.tp | (have w0:=cell.tp; clear * - w0; omega)
 ·first | exact cell.sharp | (have w0:=cell.sharp; clear * - w0; omega)
 ·first | exact cell.yr | (have w0:=cell.yr; clear * - w0; omega)
 ·first | exact cell.red | (have w0:=cell.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact red2 | (have w0:=red2; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact prior.1 rfl | (have w0:=prior.1 rfl; clear * - w0; omega)
 ·first | exact pol.1 | (have w0:=pol.1; clear * - w0; omega)
 ·first | exact pol.2.2 | (have w0:=pol.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact sdef | (have w0:=sdef; clear * - w0; omega)
 ·first | exact j0.1.1 | (have w0:=j0.1.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.1 | (have w0:=j0.2.2.2.2.1; clear * - w0; omega)
theorem checkgG75 {flag active deeper top:Bool}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}

 (cell:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nq.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nq.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true false zR zT zPay)
 (layer:false=true→if deeper then (zR-zT)%32=0 ∧ (if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if true then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:true=true→utv .two zg1 zzd zsec)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→uAZC true true false .two zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.nq flag active true true false true deeper top .two zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤5*zk+(-1)*zl+(-4)*zs+1*za+2*zd+1*zo+(-1)*(za%2)+19*zi+4*zP+(-2)*zR+2*zH+3*zT+2*zw:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have aux106:=g.g60
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux106
 have aux108:=g.g63
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux108
 have aux110:=g.g65
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux110
 have aux112:=g.g67
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux112
 have aux115:=g.g68
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux115
 have aux117:=g.g70
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux117
 suffices ans:0≤(((((((((((((0+(5*zk))+((-1)*zl))+((-4)*zs))+(1*za))+(2*zd))+(1*zo))+((-1)*(za%2)))+(19*zi))+(4*zP))+((-2)*zR))+(2*zH))+(3*zT))+(2*zw)) by omega
 refine ubP.Trace75.AgG.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zw:=zw) (zPay:=zPay) (zsec:=zsec) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact cell.data.leading | (have w0:=cell.data.leading; clear * - w0; omega)
 ·first | exact cell.data.middle | (have w0:=cell.data.middle; clear * - w0; omega)
 ·first | exact cell.data.factor | (have w0:=cell.data.factor; clear * - w0; omega)
 ·first | exact cell.data.wronskian | (have w0:=cell.data.wronskian; clear * - w0; omega)
 ·first | exact cell.data.plane | (have w0:=cell.data.plane; clear * - w0; omega)
 ·first | exact cell.data.plane_upper | (have w0:=cell.data.plane_upper; clear * - w0; omega)
 ·first | exact cell.data.determinant | (have w0:=cell.data.determinant; clear * - w0; omega)
 ·first | exact cell.data.companion | (have w0:=cell.data.companion; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.denominator | (have w0:=cell.data.denominator; clear * - w0; omega)
 ·first | exact cell.data.second_factor | (have w0:=cell.data.second_factor; clear * - w0; omega)
 ·first | exact cell.data.second_wronskian | (have w0:=cell.data.second_wronskian; clear * - w0; omega)
 ·first | exact cell.data.polar | (have w0:=cell.data.polar; clear * - w0; omega)
 ·first | exact cell.data.quartic | (have w0:=cell.data.quartic; clear * - w0; omega)
 ·first | exact cell.data.fourth | (have w0:=cell.data.fourth; clear * - w0; omega)
 ·intro t;have q:=cell.data.second_companion t;clear * - q;omega
 ·first | exact cell.bs.1 | (have w0:=cell.bs.1; clear * - w0; omega)
 ·first | exact cell.g0 | (have w0:=cell.g0; clear * - w0; omega)
 ·first | exact cell.g1 | (have w0:=cell.g1; clear * - w0; omega)
 ·first | exact cell.node | (have w0:=cell.node; clear * - w0; omega)
 ·first | exact cell.s0 | (have w0:=cell.s0; clear * - w0; omega)
 ·first | exact cell.h0 | (have w0:=cell.h0; clear * - w0; omega)
 ·first | exact cell.hc | (have w0:=cell.hc; clear * - w0; omega)
 ·first | exact cell.hh | (have w0:=cell.hh; clear * - w0; omega)
 ·first | exact cell.tp | (have w0:=cell.tp; clear * - w0; omega)
 ·first | exact cell.ro | (have w0:=cell.ro; clear * - w0; omega)
 ·first | exact cell.sharp | (have w0:=cell.sharp; clear * - w0; omega)
 ·first | exact cell.sharper | (have w0:=cell.sharper; clear * - w0; omega)
 ·first | exact cell.yr | (have w0:=cell.yr; clear * - w0; omega)
 ·first | exact cell.red | (have w0:=cell.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact red2 | (have w0:=red2; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact prior.1 rfl | (have w0:=prior.1 rfl; clear * - w0; omega)
 ·first | exact pol.1 | (have w0:=pol.1; clear * - w0; omega)
 ·first | exact pol.2.1 | (have w0:=pol.2.1; clear * - w0; omega)
 ·first | exact pol.2.2 | (have w0:=pol.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).1 | (have w0:=(tr.2.2 rfl).1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.1 | (have w0:=(tr.2.2 rfl).2.1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.2 | (have w0:=(tr.2.2 rfl).2.2; clear * - w0; omega)
 ·first | exact sdef | (have w0:=sdef; clear * - w0; omega)
 ·first | exact j0.1.1 | (have w0:=j0.1.1; clear * - w0; omega)
 ·first | exact j0.1.2.1 | (have w0:=j0.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.2.1 | (have w0:=j0.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.1 | (have w0:=j0.2.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.2 | (have w0:=j0.2.2.2.2.2; clear * - w0; omega)
 ·first | exact new.2.1 | (have w0:=new.2.1; clear * - w0; omega)
 ·first | exact new.2.2.x₀ | (have w0:=new.2.2.x₀; clear * - w0; omega)
 ·first | exact new.2.2.y₀ | (have w0:=new.2.2.y₀; clear * - w0; omega)
 ·first | exact new.2.2.u₁ | (have w0:=new.2.2.u₁; clear * - w0; omega)
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·first | exact aux106 | (have w0:=aux106; clear * - w0; omega)
 ·first | exact aux108 | (have w0:=aux108; clear * - w0; omega)
 ·first | exact aux110 | (have w0:=aux110; clear * - w0; omega)
 ·first | exact aux112 | (have w0:=aux112; clear * - w0; omega)
 ·first | exact aux115 | (have w0:=aux115; clear * - w0; omega)
 ·first | exact aux117 | (have w0:=aux117; clear * - w0; omega)
theorem checkgJ75 {flag active fine deeper top:Bool} {tier:SecTier73}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}

 (cell:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nq.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nq.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true false fine zR zT zPay)
 (layer:fine=true→if deeper then (zR-zT)%32=0 ∧ (if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if false then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:false=true→utv tier zg1 zzd zsec)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→uAZC false false fine tier zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.nq flag active true false fine false deeper top tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤(-1)*zl+1*za+2*zd+(-1)*(za%2)+5*zi+2*zP+2*zsec:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have aux114:0≤ufq .nq6_s1_0 zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec:=by
   exact uDOC (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.1 (by omega) (by omega) (deep (Or.inl rfl)).1.2 more.2 (contract (Or.inl rfl) rfl)
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux114
 suffices ans:0≤(((((((0+((-1)*zl))+(1*za))+(2*zd))+((-1)*(za%2)))+(5*zi))+(2*zP))+(2*zsec)) by omega
 refine ubP.Trace75.AgJ.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zw:=zw) (zPay:=zPay) (zsec:=zsec) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact cell.data.leading | (have w0:=cell.data.leading; clear * - w0; omega)
 ·first | exact cell.data.middle | (have w0:=cell.data.middle; clear * - w0; omega)
 ·first | exact cell.data.factor | (have w0:=cell.data.factor; clear * - w0; omega)
 ·first | exact cell.data.wronskian | (have w0:=cell.data.wronskian; clear * - w0; omega)
 ·first | exact cell.data.plane_upper | (have w0:=cell.data.plane_upper; clear * - w0; omega)
 ·first | exact cell.data.determinant | (have w0:=cell.data.determinant; clear * - w0; omega)
 ·first | exact cell.data.companion | (have w0:=cell.data.companion; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.denominator | (have w0:=cell.data.denominator; clear * - w0; omega)
 ·first | exact cell.data.second_factor | (have w0:=cell.data.second_factor; clear * - w0; omega)
 ·first | exact cell.data.second_wronskian | (have w0:=cell.data.second_wronskian; clear * - w0; omega)
 ·first | exact cell.data.polar | (have w0:=cell.data.polar; clear * - w0; omega)
 ·first | exact cell.data.quartic | (have w0:=cell.data.quartic; clear * - w0; omega)
 ·first | exact cell.g0 | (have w0:=cell.g0; clear * - w0; omega)
 ·first | exact cell.g1 | (have w0:=cell.g1; clear * - w0; omega)
 ·first | exact cell.node | (have w0:=cell.node; clear * - w0; omega)
 ·first | exact cell.h0 | (have w0:=cell.h0; clear * - w0; omega)
 ·first | exact cell.sharp | (have w0:=cell.sharp; clear * - w0; omega)
 ·first | exact cell.sharper | (have w0:=cell.sharper; clear * - w0; omega)
 ·first | exact cell.yr | (have w0:=cell.yr; clear * - w0; omega)
 ·first | exact cell.red | (have w0:=cell.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact gd rfl | (have w0:=gd rfl; clear * - w0; omega)
 ·first | exact pol.1 | (have w0:=pol.1; clear * - w0; omega)
 ·first | exact pol.2.2 | (have w0:=pol.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.1 | (have w0:=j0.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.2.1 | (have w0:=j0.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.1 | (have w0:=j0.2.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.2 | (have w0:=j0.2.2.2.2.2; clear * - w0; omega)
 ·clear * - d0 layer more site sb sdef
  cases tier <;> simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  cases tier <;> simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  cases tier <;> simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  cases tier <;> simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·first | exact aux114 | (have w0:=aux114; clear * - w0; omega)
theorem checkgO75 {flag active:Bool}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}

 (cell:Cell Tag.nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nr flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nr.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nr.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nr.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nr=.nq∨Tag.nr=.nr)→uwk true true true zR zT zPay)
 (layer:true=true→if true then (zR-zT)%32=0 ∧ (if false then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if true then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:true=true→utv .full zg1 zzd zsec)
 (contract:(Tag.nr=.nq∨Tag.nr=.nr)→true=true→uAZC true true true .full zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.nr flag active true true true true true false .full zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤52*zk+(-70)*zs+25*za+35*zd+8*zo+(-25)*(za%2)+206*zi+(-25)*zb+2*zyy+49*zP+32*zT+1*zv+16*zPay:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have aux98:=g.g60
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux98
 have aux102:=g.g65
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux102
 have aux103:=g.g66
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux103
 have aux105:=g.g68
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux105
 have aux106:=g.g70
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux106
 have aux107:=g.g71 false
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux107
 have aux108:=g.g71 true
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux108
 suffices ans:0≤(((((((((((((0+(52*zk))+((-70)*zs))+(25*za))+(35*zd))+(8*zo))+((-25)*(za%2)))+(206*zi))+((-25)*zb))+(2*zyy))+(49*zP))+(32*zT))+(1*zv))+(16*zPay)) by omega
 refine ubP.Trace75.AgO.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zv:=zv) (zPay:=zPay) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact cell.data.leading | (have w0:=cell.data.leading; clear * - w0; omega)
 ·first | exact cell.data.middle | (have w0:=cell.data.middle; clear * - w0; omega)
 ·first | exact cell.data.factor | (have w0:=cell.data.factor; clear * - w0; omega)
 ·first | exact cell.data.wronskian | (have w0:=cell.data.wronskian; clear * - w0; omega)
 ·first | exact cell.data.plane | (have w0:=cell.data.plane; clear * - w0; omega)
 ·first | exact cell.data.plane_upper | (have w0:=cell.data.plane_upper; clear * - w0; omega)
 ·first | exact cell.data.determinant | (have w0:=cell.data.determinant; clear * - w0; omega)
 ·first | exact cell.data.companion | (have w0:=cell.data.companion; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.denominator | (have w0:=cell.data.denominator; clear * - w0; omega)
 ·first | exact cell.data.second_factor | (have w0:=cell.data.second_factor; clear * - w0; omega)
 ·first | exact cell.data.second_wronskian | (have w0:=cell.data.second_wronskian; clear * - w0; omega)
 ·first | exact cell.data.polar | (have w0:=cell.data.polar; clear * - w0; omega)
 ·first | exact cell.data.polar_lower | (have w0:=cell.data.polar_lower; clear * - w0; omega)
 ·first | exact cell.data.quartic | (have w0:=cell.data.quartic; clear * - w0; omega)
 ·first | exact cell.data.fourth | (have w0:=cell.data.fourth; clear * - w0; omega)
 ·intro t;have q:=cell.data.second_companion t;clear * - q;omega
 ·first | exact cell.bs.1 | (have w0:=cell.bs.1; clear * - w0; omega)
 ·first | exact cell.bs.2 | (have w0:=cell.bs.2; clear * - w0; omega)
 ·first | exact cell.g0 | (have w0:=cell.g0; clear * - w0; omega)
 ·first | exact cell.g1 | (have w0:=cell.g1; clear * - w0; omega)
 ·first | exact cell.node | (have w0:=cell.node; clear * - w0; omega)
 ·first | exact cell.s0 | (have w0:=cell.s0; clear * - w0; omega)
 ·exact fun h=>cell.boost h.1 h.2
 ·first | exact cell.h0 | (have w0:=cell.h0; clear * - w0; omega)
 ·first | exact cell.hc | (have w0:=cell.hc; clear * - w0; omega)
 ·first | exact cell.hh | (have w0:=cell.hh; clear * - w0; omega)
 ·first | exact cell.tp | (have w0:=cell.tp; clear * - w0; omega)
 ·first | exact cell.ro | (have w0:=cell.ro; clear * - w0; omega)
 ·exact fun h=>cell.one h.1 h.2.1 h.2.2
 ·first | exact cell.sharp | (have w0:=cell.sharp; clear * - w0; omega)
 ·first | exact cell.sharper | (have w0:=cell.sharper; clear * - w0; omega)
 ·first | exact cell.yr | (have w0:=cell.yr; clear * - w0; omega)
 ·first | exact cell.red | (have w0:=cell.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact red2 | (have w0:=red2; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.1 | (have w0:=non.2.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact gd rfl | (have w0:=gd rfl; clear * - w0; omega)
 ·first | exact prior.1 rfl | (have w0:=prior.1 rfl; clear * - w0; omega)
 ·first | exact pol.1 | (have w0:=pol.1; clear * - w0; omega)
 ·first | exact pol.2.2 | (have w0:=pol.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.1.2.2 | (have w0:=tr.1.2.2; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).1 | (have w0:=(tr.2.2 rfl).1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.1 | (have w0:=(tr.2.2 rfl).2.1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.2 | (have w0:=(tr.2.2 rfl).2.2; clear * - w0; omega)
 ·first | exact sdef | (have w0:=sdef; clear * - w0; omega)
 ·first | exact j0.1.1 | (have w0:=j0.1.1; clear * - w0; omega)
 ·first | exact j0.1.2.1 | (have w0:=j0.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.1 | (have w0:=j0.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.1 | (have w0:=j0.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.1.1 | (have w0:=j0.2.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.1 | (have w0:=j0.2.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.2 | (have w0:=j0.2.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.1 | (have w0:=j0.2.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.2 | (have w0:=j0.2.2.2.2.2; clear * - w0; omega)
 ·first | exact new.2.1 | (have w0:=new.2.1; clear * - w0; omega)
 ·first | exact pick.quo rfl | (have w0:=pick.quo rfl; clear * - w0; omega)
 ·first | exact new.2.2.a | (have w0:=new.2.2.a; clear * - w0; omega)
 ·first | exact new.2.2.b | (have w0:=new.2.2.b; clear * - w0; omega)
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·first | exact aux98 | (have w0:=aux98; clear * - w0; omega)
 ·first | exact aux102 | (have w0:=aux102; clear * - w0; omega)
 ·first | exact aux103 | (have w0:=aux103; clear * - w0; omega)
 ·first | exact aux105 | (have w0:=aux105; clear * - w0; omega)
 ·first | exact aux106 | (have w0:=aux106; clear * - w0; omega)
 ·first | exact aux107 | (have w0:=aux107; clear * - w0; omega)
 ·first | exact aux108 | (have w0:=aux108; clear * - w0; omega)
theorem checkgP75 {flag active:Bool} {tier:SecTier73}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}

 (cell:Cell Tag.nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nr flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nr.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nr.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nr.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nr=.nq∨Tag.nr=.nr)→uwk true true true zR zT zPay)
 (layer:true=true→if true then (zR-zT)%32=0 ∧ (if true then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if true then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:true=true→utv tier zg1 zzd zsec)
 (contract:(Tag.nr=.nq∨Tag.nr=.nr)→true=true→uAZC true true true tier zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.nr flag active true true true true true true tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤35*zk+(-67)*zs+17*za+34*zd+(-1)*zo+(-17)*(za%2)+138*zi+(-21)*zb+32*zP+1*zR+1*zH:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 suffices ans:0≤(((((((((((0+(35*zk))+((-67)*zs))+(17*za))+(34*zd))+((-1)*zo))+((-17)*(za%2)))+(138*zi))+((-21)*zb))+(32*zP))+(1*zR))+(1*zH)) by omega
 refine ubP.Trace75.AgP.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zv:=zv) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact cell.data.leading | (have w0:=cell.data.leading; clear * - w0; omega)
 ·first | exact cell.data.middle | (have w0:=cell.data.middle; clear * - w0; omega)
 ·first | exact cell.data.factor | (have w0:=cell.data.factor; clear * - w0; omega)
 ·first | exact cell.data.wronskian | (have w0:=cell.data.wronskian; clear * - w0; omega)
 ·first | exact cell.data.plane | (have w0:=cell.data.plane; clear * - w0; omega)
 ·first | exact cell.data.plane_upper | (have w0:=cell.data.plane_upper; clear * - w0; omega)
 ·first | exact cell.data.determinant | (have w0:=cell.data.determinant; clear * - w0; omega)
 ·first | exact cell.data.companion | (have w0:=cell.data.companion; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.denominator | (have w0:=cell.data.denominator; clear * - w0; omega)
 ·first | exact cell.data.second_factor | (have w0:=cell.data.second_factor; clear * - w0; omega)
 ·first | exact cell.data.second_wronskian | (have w0:=cell.data.second_wronskian; clear * - w0; omega)
 ·first | exact cell.data.polar | (have w0:=cell.data.polar; clear * - w0; omega)
 ·first | exact cell.data.polar_lower | (have w0:=cell.data.polar_lower; clear * - w0; omega)
 ·first | exact cell.data.quartic | (have w0:=cell.data.quartic; clear * - w0; omega)
 ·first | exact cell.data.fourth | (have w0:=cell.data.fourth; clear * - w0; omega)
 ·intro t;have q:=cell.data.second_companion t;clear * - q;omega
 ·first | exact cell.bs.1 | (have w0:=cell.bs.1; clear * - w0; omega)
 ·first | exact cell.bs.2 | (have w0:=cell.bs.2; clear * - w0; omega)
 ·first | exact cell.g0 | (have w0:=cell.g0; clear * - w0; omega)
 ·first | exact cell.g1 | (have w0:=cell.g1; clear * - w0; omega)
 ·first | exact cell.node | (have w0:=cell.node; clear * - w0; omega)
 ·first | exact cell.s0 | (have w0:=cell.s0; clear * - w0; omega)
 ·exact fun h=>cell.boost h.1 h.2
 ·first | exact cell.h0 | (have w0:=cell.h0; clear * - w0; omega)
 ·first | exact cell.hc | (have w0:=cell.hc; clear * - w0; omega)
 ·first | exact cell.hh | (have w0:=cell.hh; clear * - w0; omega)
 ·first | exact cell.tp | (have w0:=cell.tp; clear * - w0; omega)
 ·first | exact cell.ro | (have w0:=cell.ro; clear * - w0; omega)
 ·exact fun h=>cell.one h.1 h.2.1 h.2.2
 ·first | exact cell.sharp | (have w0:=cell.sharp; clear * - w0; omega)
 ·first | exact cell.sharper | (have w0:=cell.sharper; clear * - w0; omega)
 ·first | exact cell.yr | (have w0:=cell.yr; clear * - w0; omega)
 ·first | exact cell.red | (have w0:=cell.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact red2 | (have w0:=red2; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact gd rfl | (have w0:=gd rfl; clear * - w0; omega)
 ·first | exact prior.1 rfl | (have w0:=prior.1 rfl; clear * - w0; omega)
 ·first | exact pol.1 | (have w0:=pol.1; clear * - w0; omega)
 ·first | exact pol.2.2 | (have w0:=pol.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).1 | (have w0:=(tr.2.2 rfl).1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.1 | (have w0:=(tr.2.2 rfl).2.1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.2 | (have w0:=(tr.2.2 rfl).2.2; clear * - w0; omega)
 ·first | exact sdef | (have w0:=sdef; clear * - w0; omega)
 ·first | exact j0.1.1 | (have w0:=j0.1.1; clear * - w0; omega)
 ·first | exact j0.1.2.1 | (have w0:=j0.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.1 | (have w0:=j0.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.1 | (have w0:=j0.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.1.1 | (have w0:=j0.2.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.1 | (have w0:=j0.2.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.2 | (have w0:=j0.2.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.1 | (have w0:=j0.2.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.2 | (have w0:=j0.2.2.2.2.2; clear * - w0; omega)
 ·first | exact new.2.1 | (have w0:=new.2.1; clear * - w0; omega)
 ·clear * - d0 layer more site sb sdef
  cases tier <;> simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
theorem checkgQ75 {flag active deeper top:Bool} {tier:SecTier73} (lv:utO tier)
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}

 (cell:Cell Tag.nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nr flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nr.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nr.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nr.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nr=.nq∨Tag.nr=.nr)→uwk true true false zR zT zPay)
 (layer:false=true→if deeper then (zR-zT)%32=0 ∧ (if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if true then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:true=true→utv tier zg1 zzd zsec)
 (contract:(Tag.nr=.nq∨Tag.nr=.nr)→true=true→uAZC true true false tier zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.nr flag active true true false true deeper top tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤2*zk+(-2)*zs+1*za+1*zo+(-1)*(za%2)+11*zi+2*zP+2*zT+1*zPay:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have aux104:0≤ufq .nr6_g4_0 zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec:=by
   have d:(zg1%4=0∧zzd%4=0):=by
    have p:=site rfl
    clear * - p lv
    cases tier <;> simp only [utv,utO,uzm] at * <;> omega
   obtain ⟨sg,sz⟩:=d
   exact uDOE (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inr rfl)).1.2 sg sz ((deep (Or.inr rfl)).2 rfl rfl)
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux104
 suffices ans:0≤(((((((((0+(2*zk))+((-2)*zs))+(1*za))+(1*zo))+((-1)*(za%2)))+(11*zi))+(2*zP))+(2*zT))+(1*zPay)) by omega
 refine ubP.Trace75.AgQ.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zv:=zv) (zPay:=zPay) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·rfl
 ·first | exact cell.data.leading | (have w0:=cell.data.leading; clear * - w0; omega)
 ·first | exact cell.data.middle | (have w0:=cell.data.middle; clear * - w0; omega)
 ·first | exact cell.data.factor | (have w0:=cell.data.factor; clear * - w0; omega)
 ·first | exact cell.data.wronskian | (have w0:=cell.data.wronskian; clear * - w0; omega)
 ·first | exact cell.data.plane | (have w0:=cell.data.plane; clear * - w0; omega)
 ·first | exact cell.data.plane_upper | (have w0:=cell.data.plane_upper; clear * - w0; omega)
 ·first | exact cell.data.determinant | (have w0:=cell.data.determinant; clear * - w0; omega)
 ·first | exact cell.data.companion | (have w0:=cell.data.companion; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.denominator | (have w0:=cell.data.denominator; clear * - w0; omega)
 ·first | exact cell.data.second_factor | (have w0:=cell.data.second_factor; clear * - w0; omega)
 ·first | exact cell.data.second_wronskian | (have w0:=cell.data.second_wronskian; clear * - w0; omega)
 ·first | exact cell.data.polar | (have w0:=cell.data.polar; clear * - w0; omega)
 ·first | exact cell.data.polar_lower | (have w0:=cell.data.polar_lower; clear * - w0; omega)
 ·first | exact cell.data.quartic | (have w0:=cell.data.quartic; clear * - w0; omega)
 ·first | exact cell.data.fourth | (have w0:=cell.data.fourth; clear * - w0; omega)
 ·intro t;have q:=cell.data.second_companion t;clear * - q;omega
 ·first | exact cell.bs.1 | (have w0:=cell.bs.1; clear * - w0; omega)
 ·first | exact cell.g0 | (have w0:=cell.g0; clear * - w0; omega)
 ·first | exact cell.g1 | (have w0:=cell.g1; clear * - w0; omega)
 ·first | exact cell.node | (have w0:=cell.node; clear * - w0; omega)
 ·first | exact cell.h0 | (have w0:=cell.h0; clear * - w0; omega)
 ·first | exact cell.hh | (have w0:=cell.hh; clear * - w0; omega)
 ·first | exact cell.tp | (have w0:=cell.tp; clear * - w0; omega)
 ·first | exact cell.ro | (have w0:=cell.ro; clear * - w0; omega)
 ·first | exact cell.sharp | (have w0:=cell.sharp; clear * - w0; omega)
 ·first | exact cell.sharper | (have w0:=cell.sharper; clear * - w0; omega)
 ·first | exact cell.yr | (have w0:=cell.yr; clear * - w0; omega)
 ·first | exact cell.red | (have w0:=cell.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·first | exact red2 | (have w0:=red2; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.1 | (have w0:=non.2.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact prior.1 rfl | (have w0:=prior.1 rfl; clear * - w0; omega)
 ·first | exact pol.1 | (have w0:=pol.1; clear * - w0; omega)
 ·first | exact pol.2.2 | (have w0:=pol.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).1 | (have w0:=(tr.2.2 rfl).1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.1 | (have w0:=(tr.2.2 rfl).2.1; clear * - w0; omega)
 ·first | exact sdef | (have w0:=sdef; clear * - w0; omega)
 ·first | exact j0.1.2.1 | (have w0:=j0.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.1 | (have w0:=j0.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.1 | (have w0:=j0.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.1 | (have w0:=j0.2.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.1 | (have w0:=j0.2.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.2 | (have w0:=j0.2.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.1 | (have w0:=j0.2.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.2 | (have w0:=j0.2.2.2.2.2; clear * - w0; omega)
 ·first | exact new.2.1 | (have w0:=new.2.1; clear * - w0; omega)
 ·clear * - d0 layer more site sb sdef lv
  cases tier <;> simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef lv
  cases tier <;> simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef lv
  cases tier <;> simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·first | exact aux104 | (have w0:=aux104; clear * - w0; omega)
private theorem eighthParityAt76 (k l s a d o idx tag R H f:ℤ)
 (factor:o=2*d+f) (shift:l%2=f) (source:f=0∨f=1)
 (paidOrders : (0 ≤ tag) ∧ (tag ≤ idx)) (heightNonneg : 0 ≤ H) (heightCap : H + idx ≤ 1)
 (paid0:0≤8*k-2*l-6*s+3*a+4*d-3*o-4*(a%2)+30*idx-16*tag+2*R+4*H)
 (paid1:0≤8*k-10*s+3*a+o-4*(a%2)+29*idx-15*tag+2*R+2*H) :
  0≤16*k-2*l-16*s+6*a+4*d-2*o-10*(a%2)+60*idx-32*tag+4*R+8*H:=by
 let c0:ℤ:=8*k-2*l-6*s+3*a+4*d-3*o-4*(a%2)+30*idx-16*tag+2*R+4*H
 let c1:ℤ:=8*k-10*s+3*a+o-4*(a%2)+29*idx-15*tag+2*R+2*H
 change 0≤c0 at paid0
 change 0≤c1 at paid1
 have mm:(c0+c1)%4=(2*a+3*idx+tag+2*H)%4:=by dsimp only[c0,c1];omega
 have rr:2*(a%2)-2*H-idx+tag≤c0+c1:=by clear * - mm paid0 paid1 paidOrders heightNonneg heightCap;omega
 dsimp only[c0,c1] at rr
 linarith only[rr]
private theorem rootHaAt76 {active flat pure fine even deeper top:Bool} {tier:SecTier73}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec:ℤ}
 (cell:Cell .ha zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior .ha zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd False)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (g:Grades74 .ha true active flat pure fine even deeper top tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) :
  0≤3*zk-2*zl+7*zd-4*zo+5*(za%2)+13*zi-8*zb+2*zyy-1*zR+2*zH+1*zv+2*zw:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 have new:=pick.new
 simp only [Tag.route,Route.point] at old
 simp only [Tag.extra] at new
 have bound:=ubP.Trace75.HAgg.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zv:=zv) (zw:=zw) (zfee:=zfee)
  (h0:=by have a:=cell.data.site; omega)
  (h1:=by have a:=cell.data.site; omega)
  (h2:=by have a:=cell.data.site; omega)
  (h3:=by have a:=cell.data.site; omega)
  (h4:=rfl)
  (h6:=cell.data.leading)
  (h7:=cell.data.middle)
  (h8:=cell.data.factor)
  (h9:=cell.data.wronskian)
  (h10:=cell.data.plane)
  (h11:=cell.data.plane_upper)
  (h12:=cell.data.determinant)
  (h13:=cell.data.companion)
  (h16:=by have a:=cell.data.second_source; omega)
  (h17:=by have a:=cell.data.second_source; omega)
  (h19:=cell.data.second_factor)
  (h20:=cell.data.second_wronskian)
  (h21:=cell.data.polar)
  (h22:=cell.data.polar_lower)
  (h23:=cell.data.quartic)
  (h24:=by have a:=cell.data.fourth; omega)
  (h26:=cell.bs.1)
  (h27:=cell.bs.2)
  (h28:=cell.g0)
  (h30:=cell.node)
  (h32:=cell.s0)
  (h33:=fun h=>cell.boost h.1 h.2)
  (h34:=cell.h0)
  (h35:=cell.hc)
  (h36:=cell.hh)
  (h37:=cell.tp)
  (h38:=cell.ro)
  (h39:=fun h=>cell.one h.1 h.2.1 h.2.2)
  (h40:=cell.sharp)
  (h42:=cell.yr)
  (h43:=cell.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h48:=cf.1)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h51:=cg.1)
  (h52:=cg.2.1)
  (h53:=cg.2.2)
  (h58:=zer.1)
  (h59:=zer.2.1)
  (h60:=zer.2.2.1)
  (h62:=zer.2.2.2.2.1)
  (h63:=zer.2.2.2.2.2)
  (h64:=by have a:=(prior.2 rfl).1; linarith only[a])
  (h66:=pol.1)
  (h67:=pol.2.1)
  (h72:=tr.2.1.1)
  (h73:=tr.2.1.2.1)
  (h74:=tr.2.1.2.2)
  (h75:=new.1.a)
  (h76:=old.2.1)
  (h77:=new.1.c)
  (h78:=new.1.d)
  (h79:=new.1.e)
  (h80:=new.1.f)
  (h81:=old.2.2.2)
  (h83:=new.2.1.x₀)
  (h84:=new.2.1.y₀)
  (h85:=new.2.1.u₁)
  (h86:=new.2.1.g₀)
  (h87:=new.2.2)
  (h89:=by have a:=g.g61; simp only [ue7] at a; linarith only[a])
  (h90:=by have a:=g.g62; simp only [ufS] at a; linarith only[a])
  (h94:=by have a:=g.g71 true; simp only [ufY,if_true] at a; linarith only[a])
 linarith only[bound]
private theorem checkgF76 {flag active deeper top:Bool} {tier:SecTier73}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}

 (cell:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw)
 (prior:Prior Tag.nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nq.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nq.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true false zR zT zPay)
 (g:Grades74 Tag.nq flag active true true false true deeper top tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 (extra1:0≤ufq .nq5_g8_2 zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤4*zk-1*zl-4*zs+1*za+1*zd-1*(za%2)+14*zi-4*zb+1*zP+1*zw:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have new:=pick.new
 simp only [Tag.extra] at new
 have bound:=ubP.Trace75.B76gF.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zw:=zw) (zPay:=zPay)
  (h0:=by have a:=cell.data.site;clear * - a;omega)
  (h1:=by have a:=cell.data.site;clear * - a;omega)
  (h2:=by have a:=cell.data.site;clear * - a;omega)
  (h3:=by have a:=cell.data.site;clear * - a;omega)
  (h4:=rfl)
  (h6:=cell.data.leading)
  (h7:=cell.data.middle)
  (h8:=cell.data.factor)
  (h9:=cell.data.wronskian)
  (h10:=cell.data.plane)
  (h11:=cell.data.plane_upper)
  (h12:=cell.data.determinant)
  (h13:=cell.data.companion)
  (h14:=by have a:=cell.data.source;clear * - a;omega)
  (h15:=by have a:=cell.data.source;clear * - a;omega)
  (h16:=by have a:=cell.data.second_source;clear * - a;omega)
  (h17:=by have a:=cell.data.second_source;clear * - a;omega)
  (h18:=cell.data.denominator)
  (h19:=cell.data.second_factor)
  (h20:=cell.data.second_wronskian)
  (h21:=cell.data.polar)
  (h22:=cell.data.polar_lower)
  (h23:=cell.data.quartic)
  (h24:=by have a:=cell.data.fourth;clear * - a;omega)
  (h25:=by intro t;have q:=cell.data.second_companion t;clear * - q;omega)
  (h27:=cell.bs.2)
  (h28:=cell.g0)
  (h29:=cell.g1)
  (h30:=cell.node)
  (h33:=fun h=>cell.boost h.1 h.2)
  (h34:=cell.h0)
  (h35:=cell.hc)
  (h36:=cell.hh)
  (h37:=cell.tp)
  (h38:=cell.ro)
  (h39:=fun h=>cell.one h.1 h.2.1 h.2.2)
  (h40:=cell.sharp)
  (h41:=cell.sharper)
  (h42:=cell.yr)
  (h43:=cell.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h48:=cf.1)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h51:=cg.1)
  (h53:=cg.2.2)
  (h57:=red2)
  (h58:=non.1)
  (h59:=non.2.1)
  (h63:=by have a:=(prior.1 rfl);clear * - a;omega)
  (h67:=pol.2.2)
  (h73:=tr.2.1.2.2)
  (h75:=(tr.2.2 rfl).2.1)
  (h77:=sdef)
  (h80:=by have a:=j0.1.2.2;clear * - a;omega)
  (h81:=by have a:=j0.2.1.1;clear * - a;omega)
  (h82:=by have a:=j0.2.1.2.1;clear * - a;omega)
  (h84:=by have a:=j0.2.2.1.1;clear * - a;omega)
  (h85:=by have a:=j0.2.2.1.2.1;clear * - a;omega)
  (h86:=by have a:=j0.2.2.1.2.2;clear * - a;omega)
  (h87:=by have a:=j0.2.2.2.1;clear * - a;omega)
  (h89:=by have a:=j0.2.2.2.2.2;clear * - a;omega)
  (h90:=new.2.1)
  (h96:=d0.1.2)
  (h100:=by have a:=g.g60; simp only [grade,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h101:=by have a:=g.g62; simp only [ufS,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h102:=by have a:=g.g63; simp only [ufP,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h104:=by have a:=g.g65; simp only [ufK,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h106:=by have a:=g.g67; simp only [ufH,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h108:=by have a:=extra1; simp only [ufq,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h109:=by have a:=g.g68; simp only [ufQ,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h111:=by have a:=g.g70; simp only [ufL,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
 linarith only[bound]
theorem checkgL75 {flag active top:Bool} {tier:SecTier73}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}

 (cell:Cell Tag.nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nr flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nr.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nr.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nr.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nr=.nq∨Tag.nr=.nr)→uwk true true true zR zT zPay)
 (layer:true=true→if false then (zR-zT)%32=0 ∧ (if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if true then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:true=true→utv tier zg1 zzd zsec)
 (contract:(Tag.nr=.nq∨Tag.nr=.nr)→true=true→uAZC true true true tier zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.nr flag active true true true true false top tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤12*zk+(-18)*zs+4*za+12*zd+(-4)*(za%2)+52*zi+(-12)*zb+8*zyy+4*zP+2*zT+4*zv+1*zPay:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have aux98:=g.g60
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux98
 have aux99:=g.g61
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux99
 have aux100:=g.g62
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux100
 have aux101:=g.g64
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux101
 have aux102:=g.g65
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux102
 have aux103:=g.g66
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux103
 have aux104:=g.g67
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux104
 have aux105:=g.g68
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux105
 have aux106:=g.g70
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux106
 have aux107:=g.g71 false
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux107
 have aux108:=g.g71 true
 simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at aux108
 suffices ans:0≤((((((((((((0+(12*zk))+((-18)*zs))+(4*za))+(12*zd))+((-4)*(za%2)))+(52*zi))+((-12)*zb))+(8*zyy))+(4*zP))+(2*zT))+(4*zv))+(1*zPay)) by omega
 refine ubP.TraceL77.AgL.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zv:=zv) (zPay:=zPay) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·first | exact cell.data.site | (have w0:=cell.data.site; clear * - w0; omega)
 ·rfl
 ·exact fun h=>cell.data.parity37 h.1 h.2
 ·first | exact cell.data.leading | (have w0:=cell.data.leading; clear * - w0; omega)
 ·first | exact cell.data.middle | (have w0:=cell.data.middle; clear * - w0; omega)
 ·first | exact cell.data.factor | (have w0:=cell.data.factor; clear * - w0; omega)
 ·first | exact cell.data.wronskian | (have w0:=cell.data.wronskian; clear * - w0; omega)
 ·first | exact cell.data.plane | (have w0:=cell.data.plane; clear * - w0; omega)
 ·first | exact cell.data.plane_upper | (have w0:=cell.data.plane_upper; clear * - w0; omega)
 ·first | exact cell.data.determinant | (have w0:=cell.data.determinant; clear * - w0; omega)
 ·first | exact cell.data.companion | (have w0:=cell.data.companion; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.source | (have w0:=cell.data.source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.second_source | (have w0:=cell.data.second_source; clear * - w0; omega)
 ·first | exact cell.data.denominator | (have w0:=cell.data.denominator; clear * - w0; omega)
 ·first | exact cell.data.second_factor | (have w0:=cell.data.second_factor; clear * - w0; omega)
 ·first | exact cell.data.second_wronskian | (have w0:=cell.data.second_wronskian; clear * - w0; omega)
 ·first | exact cell.data.polar | (have w0:=cell.data.polar; clear * - w0; omega)
 ·first | exact cell.data.polar_lower | (have w0:=cell.data.polar_lower; clear * - w0; omega)
 ·first | exact cell.data.quartic | (have w0:=cell.data.quartic; clear * - w0; omega)
 ·first | exact cell.data.fourth | (have w0:=cell.data.fourth; clear * - w0; omega)
 ·intro t;have q:=cell.data.second_companion t;clear * - q;omega
 ·first | exact cell.bs.1 | (have w0:=cell.bs.1; clear * - w0; omega)
 ·first | exact cell.bs.2 | (have w0:=cell.bs.2; clear * - w0; omega)
 ·first | exact cell.g0 | (have w0:=cell.g0; clear * - w0; omega)
 ·first | exact cell.g1 | (have w0:=cell.g1; clear * - w0; omega)
 ·first | exact cell.node | (have w0:=cell.node; clear * - w0; omega)
 ·first | exact cell.par | (have w0:=cell.par; clear * - w0; omega)
 ·first | exact cell.s0 | (have w0:=cell.s0; clear * - w0; omega)
 ·exact fun h=>cell.boost h.1 h.2
 ·first | exact cell.h0 | (have w0:=cell.h0; clear * - w0; omega)
 ·first | exact cell.hc | (have w0:=cell.hc; clear * - w0; omega)
 ·first | exact cell.hh | (have w0:=cell.hh; clear * - w0; omega)
 ·first | exact cell.tp | (have w0:=cell.tp; clear * - w0; omega)
 ·first | exact cell.ro | (have w0:=cell.ro; clear * - w0; omega)
 ·exact fun h=>cell.one h.1 h.2.1 h.2.2
 ·first | exact cell.sharp | (have w0:=cell.sharp; clear * - w0; omega)
 ·first | exact cell.sharper | (have w0:=cell.sharper; clear * - w0; omega)
 ·first | exact cell.yr | (have w0:=cell.yr; clear * - w0; omega)
 ·first | exact cell.red | (have w0:=cell.red; clear * - w0; omega)
 ·first | exact cx | (have w0:=cx; clear * - w0; omega)
 ·first | exact cy | (have w0:=cy; clear * - w0; omega)
 ·first | exact cu | (have w0:=cu; clear * - w0; omega)
 ·first | exact cz | (have w0:=cz; clear * - w0; omega)
 ·first | exact cf.1 | (have w0:=cf.1; clear * - w0; omega)
 ·first | exact cf.2.1 | (have w0:=cf.2.1; clear * - w0; omega)
 ·first | exact cf.2.2 | (have w0:=cf.2.2; clear * - w0; omega)
 ·first | exact cg.1 | (have w0:=cg.1; clear * - w0; omega)
 ·first | exact cg.2.1 | (have w0:=cg.2.1; clear * - w0; omega)
 ·first | exact cg.2.2 | (have w0:=cg.2.2; clear * - w0; omega)
 ·intro h;exact small h.1 h.2.1 h.2.2.1 (zh/4) (by omega) (by omega)
 ·first | exact red2 | (have w0:=red2; clear * - w0; omega)
 ·first | exact non.1 | (have w0:=non.1; clear * - w0; omega)
 ·first | exact non.2.1 | (have w0:=non.2.1; clear * - w0; omega)
 ·first | exact non.2.2.2 | (have w0:=non.2.2.2; clear * - w0; omega)
 ·first | exact gd rfl | (have w0:=gd rfl; clear * - w0; omega)
 ·first | exact prior.1 rfl | (have w0:=prior.1 rfl; clear * - w0; omega)
 ·intro h;exact pair h.1 h.2.1 (zo/2) (by omega)
 ·first | exact pol.1 | (have w0:=pol.1; clear * - w0; omega)
 ·first | exact pol.2.2 | (have w0:=pol.2.2; clear * - w0; omega)
 ·first | exact tr.1.1 | (have w0:=tr.1.1; clear * - w0; omega)
 ·first | exact tr.1.2.1 | (have w0:=tr.1.2.1; clear * - w0; omega)
 ·first | exact tr.1.2.2 | (have w0:=tr.1.2.2; clear * - w0; omega)
 ·first | exact tr.2.1.1 | (have w0:=tr.2.1.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.1 | (have w0:=tr.2.1.2.1; clear * - w0; omega)
 ·first | exact tr.2.1.2.2 | (have w0:=tr.2.1.2.2; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).1 | (have w0:=(tr.2.2 rfl).1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.1 | (have w0:=(tr.2.2 rfl).2.1; clear * - w0; omega)
 ·first | exact (tr.2.2 rfl).2.2 | (have w0:=(tr.2.2 rfl).2.2; clear * - w0; omega)
 ·first | exact sdef | (have w0:=sdef; clear * - w0; omega)
 ·first | exact j0.1.1 | (have w0:=j0.1.1; clear * - w0; omega)
 ·first | exact j0.1.2.1 | (have w0:=j0.1.2.1; clear * - w0; omega)
 ·first | exact j0.1.2.2 | (have w0:=j0.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.1.1 | (have w0:=j0.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.1 | (have w0:=j0.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.1.2.2 | (have w0:=j0.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.1.1 | (have w0:=j0.2.2.1.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.1 | (have w0:=j0.2.2.1.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.1.2.2 | (have w0:=j0.2.2.1.2.2; clear * - w0; omega)
 ·first | exact j0.2.2.2.1 | (have w0:=j0.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.1 | (have w0:=j0.2.2.2.2.1; clear * - w0; omega)
 ·first | exact j0.2.2.2.2.2 | (have w0:=j0.2.2.2.2.2; clear * - w0; omega)
 ·first | exact new.2.1 | (have w0:=new.2.1; clear * - w0; omega)
 ·first | exact pick.quo rfl | (have w0:=pick.quo rfl; clear * - w0; omega)
 ·first | exact new.2.2.a | (have w0:=new.2.2.a; clear * - w0; omega)
 ·first | exact new.2.2.b | (have w0:=new.2.2.b; clear * - w0; omega)
 ·clear * - d0 layer more site sb sdef
  cases tier <;> simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  cases tier <;> simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·clear * - d0 layer more site sb sdef
  cases tier <;> simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega
 ·first | exact aux98 | (have w0:=aux98; clear * - w0; omega)
 ·first | exact aux99 | (have w0:=aux99; clear * - w0; omega)
 ·first | exact aux100 | (have w0:=aux100; clear * - w0; omega)
 ·first | exact aux101 | (have w0:=aux101; clear * - w0; omega)
 ·first | exact aux102 | (have w0:=aux102; clear * - w0; omega)
 ·first | exact aux103 | (have w0:=aux103; clear * - w0; omega)
 ·first | exact aux104 | (have w0:=aux104; clear * - w0; omega)
 ·first | exact aux105 | (have w0:=aux105; clear * - w0; omega)
 ·first | exact aux106 | (have w0:=aux106; clear * - w0; omega)
 ·first | exact aux107 | (have w0:=aux107; clear * - w0; omega)
 ·first | exact aux108 | (have w0:=aux108; clear * - w0; omega)
private theorem checkgL76 {flag active top:Bool} {tier:SecTier73}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}

 (cell:Cell Tag.nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nr flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nr.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nr.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nr.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nr=.nq∨Tag.nr=.nr)→uwk true true true zR zT zPay)
 (layer:true=true→if false then (zR-zT)%32=0 ∧ (if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if true then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:true=true→utv tier zg1 zzd zsec)
 (contract:(Tag.nr=.nq∨Tag.nr=.nr)→true=true→uAZC true true true tier zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.nr flag active true true true true false top tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤8*zP+3*zPay-2*zR+6*zT+12*za-34*zb+24*zd+132*zi+30*zk+4*zo-44*zs+12*zv+24*zyy-12*(za%2):=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have ps:=site rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have bound:=ubP.Trace75.Mixed76gL.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zv:=zv) (zPay:=zPay)
  (h0:=by have a:=cell.data.site; clear * - a; omega)
  (h1:=by have a:=cell.data.site; clear * - a; omega)
  (h2:=by have a:=cell.data.site; clear * - a; omega)
  (h3:=by have a:=cell.data.site; clear * - a; omega)
  (h4:=rfl)
  (h6:=cell.data.leading)
  (h7:=cell.data.middle)
  (h8:=cell.data.factor)
  (h9:=cell.data.wronskian)
  (h10:=cell.data.plane)
  (h11:=cell.data.plane_upper)
  (h12:=cell.data.determinant)
  (h13:=cell.data.companion)
  (h14:=by have a:=cell.data.source; clear * - a; omega)
  (h15:=by have a:=cell.data.source; clear * - a; omega)
  (h16:=by have a:=cell.data.second_source; clear * - a; omega)
  (h17:=by have a:=cell.data.second_source; clear * - a; omega)
  (h18:=cell.data.denominator)
  (h19:=cell.data.second_factor)
  (h20:=cell.data.second_wronskian)
  (h21:=cell.data.polar)
  (h22:=cell.data.polar_lower)
  (h23:=cell.data.quartic)
  (h24:=by have a:=cell.data.fourth; clear * - a; omega)
  (h25:=by intro t;have q:=cell.data.second_companion t;clear * - q;omega)
  (h26:=cell.bs.1)
  (h27:=cell.bs.2)
  (h28:=cell.g0)
  (h29:=cell.g1)
  (h30:=cell.node)
  (h32:=cell.s0)
  (h33:=fun h=>cell.boost h.1 h.2)
  (h34:=cell.h0)
  (h35:=cell.hc)
  (h36:=cell.hh)
  (h37:=cell.tp)
  (h38:=cell.ro)
  (h39:=fun h=>cell.one h.1 h.2.1 h.2.2)
  (h40:=cell.sharp)
  (h41:=cell.sharper)
  (h42:=cell.yr)
  (h43:=cell.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h48:=cf.1)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h51:=cg.1)
  (h52:=cg.2.1)
  (h53:=cg.2.2)
  (h57:=red2)
  (h58:=non.1)
  (h59:=non.2.1)
  (h61:=non.2.2.2)
  (h62:=gd rfl)
  (h63:=by have a:=(prior.1 rfl); clear * - a; omega)
  (h65:=pol.1)
  (h66:=pol.2.1)
  (h67:=pol.2.2)
  (h68:=tr.1.1)
  (h69:=tr.1.2.1)
  (h70:=tr.1.2.2)
  (h71:=tr.2.1.1)
  (h72:=tr.2.1.2.1)
  (h73:=tr.2.1.2.2)
  (h74:=(tr.2.2 rfl).1)
  (h75:=(tr.2.2 rfl).2.1)
  (h76:=(tr.2.2 rfl).2.2)
  (h77:=sdef)
  (h78:=by have a:=j0.1.1; clear * - a; omega)
  (h79:=by have a:=j0.1.2.1; clear * - a; omega)
  (h80:=by have a:=j0.1.2.2; clear * - a; omega)
  (h81:=by have a:=j0.2.1.1; clear * - a; omega)
  (h83:=by have a:=j0.2.1.2.2; clear * - a; omega)
  (h84:=by have a:=j0.2.2.1.1; clear * - a; omega)
  (h85:=by have a:=j0.2.2.1.2.1; clear * - a; omega)
  (h86:=by have a:=j0.2.2.1.2.2; clear * - a; omega)
  (h87:=by have a:=j0.2.2.2.1; clear * - a; omega)
  (h88:=by have a:=j0.2.2.2.2.1; clear * - a; omega)
  (h89:=by have a:=j0.2.2.2.2.2; clear * - a; omega)
  (h90:=new.2.1)
  (h91:=pick.quo rfl)
  (h92:=new.2.2.a)
  (h93:=new.2.2.b)
  (h94:=d0.2 rfl rfl)
  (h95:=layer rfl)
  (h96:=more.2)
  (h99:=by have a:=g.g61; simp only [ue7,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h100:=by have a:=g.g62; simp only [ufS,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h102:=by have a:=g.g65; simp only [ufK,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h103:=by have a:=g.g66; simp only [ufb,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h104:=by have a:=g.g67; simp only [ufH,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h105:=by have a:=g.g68; simp only [ufQ,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h106:=by have a:=g.g70; simp only [ufL,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h107:=by have a:=g.g71 false; simp only [ufY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h108:=by have a:=g.g71 true; simp only [ufY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
 linarith only[bound]

private theorem checkExtra76f4 {flag active flat pure fine even deeper top:Bool} {tier:SecTier73} 
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell Tag.lg zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.lg zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.lg flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.lg.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.lg.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.lg.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.lg=.nq∨Tag.lg=.nr)→uwk flat pure fine zR zT zPay)
 (layer:fine=true→if deeper then (zR-zT)%32=0 ∧ (if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if even then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:even=true→utv tier zg1 zzd zsec)
 (contract:(Tag.lg=.nq∨Tag.lg=.nr)→flat=true→uAZC even pure fine tier zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.lg flag active flat pure fine even deeper top tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 (extra0:0≤ufq .logarithm0_0 zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤1*zk-1*zl+5*zi-1*zb+1*zv:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 simp only[Tag.route,Route.point] at old
 have bound:=ubP.Trace75.Extra76f4.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zv:=zv)
  (h0:=by have a:=cell.data.site;clear * - a;omega)
  (h1:=by have a:=cell.data.site;clear * - a;omega)
  (h3:=by have a:=cell.data.site;clear * - a;omega)
  (h4:=rfl)
  (h6:=cell.data.leading)
  (h7:=cell.data.middle)
  (h8:=cell.data.factor)
  (h9:=cell.data.wronskian)
  (h10:=cell.data.plane)
  (h12:=cell.data.determinant)
  (h13:=cell.data.companion)
  (h19:=cell.data.second_factor)
  (h23:=cell.data.quartic)
  (h27:=cell.bs.2)
  (h28:=cell.g0)
  (h30:=cell.node)
  (h33:=fun h=>cell.boost h.1 h.2)
  (h34:=cell.h0)
  (h35:=cell.hc)
  (h38:=cell.ro)
  (h39:=fun h=>cell.one h.1 h.2.1 h.2.2)
  (h43:=cell.red)
  (h44:=cx)
  (h45:=cy)
  (h48:=cf.1)
  (h58:=zer.1)
  (h59:=zer.2.1)
  (h60:=zer.2.2.1)
  (h63:=zer.2.2.2.2.2)
  (h64:=by have a:=(prior.2 rfl).1;clear * - a;omega)
  (h74:=tr.2.1.2.2)
  (h76:=by have a:=old.2.1;clear * - a;omega)
  (h77:=by have a:=old.2.2;clear * - a;omega)
  (h78:=by first | (have a:=g.g60; simp only[grade,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a]) | (have a:=g.g61; simp only[ue7,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a]))
  (h79:=by have a:=extra0; simp only[ufq,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
 linarith only[bound]

private theorem checkExtra76f8 {flag active:Bool} {tier:SecTier73} (lv:utO tier)
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nq.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nq.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true true zR zT zPay)
 (layer:true=true→if true then (zR-zT)%32=0 ∧ (if false then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if true then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:true=true→utv tier zg1 zzd zsec)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→uAZC true true true tier zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.nq flag active true true true true true false tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤3*zk-1*zl-2*zs+1*zd+1*zo+12*zi+3*zP-2*zR+2*zH+2*zT+2*zw:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have new:=pick.new
 simp only[Tag.extra] at new
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have bound:=ubP.Trace75.Extra76f8.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zw:=zw) (zPay:=zPay)
  (h0:=by have a:=cell.data.site;clear * - a;omega)
  (h1:=by have a:=cell.data.site;clear * - a;omega)
  (h2:=by have a:=cell.data.site;clear * - a;omega)
  (h3:=by have a:=cell.data.site;clear * - a;omega)
  (h4:=rfl)
  (h6:=cell.data.leading)
  (h7:=cell.data.middle)
  (h8:=cell.data.factor)
  (h9:=cell.data.wronskian)
  (h10:=cell.data.plane)
  (h11:=cell.data.plane_upper)
  (h12:=cell.data.determinant)
  (h13:=cell.data.companion)
  (h14:=by have a:=cell.data.source;clear * - a;omega)
  (h15:=by have a:=cell.data.source;clear * - a;omega)
  (h16:=by have a:=cell.data.second_source;clear * - a;omega)
  (h17:=by have a:=cell.data.second_source;clear * - a;omega)
  (h18:=cell.data.denominator)
  (h19:=cell.data.second_factor)
  (h20:=cell.data.second_wronskian)
  (h21:=cell.data.polar)
  (h22:=cell.data.polar_lower)
  (h23:=cell.data.quartic)
  (h24:=by have a:=cell.data.fourth;clear * - a;omega)
  (h25:=by intro t;have q:=cell.data.second_companion t;clear * - q;omega)
  (h26:=cell.bs.1)
  (h28:=cell.g0)
  (h29:=cell.g1)
  (h30:=cell.node)
  (h34:=cell.h0)
  (h35:=cell.hc)
  (h36:=cell.hh)
  (h37:=cell.tp)
  (h38:=cell.ro)
  (h40:=cell.sharp)
  (h41:=cell.sharper)
  (h42:=cell.yr)
  (h43:=cell.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h48:=cf.1)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h51:=cg.1)
  (h52:=cg.2.1)
  (h53:=cg.2.2)
  (h57:=red2)
  (h58:=non.1)
  (h59:=non.2.1)
  (h60:=non.2.2.1)
  (h63:=by have a:=(prior.1 rfl);clear * - a;omega)
  (h65:=pol.1)
  (h66:=pol.2.1)
  (h67:=pol.2.2)
  (h68:=tr.1.1)
  (h69:=tr.1.2.1)
  (h70:=tr.1.2.2)
  (h71:=tr.2.1.1)
  (h72:=tr.2.1.2.1)
  (h73:=tr.2.1.2.2)
  (h74:=(tr.2.2 rfl).1)
  (h75:=(tr.2.2 rfl).2.1)
  (h76:=(tr.2.2 rfl).2.2)
  (h77:=sdef)
  (h78:=by have a:=j0.1.1;clear * - a;omega)
  (h79:=by have a:=j0.1.2.1;clear * - a;omega)
  (h80:=by have a:=j0.1.2.2;clear * - a;omega)
  (h82:=by have a:=j0.2.1.2.1;clear * - a;omega)
  (h83:=by have a:=j0.2.1.2.2;clear * - a;omega)
  (h84:=by have a:=j0.2.2.1.1;clear * - a;omega)
  (h86:=by have a:=j0.2.2.1.2.2;clear * - a;omega)
  (h87:=by have a:=j0.2.2.2.1;clear * - a;omega)
  (h88:=by have a:=j0.2.2.2.2.1;clear * - a;omega)
  (h89:=by have a:=j0.2.2.2.2.2;clear * - a;omega)
  (h90:=new.2.1)
  (h92:=new.2.2.x₀)
  (h93:=new.2.2.y₀)
  (h95:=new.2.2.g₀)
  (h96:=by clear * - d0 layer more site sb sdef lv; cases tier <;> simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h98:=by clear * - d0 layer more site sb sdef lv; cases tier <;> simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h100:=by first | (have a:=g.g60; simp only[grade,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a]) | (have a:=g.g61; simp only[ue7,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a]))
  (h101:=by have a:=g.g62; simp only[ufS,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h102:=by have a:=g.g63; simp only[ufP,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h104:=by have a:=g.g65; simp only[ufK,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h106:=by have a:=g.g67; simp only[ufH,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h108:=by have a:=g.g68; simp only[ufQ,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h109:=by have a:=g.g70; simp only[ufL,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h110:=by have a:=g.g71 false; simp only[ufY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
 linarith only[bound]

private theorem checkExtra76f9 {flag active:Bool} 
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nq.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nq.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true true zR zT zPay)
 (layer:true=true→if true then (zR-zT)%32=0 ∧ (if false then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if true then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:true=true→utv .two zg1 zzd zsec)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→uAZC true true true .two zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.nq flag active true true true true true false .two zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 (extra0:0≤ufq .nq2_low_s2_0 zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤1*zk-4*zl+2*za+11*zd-2*zo-2*(za%2)+12*zi+6*zP-1*zR+3*zT+2*zw+24*zsec:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have new:=pick.new
 simp only[Tag.extra] at new
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have bound:=ubP.Trace75.Extra76f9.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zw:=zw) (zPay:=zPay) (zsec:=zsec)
  (h0:=by have a:=cell.data.site;clear * - a;omega)
  (h1:=by have a:=cell.data.site;clear * - a;omega)
  (h2:=by have a:=cell.data.site;clear * - a;omega)
  (h3:=by have a:=cell.data.site;clear * - a;omega)
  (h4:=rfl)
  (h6:=cell.data.leading)
  (h7:=cell.data.middle)
  (h8:=cell.data.factor)
  (h9:=cell.data.wronskian)
  (h10:=cell.data.plane)
  (h11:=cell.data.plane_upper)
  (h12:=cell.data.determinant)
  (h13:=cell.data.companion)
  (h14:=by have a:=cell.data.source;clear * - a;omega)
  (h15:=by have a:=cell.data.source;clear * - a;omega)
  (h18:=cell.data.denominator)
  (h19:=cell.data.second_factor)
  (h20:=cell.data.second_wronskian)
  (h21:=cell.data.polar)
  (h22:=cell.data.polar_lower)
  (h23:=cell.data.quartic)
  (h24:=by have a:=cell.data.fourth;clear * - a;omega)
  (h25:=by intro t;have q:=cell.data.second_companion t;clear * - q;omega)
  (h26:=cell.bs.1)
  (h28:=cell.g0)
  (h29:=cell.g1)
  (h30:=cell.node)
  (h31:=cell.par)
  (h32:=cell.s0)
  (h34:=cell.h0)
  (h35:=cell.hc)
  (h36:=cell.hh)
  (h37:=cell.tp)
  (h38:=cell.ro)
  (h40:=cell.sharp)
  (h41:=cell.sharper)
  (h42:=cell.yr)
  (h43:=cell.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h48:=cf.1)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h51:=cg.1)
  (h52:=cg.2.1)
  (h53:=cg.2.2)
  (h57:=red2)
  (h58:=non.1)
  (h59:=non.2.1)
  (h61:=non.2.2.2)
  (h63:=by have a:=(prior.1 rfl);clear * - a;omega)
  (h65:=pol.1)
  (h66:=pol.2.1)
  (h67:=pol.2.2)
  (h68:=tr.1.1)
  (h69:=tr.1.2.1)
  (h70:=tr.1.2.2)
  (h71:=tr.2.1.1)
  (h72:=tr.2.1.2.1)
  (h73:=tr.2.1.2.2)
  (h74:=(tr.2.2 rfl).1)
  (h75:=(tr.2.2 rfl).2.1)
  (h76:=(tr.2.2 rfl).2.2)
  (h77:=sdef)
  (h78:=by have a:=j0.1.1;clear * - a;omega)
  (h79:=by have a:=j0.1.2.1;clear * - a;omega)
  (h80:=by have a:=j0.1.2.2;clear * - a;omega)
  (h81:=by have a:=j0.2.1.1;clear * - a;omega)
  (h82:=by have a:=j0.2.1.2.1;clear * - a;omega)
  (h83:=by have a:=j0.2.1.2.2;clear * - a;omega)
  (h84:=by have a:=j0.2.2.1.1;clear * - a;omega)
  (h85:=by have a:=j0.2.2.1.2.1;clear * - a;omega)
  (h86:=by have a:=j0.2.2.1.2.2;clear * - a;omega)
  (h87:=by have a:=j0.2.2.2.1;clear * - a;omega)
  (h88:=by have a:=j0.2.2.2.2.1;clear * - a;omega)
  (h89:=by have a:=j0.2.2.2.2.2;clear * - a;omega)
  (h90:=new.2.1)
  (h92:=new.2.2.x₀)
  (h93:=new.2.2.y₀)
  (h94:=new.2.2.u₁)
  (h95:=new.2.2.g₀)
  (h96:=by clear * - d0 layer more site sb sdef; simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h100:=by clear * - d0 layer more site sb sdef; simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h102:=by clear * - d0 layer more site sb sdef; simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h103:=by clear * - d0 layer more site sb sdef; simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h104:=by clear * - d0 layer more site sb sdef; simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h105:=by clear * - d0 layer more site sb sdef; simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h106:=by first | (have a:=g.g60; simp only[grade,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a]) | (have a:=g.g61; simp only[ue7,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a]))
  (h107:=by have a:=g.g62; simp only[ufS,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h108:=by have a:=g.g63; simp only[ufP,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h110:=by have a:=g.g65; simp only[ufK,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h112:=by have a:=g.g67; simp only[ufH,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h113:=by have a:=extra0; simp only[ufq,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h114:=by have a:=g.g68; simp only[ufQ,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h115:=by have a:=g.g70; simp only[ufL,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h116:=by have a:=g.g71 false; simp only[ufY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
 linarith only[bound]

private theorem checkExtra76gA {flag active:Bool} {tier:SecTier73} (lv:utO tier)
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nq.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nq.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true true zR zT zPay)
 (layer:true=true→if true then (zR-zT)%32=0 ∧ (if true then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if true then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:true=true→utv tier zg1 zzd zsec)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→uAZC true true true tier zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.nq flag active true true true true true true tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤3*zk-1*zl-2*zs+1*zd+1*zo+12*zi+3*zP-2*zR+2*zH+2*zT+2*zw:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have new:=pick.new
 simp only[Tag.extra] at new
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have bound:=ubP.Trace75.Extra76f8.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zw:=zw) (zPay:=zPay)
  (h0:=by have a:=cell.data.site;clear * - a;omega)
  (h1:=by have a:=cell.data.site;clear * - a;omega)
  (h2:=by have a:=cell.data.site;clear * - a;omega)
  (h3:=by have a:=cell.data.site;clear * - a;omega)
  (h4:=rfl)
  (h6:=cell.data.leading)
  (h7:=cell.data.middle)
  (h8:=cell.data.factor)
  (h9:=cell.data.wronskian)
  (h10:=cell.data.plane)
  (h11:=cell.data.plane_upper)
  (h12:=cell.data.determinant)
  (h13:=cell.data.companion)
  (h14:=by have a:=cell.data.source;clear * - a;omega)
  (h15:=by have a:=cell.data.source;clear * - a;omega)
  (h16:=by have a:=cell.data.second_source;clear * - a;omega)
  (h17:=by have a:=cell.data.second_source;clear * - a;omega)
  (h18:=cell.data.denominator)
  (h19:=cell.data.second_factor)
  (h20:=cell.data.second_wronskian)
  (h21:=cell.data.polar)
  (h22:=cell.data.polar_lower)
  (h23:=cell.data.quartic)
  (h24:=by have a:=cell.data.fourth;clear * - a;omega)
  (h25:=by intro t;have q:=cell.data.second_companion t;clear * - q;omega)
  (h26:=cell.bs.1)
  (h28:=cell.g0)
  (h29:=cell.g1)
  (h30:=cell.node)
  (h34:=cell.h0)
  (h35:=cell.hc)
  (h36:=cell.hh)
  (h37:=cell.tp)
  (h38:=cell.ro)
  (h40:=cell.sharp)
  (h41:=cell.sharper)
  (h42:=cell.yr)
  (h43:=cell.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h48:=cf.1)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h51:=cg.1)
  (h52:=cg.2.1)
  (h53:=cg.2.2)
  (h57:=red2)
  (h58:=non.1)
  (h59:=non.2.1)
  (h60:=non.2.2.1)
  (h63:=by have a:=(prior.1 rfl);clear * - a;omega)
  (h65:=pol.1)
  (h66:=pol.2.1)
  (h67:=pol.2.2)
  (h68:=tr.1.1)
  (h69:=tr.1.2.1)
  (h70:=tr.1.2.2)
  (h71:=tr.2.1.1)
  (h72:=tr.2.1.2.1)
  (h73:=tr.2.1.2.2)
  (h74:=(tr.2.2 rfl).1)
  (h75:=(tr.2.2 rfl).2.1)
  (h76:=(tr.2.2 rfl).2.2)
  (h77:=sdef)
  (h78:=by have a:=j0.1.1;clear * - a;omega)
  (h79:=by have a:=j0.1.2.1;clear * - a;omega)
  (h80:=by have a:=j0.1.2.2;clear * - a;omega)
  (h82:=by have a:=j0.2.1.2.1;clear * - a;omega)
  (h83:=by have a:=j0.2.1.2.2;clear * - a;omega)
  (h84:=by have a:=j0.2.2.1.1;clear * - a;omega)
  (h86:=by have a:=j0.2.2.1.2.2;clear * - a;omega)
  (h87:=by have a:=j0.2.2.2.1;clear * - a;omega)
  (h88:=by have a:=j0.2.2.2.2.1;clear * - a;omega)
  (h89:=by have a:=j0.2.2.2.2.2;clear * - a;omega)
  (h90:=new.2.1)
  (h92:=new.2.2.x₀)
  (h93:=new.2.2.y₀)
  (h95:=new.2.2.g₀)
  (h96:=by clear * - d0 layer more site sb sdef lv; cases tier <;> simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h98:=by clear * - d0 layer more site sb sdef lv; cases tier <;> simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h100:=by first | (have a:=g.g60; simp only[grade,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a]) | (have a:=g.g61; simp only[ue7,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a]))
  (h101:=by have a:=g.g62; simp only[ufS,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h102:=by have a:=g.g63; simp only[ufP,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h104:=by have a:=g.g65; simp only[ufK,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h106:=by have a:=g.g67; simp only[ufH,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h108:=by have a:=g.g68; simp only[ufQ,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h109:=by have a:=g.g70; simp only[ufL,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h110:=by have a:=g.g71 false; simp only[ufY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
 linarith only[bound]

private theorem checkExtra76gC {flag active top:Bool} {tier:SecTier73} (lv:utO tier)
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nq.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nq.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true true zR zT zPay)
 (layer:true=true→if false then (zR-zT)%32=0 ∧ (if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if true then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:true=true→utv tier zg1 zzd zsec)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→uAZC true true true tier zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.nq flag active true true true true false top tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤-2*zs+1*za+3*zd-1*(za%2)+4*zi+3*zP+2*zH+2*zexc:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have bound:=ubP.Trace75.Extra76gC.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zw:=zw) (zPay:=zPay)
  (h0:=by have a:=cell.data.site;clear * - a;omega)
  (h1:=by have a:=cell.data.site;clear * - a;omega)
  (h2:=by have a:=cell.data.site;clear * - a;omega)
  (h3:=by have a:=cell.data.site;clear * - a;omega)
  (h4:=rfl)
  (h6:=cell.data.leading)
  (h7:=cell.data.middle)
  (h8:=cell.data.factor)
  (h9:=cell.data.wronskian)
  (h10:=cell.data.plane)
  (h11:=cell.data.plane_upper)
  (h12:=cell.data.determinant)
  (h14:=by have a:=cell.data.source;clear * - a;omega)
  (h15:=by have a:=cell.data.source;clear * - a;omega)
  (h16:=by have a:=cell.data.second_source;clear * - a;omega)
  (h17:=by have a:=cell.data.second_source;clear * - a;omega)
  (h18:=cell.data.denominator)
  (h19:=cell.data.second_factor)
  (h20:=cell.data.second_wronskian)
  (h21:=cell.data.polar)
  (h22:=cell.data.polar_lower)
  (h23:=cell.data.quartic)
  (h24:=by have a:=cell.data.fourth;clear * - a;omega)
  (h25:=by intro t;have q:=cell.data.second_companion t;clear * - q;omega)
  (h28:=cell.g0)
  (h29:=cell.g1)
  (h30:=cell.node)
  (h34:=cell.h0)
  (h38:=cell.ro)
  (h40:=cell.sharp)
  (h41:=cell.sharper)
  (h42:=cell.yr)
  (h43:=cell.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h55:=exc0)
  (h56:=fun h=>exc1 h.1 h.2.1 h.2.2.1 h.2.2.2)
  (h57:=red2)
  (h58:=non.1)
  (h59:=non.2.1)
  (h60:=non.2.2.1)
  (h61:=non.2.2.2)
  (h62:=gd rfl)
  (h65:=pol.1)
  (h67:=pol.2.2)
  (h68:=tr.1.1)
  (h69:=tr.1.2.1)
  (h70:=tr.1.2.2)
  (h71:=tr.2.1.1)
  (h72:=tr.2.1.2.1)
  (h73:=tr.2.1.2.2)
  (h74:=(tr.2.2 rfl).1)
  (h76:=(tr.2.2 rfl).2.2)
  (h77:=sdef)
  (h79:=by have a:=j0.1.2.1;clear * - a;omega)
  (h81:=by have a:=j0.2.1.1;clear * - a;omega)
  (h82:=by have a:=j0.2.1.2.1;clear * - a;omega)
  (h88:=by have a:=j0.2.2.2.2.1;clear * - a;omega)
 linarith only[bound]

private theorem checkExtra76gD {flag active top:Bool} 
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell Tag.nq zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nq zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nq flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nq.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nq.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nq.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nq=.nq∨Tag.nq=.nr)→uwk true true true zR zT zPay)
 (layer:true=true→if false then (zR-zT)%32=0 ∧ (if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if true then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:true=true→utv .two zg1 zzd zsec)
 (contract:(Tag.nq=.nq∨Tag.nq=.nr)→true=true→uAZC true true true .two zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.nq flag active true true true true false top .two zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 (extra0:0≤ufq .nq3_s2_1 zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤2*zk-2*zl+6*zi-2*zR+2*zw+3*zsec:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have new:=pick.new
 simp only[Tag.extra] at new
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have bound:=ubP.Trace75.Extra76gD.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zw:=zw) (zPay:=zPay) (zsec:=zsec)
  (h0:=by have a:=cell.data.site;clear * - a;omega)
  (h1:=by have a:=cell.data.site;clear * - a;omega)
  (h2:=by have a:=cell.data.site;clear * - a;omega)
  (h3:=by have a:=cell.data.site;clear * - a;omega)
  (h4:=rfl)
  (h6:=cell.data.leading)
  (h7:=cell.data.middle)
  (h8:=cell.data.factor)
  (h9:=cell.data.wronskian)
  (h10:=cell.data.plane)
  (h11:=cell.data.plane_upper)
  (h12:=cell.data.determinant)
  (h13:=cell.data.companion)
  (h14:=by have a:=cell.data.source;clear * - a;omega)
  (h15:=by have a:=cell.data.source;clear * - a;omega)
  (h18:=cell.data.denominator)
  (h19:=cell.data.second_factor)
  (h20:=cell.data.second_wronskian)
  (h21:=cell.data.polar)
  (h22:=cell.data.polar_lower)
  (h23:=cell.data.quartic)
  (h24:=by have a:=cell.data.fourth;clear * - a;omega)
  (h26:=cell.bs.1)
  (h28:=cell.g0)
  (h29:=cell.g1)
  (h30:=cell.node)
  (h31:=cell.par)
  (h32:=cell.s0)
  (h34:=cell.h0)
  (h35:=cell.hc)
  (h36:=cell.hh)
  (h37:=cell.tp)
  (h38:=cell.ro)
  (h40:=cell.sharp)
  (h42:=cell.yr)
  (h43:=cell.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h48:=cf.1)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h51:=cg.1)
  (h52:=cg.2.1)
  (h53:=cg.2.2)
  (h57:=red2)
  (h65:=pol.1)
  (h66:=pol.2.1)
  (h68:=tr.1.1)
  (h69:=tr.1.2.1)
  (h70:=tr.1.2.2)
  (h75:=(tr.2.2 rfl).2.1)
  (h78:=by have a:=j0.1.1;clear * - a;omega)
  (h80:=by have a:=j0.1.2.2;clear * - a;omega)
  (h88:=by have a:=j0.2.2.2.2.1;clear * - a;omega)
  (h89:=by have a:=j0.2.2.2.2.2;clear * - a;omega)
  (h90:=new.2.1)
  (h92:=new.2.2.x₀)
  (h93:=new.2.2.y₀)
  (h95:=new.2.2.g₀)
  (h96:=by clear * - d0 layer more site sb sdef; simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h98:=by clear * - d0 layer more site sb sdef; simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h100:=by clear * - d0 layer more site sb sdef; simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h102:=by clear * - d0 layer more site sb sdef; simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h108:=by have a:=g.g63; simp only[ufP,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h112:=by have a:=g.g67; simp only[ufH,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h113:=by have a:=extra0; simp only[ufq,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h114:=by have a:=g.g68; simp only[ufQ,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
 linarith only[bound]

private theorem checkExtra76gN {flag active:Bool} 
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell Tag.nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nr flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nr.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nr.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nr.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nr=.nq∨Tag.nr=.nr)→uwk true true true zR zT zPay)
 (layer:true=true→if true then (zR-zT)%32=0 ∧ (if false then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if true then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:true=true→utv .eight zg1 zzd zsec)
 (contract:(Tag.nr=.nq∨Tag.nr=.nr)→true=true→uAZC true true true .eight zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.nr flag active true true true true true false .eight zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤1*zk-2*zs+1*za-1*zd+1*zo-1*(za%2)+4*zi+1*zP:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have bound:=ubP.Trace75.Extra76gN.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zv:=zv) (zPay:=zPay) (zsec:=zsec)
  (h0:=by have a:=cell.data.site;clear * - a;omega)
  (h1:=by have a:=cell.data.site;clear * - a;omega)
  (h2:=by have a:=cell.data.site;clear * - a;omega)
  (h3:=by have a:=cell.data.site;clear * - a;omega)
  (h4:=rfl)
  (h6:=cell.data.leading)
  (h7:=cell.data.middle)
  (h8:=cell.data.factor)
  (h9:=cell.data.wronskian)
  (h10:=cell.data.plane)
  (h11:=cell.data.plane_upper)
  (h12:=cell.data.determinant)
  (h13:=cell.data.companion)
  (h14:=by have a:=cell.data.source;clear * - a;omega)
  (h15:=by have a:=cell.data.source;clear * - a;omega)
  (h16:=by have a:=cell.data.second_source;clear * - a;omega)
  (h17:=by have a:=cell.data.second_source;clear * - a;omega)
  (h18:=cell.data.denominator)
  (h19:=cell.data.second_factor)
  (h20:=cell.data.second_wronskian)
  (h21:=cell.data.polar)
  (h22:=cell.data.polar_lower)
  (h23:=cell.data.quartic)
  (h24:=by have a:=cell.data.fourth;clear * - a;omega)
  (h26:=cell.bs.1)
  (h28:=cell.g0)
  (h29:=cell.g1)
  (h30:=cell.node)
  (h34:=cell.h0)
  (h35:=cell.hc)
  (h37:=cell.tp)
  (h38:=cell.ro)
  (h40:=cell.sharp)
  (h41:=cell.sharper)
  (h42:=cell.yr)
  (h43:=cell.red)
  (h44:=cx)
  (h45:=cy)
  (h49:=cf.2.1)
  (h57:=red2)
  (h59:=non.2.1)
  (h61:=non.2.2.2)
  (h63:=by have a:=(prior.1 rfl);clear * - a;omega)
  (h67:=pol.2.2)
  (h68:=tr.1.1)
  (h72:=tr.2.1.2.1)
  (h75:=(tr.2.2 rfl).2.1)
  (h77:=sdef)
  (h80:=by have a:=j0.1.2.2;clear * - a;omega)
  (h82:=by have a:=j0.2.1.2.1;clear * - a;omega)
  (h83:=by have a:=j0.2.1.2.2;clear * - a;omega)
  (h84:=by have a:=j0.2.2.1.1;clear * - a;omega)
  (h87:=by have a:=j0.2.2.2.1;clear * - a;omega)
  (h88:=by have a:=j0.2.2.2.2.1;clear * - a;omega)
  (h89:=by have a:=j0.2.2.2.2.2;clear * - a;omega)
  (h99:=by clear * - d0 layer more site sb sdef; simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
 linarith only[bound]

private theorem checkExtra76gR {flag active deeper top:Bool} {tier:SecTier73} 
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell Tag.nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nr flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nr.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nr.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nr.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nr=.nq∨Tag.nr=.nr)→uwk true true false zR zT zPay)
 (layer:false=true→if deeper then (zR-zT)%32=0 ∧ (if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if false then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:false=true→utv tier zg1 zzd zsec)
 (contract:(Tag.nr=.nq∨Tag.nr=.nr)→true=true→uAZC false true false tier zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.nr flag active true true false false deeper top tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 (extra0:0≤ufq .nr6_s1_0 zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤-1*zl+2*za+6*zd-2*(za%2)+9*zi+5*zyy+1*zP-1*zR+1*zT+2*zv+9*zsec:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have non:=cell.nz rfl
 have j0:=joint rfl
 have new:=pick.new
 simp only[Tag.extra] at new
 have d0:=deep (by simp)
 have sb:=contract (by simp) rfl
 have bound:=ubP.Trace75.Extra76gR.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zP:=zP) (zphi:=zoPhi2) (zv:=zv) (zPay:=zPay) (zsec:=zsec)
  (h0:=by have a:=cell.data.site;clear * - a;omega)
  (h1:=by have a:=cell.data.site;clear * - a;omega)
  (h2:=by have a:=cell.data.site;clear * - a;omega)
  (h3:=by have a:=cell.data.site;clear * - a;omega)
  (h4:=rfl)
  (h5:=fun h=>cell.data.parity37 h.1 h.2)
  (h6:=cell.data.leading)
  (h7:=cell.data.middle)
  (h8:=cell.data.factor)
  (h9:=cell.data.wronskian)
  (h10:=cell.data.plane)
  (h11:=cell.data.plane_upper)
  (h12:=cell.data.determinant)
  (h13:=cell.data.companion)
  (h14:=by have a:=cell.data.source;clear * - a;omega)
  (h15:=by have a:=cell.data.source;clear * - a;omega)
  (h16:=by have a:=cell.data.second_source;clear * - a;omega)
  (h17:=by have a:=cell.data.second_source;clear * - a;omega)
  (h18:=cell.data.denominator)
  (h19:=cell.data.second_factor)
  (h20:=cell.data.second_wronskian)
  (h21:=cell.data.polar)
  (h22:=cell.data.polar_lower)
  (h23:=cell.data.quartic)
  (h24:=by have a:=cell.data.fourth;clear * - a;omega)
  (h25:=by intro t;have q:=cell.data.second_companion t;clear * - q;omega)
  (h26:=cell.bs.1)
  (h27:=cell.bs.2)
  (h28:=cell.g0)
  (h29:=cell.g1)
  (h30:=cell.node)
  (h31:=cell.par)
  (h32:=cell.s0)
  (h34:=cell.h0)
  (h35:=cell.hc)
  (h36:=cell.hh)
  (h37:=cell.tp)
  (h40:=cell.sharp)
  (h41:=cell.sharper)
  (h42:=cell.yr)
  (h43:=cell.red)
  (h44:=cx)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h48:=cf.1)
  (h49:=cf.2.1)
  (h50:=cf.2.2)
  (h51:=cg.1)
  (h52:=cg.2.1)
  (h53:=cg.2.2)
  (h57:=red2)
  (h58:=non.1)
  (h59:=non.2.1)
  (h60:=non.2.2.1)
  (h61:=non.2.2.2)
  (h62:=gd rfl)
  (h64:=by intro h;exact pair h.1 h.2.1 (zo/2) (by omega))
  (h65:=pol.1)
  (h67:=pol.2.2)
  (h68:=tr.1.1)
  (h69:=tr.1.2.1)
  (h71:=tr.2.1.1)
  (h72:=tr.2.1.2.1)
  (h73:=tr.2.1.2.2)
  (h74:=(tr.2.2 rfl).1)
  (h75:=(tr.2.2 rfl).2.1)
  (h76:=(tr.2.2 rfl).2.2)
  (h77:=sdef)
  (h78:=by have a:=j0.1.1;clear * - a;omega)
  (h79:=by have a:=j0.1.2.1;clear * - a;omega)
  (h80:=by have a:=j0.1.2.2;clear * - a;omega)
  (h81:=by have a:=j0.2.1.1;clear * - a;omega)
  (h82:=by have a:=j0.2.1.2.1;clear * - a;omega)
  (h83:=by have a:=j0.2.1.2.2;clear * - a;omega)
  (h84:=by have a:=j0.2.2.1.1;clear * - a;omega)
  (h85:=by have a:=j0.2.2.1.2.1;clear * - a;omega)
  (h86:=by have a:=j0.2.2.1.2.2;clear * - a;omega)
  (h87:=by have a:=j0.2.2.2.1;clear * - a;omega)
  (h88:=by have a:=j0.2.2.2.2.1;clear * - a;omega)
  (h89:=by have a:=j0.2.2.2.2.2;clear * - a;omega)
  (h91:=pick.quo rfl)
  (h92:=new.2.2.a)
  (h93:=new.2.2.b)
  (h94:=by clear * - d0 layer more site sb sdef; cases tier <;> simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h98:=by clear * - d0 layer more site sb sdef; cases tier <;> simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h99:=by clear * - d0 layer more site sb sdef; cases tier <;> simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h101:=by clear * - d0 layer more site sb sdef; cases tier <;> simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h102:=by clear * - d0 layer more site sb sdef; cases tier <;> simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h103:=by clear * - d0 layer more site sb sdef; cases tier <;> simp only [uwk,u0s,uAZC,upC,utv,utO,if_true,if_false,Bool.true_eq_false,Bool.false_eq_true,true_implies,false_implies] at * <;> omega)
  (h105:=by have a:=g.g60; simp only[grade,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h109:=by have a:=g.g65; simp only[ufK,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h110:=by have a:=g.g66; simp only[ufb,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h111:=by have a:=extra0; simp only[ufq,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h114:=by have a:=g.g70; simp only[ufL,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
 linarith only[bound]

private theorem checkExtra76gT {flag active fine even deeper top:Bool} {tier:SecTier73} 
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell Tag.nr zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.nr zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.nr flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.nr.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.nr.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.nr.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.nr=.nq∨Tag.nr=.nr)→uwk true false fine zR zT zPay)
 (layer:fine=true→if deeper then (zR-zT)%32=0 ∧ (if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if even then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:even=true→utv tier zg1 zzd zsec)
 (contract:(Tag.nr=.nq∨Tag.nr=.nr)→true=true→uAZC even false fine tier zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.nr flag active true false fine even deeper top tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤1*zo+1*zi:=by
 have a:=cell.data.leading
 have y:=cell.data.source
 have h:=cell.data.middle
 have f:=cell.data.factor
 have i:=cell.data.site
 clear * - a y h f i
 omega

private theorem checkExtra76gZ {flag active flat pure fine even deeper top:Bool} {tier:SecTier73} 
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}
 (cell:Cell Tag.pb zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior Tag.pb zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN Tag.pb flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:Tag.pb.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (Tag.pb.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (sdef:zs=max 0 (-zoPhi2))
 (joint:Tag.pb.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(Tag.pb=.nq∨Tag.pb=.nr)→uwk flat pure fine zR zT zPay)
 (layer:fine=true→if deeper then (zR-zT)%32=0 ∧ (if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if even then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:even=true→utv tier zg1 zzd zsec)
 (contract:(Tag.pb=.nq∨Tag.pb=.nr)→flat=true→uAZC even pure fine tier zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 Tag.pb flag active flat pure fine even deeper top tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec)
 (extra0:0≤ufq .product3_0 zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) : 0≤1*zk-1*zd+2*zo+4*zi+1*zyy-2*zT+2*zv:=by
 obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
 have zer:=cell.ze rfl
 have old:=pick.old rfl
 simp only[Tag.route,Route.point] at old
 have bound:=ubP.Trace75.Extra76gZ.cut (ze:=ze) (zi:=zi) (zz:=(za%2)) (za:=za) (zm:=zm) (zh:=zh) (zo:=zo) (zy:=zy) (ztheta:=zth) (zg:=zg) (zk:=zk) (zl:=zl) (zf:=zF) (zzd:=zzd) (zd:=zd) (zQ:=zQ) (zg1:=zg1) (zR:=zR) (zpi:=zpi) (zT:=zT) (zs:=zs) (zb:=zb) (zH:=zH) (zyy:=zyy) (zx:=zX) (zY:=zY) (zU:=zU) (zZ:=zZz) (zexc:=zexc) (zv:=zv)
  (h1:=by have a:=cell.data.site;clear * - a;omega)
  (h3:=by have a:=cell.data.site;clear * - a;omega)
  (h7:=cell.data.middle)
  (h8:=cell.data.factor)
  (h9:=cell.data.wronskian)
  (h10:=cell.data.plane)
  (h12:=cell.data.determinant)
  (h13:=cell.data.companion)
  (h17:=by have a:=cell.data.second_source;clear * - a;omega)
  (h19:=cell.data.second_factor)
  (h22:=cell.data.polar_lower)
  (h26:=cell.bs.1)
  (h28:=cell.g0)
  (h34:=cell.h0)
  (h35:=cell.hc)
  (h36:=cell.hh)
  (h37:=cell.tp)
  (h42:=cell.yr)
  (h45:=cy)
  (h46:=cu)
  (h47:=cz)
  (h52:=cg.2.1)
  (h59:=zer.2.1)
  (h71:=tr.1.2.2)
  (h75:=old)
  (h82:=by have a:=g.g66b; simp only[ufp,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h86:=by have a:=extra0; simp only[ufq,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
  (h87:=by have a:=g.g71 false; simp only[ufY,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at a; linarith only[a])
 linarith only[bound]

theorem uBcB {n:Cut74} {c:Tag} {flag active flat pure fine even deeper top:Bool} {tier:SecTier73}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}

 (gate:Gate74 n c flag active flat pure fine even deeper top tier)
 (cell:Cell c zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior c zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN c flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:c.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (c.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (exc77:zexc=0∨(zexc=1∧ze=1∧zi=0∧zH=0∧0<za))
 (sdef:zs=max 0 (-zoPhi2))
 (joint:c.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (deep:(c=.nq∨c=.nr)→uwk flat pure fine zR zT zPay)
 (layer:fine=true→if deeper then (zR-zT)%32=0 ∧ (if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if even then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:even=true→utv tier zg1 zzd zsec)
 (contract:(c=.nq∨c=.nr)→flat=true→uAZC even pure fine tier zg1 zzd zsec zR zT zoPhi2)
 (g:Grades74 c flag active flat pure fine even deeper top tier zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec) :
  0≤ufq n zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec:=by
 cases gate with
 | @c75gN flag active =>
  exact checkgN75 cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75gS flag active deeper top =>
  exact checkgS75 cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75f1 active flat pure fine even deeper top tier =>
  exact checkf175 cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75gW active flat pure fine even deeper top tier =>
  exact checkgW75 cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75f8 flag active tier lv =>
  exact checkf875 lv cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75gA flag active tier lv =>
  exact checkgA75 lv cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75gB flag active =>
  exact checkgB75 cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75gC flag active top tier lv =>
  exact checkgC75 lv cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75gE flag active deeper top tier =>
  exact checkgE75 cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75gG flag active deeper top =>
  exact checkgG75 cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75gJ flag active fine deeper top tier =>
  exact checkgJ75 cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75gO flag active =>
  exact checkgO75 cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75gP flag active tier =>
  exact checkgP75 cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @c75gQ flag active deeper top tier lv =>
  exact checkgQ75 lv cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
 | @fourth0_0 active flat pure fine even deeper top tier =>
  exact uDNt (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bactive:=active) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 g.g64 g.g66
 | @price77Df1 active flat pure fine even deeper top tier =>
  exact uDNt77 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bactive:=active) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 g.g64 g.g66
 | @fourth2_0 active flat pure fine even deeper top tier =>
  exact uDNu (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bactive:=active) (bflat:=flat) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 g.g63 g.g64 g.g66 g.g67
 | @price77Df3 active flat pure fine even deeper top tier =>
  exact uDNu77 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bactive:=active) (bflat:=flat) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 g.g63 g.g64 g.g66 g.g67
 | @eighth520_0 flag flat pure fine even deeper top tier =>
  exact uDNo (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflat:=flat) (bpure:=pure) (bfine:=fine) (beven:=even) (bdeeper:=deeper) (btop:=top) (tier:=tier) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 g.g60 g.g62 g.g63 g.g65 g.g67 g.g70 (g.g71 true)
 | @price77Dfw7 flag flat pure fine even deeper top tier =>
  have ep77:=uDNp (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflat:=flat) (bpure:=pure) (bfine:=fine) (beven:=even) (bdeeper:=deeper) (btop:=top) (tier:=tier) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 g.g60 g.g68 g.g63 g.g65 g.g67 g.g70 (g.g71 true)
  have st:=cell_st cell
  obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
  have zer:=cell.ze rfl
  have old:=pick.old rfl
  have new:=pick.new
  obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
  have hx:x=zX:=by omega
  have hy:y=zY:=by omega
  have hu:u=zU:=by omega
  have hz:z=zZz:=by omega
  rw[hx,hy,hu,hz] at dt
  simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
  simp only [Tag.extra] at new
  simp only [Tag.route,Route.point] at old
  obtain ⟨_,pres,pe⟩:=(prior.2 rfl).2
  have pe0:=pe (by intro h; cases h)
  rcases old with ⟨_,_,_,or8,og,ox,oy⟩
  exact uBcEW7N77v (zZz:=zZz) (zexc:=zexc) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
   zer.2.2.1
   (by have h:=(pres true).1;simp only [score,Tag.route,if_true] at h;linarith only[h])
   zer.2.2.2.2.1
   (by linarith only[ep77])
   cf
   cx
   cy
   (fun h => cell.data.parity37 h.1 h.2)
   cell.data.leading
   cell.data.middle
   cell.data.factor
   cell.data.wronskian
   cell.data.plane
   cell.data.plane_upper
   cell.data.determinant
   cell.data.companion
   (by have a:=cell.data.source;omega)
   (by have a:=cell.data.source;omega)
   cell.data.denominator
   cell.data.second_factor
   cell.data.second_wronskian
   cell.data.polar
   cell.data.polar_lower
   cell.data.leading_odd
   cell.data.quartic
   (by have a:=cell.data.fourth;omega)
   (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
   cell.g0
   cell.node
   cell.s0
   (fun h => cell.boost h.1 h.2)
   cell.tp
   cell.ro
   (fun h => cell.one h.1 h.2.1 h.2.2)
   cx
   cy
   cu
   cf
   red2
   zer.1
   zer.2.1
   zer.2.2.2.2.1
   zer.2.2.2.2.2
   (by clear * - ox;omega)
   dt.1
   g.g60
   g.g62
   g.g63
   g.g65
   g.g67
   g.g70
   (g.g71 true)
 | @excBound77 flag flat pure fine even deeper top tier =>
  have ep77:=uDNp (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflat:=flat) (bpure:=pure) (bfine:=fine) (beven:=even) (bdeeper:=deeper) (btop:=top) (tier:=tier) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 g.g60 g.g68 g.g63 g.g65 g.g67 g.g70 (g.g71 true)
  have st:=cell_st cell
  obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
  have zer:=cell.ze rfl
  have old:=pick.old rfl
  have new:=pick.new
  obtain ⟨x,y,u,z,cx',cy',cu',cz',dt⟩:=det
  have hx:x=zX:=by omega
  have hy:y=zY:=by omega
  have hu:u=zU:=by omega
  have hz:z=zZz:=by omega
  rw[hx,hy,hu,hz] at dt
  simp only [unC,ujk,if_true,Bool.false_eq_true,if_false] at dt
  simp only [Tag.extra] at new
  simp only [Tag.route,Route.point] at old
  obtain ⟨_,pres,pe⟩:=(prior.2 rfl).2
  have pe0:=pe (by intro h; cases h)
  rcases old with ⟨_,_,_,or8,og,ox,oy⟩
  have feeNew77:=feeCharge77 (zZz:=zZz) (zexc:=zexc) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zth:=zth) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
   zer.2.2.1
   (by have h:=(pres true).1;simp only [score,Tag.route,if_true] at h;linarith only[h])
   zer.2.2.2.2.1
   (by linarith only[ep77])
   cf
   cx
   cy
   (fun h => cell.data.parity37 h.1 h.2)
   cell.data.leading
   cell.data.middle
   cell.data.factor
   cell.data.wronskian
   cell.data.plane
   cell.data.plane_upper
   cell.data.determinant
   cell.data.companion
   (by have a:=cell.data.source;omega)
   (by have a:=cell.data.source;omega)
   cell.data.denominator
   cell.data.second_factor
   cell.data.second_wronskian
   cell.data.polar
   cell.data.polar_lower
   cell.data.leading_odd
   cell.data.quartic
   (by have a:=cell.data.fourth;omega)
   (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
   cell.g0
   cell.node
   cell.s0
   (fun h => cell.boost h.1 h.2)
   cell.tp
   cell.ro
   (fun h => cell.one h.1 h.2.1 h.2.2)
   cx
   cy
   cu
   cf
   red2
   zer.1
   zer.2.1
   zer.2.2.2.2.1
   zer.2.2.2.2.2
   (by clear * - ox;omega)
   dt.1
   g.g60
   g.g62
   g.g63
   g.g65
   g.g67
   g.g70
   (g.g71 true)
   or8 exc77
  simp only[ufq]
  rw[mul_comm 2]
  exact feeNew77
 | @eighth520_1 flag flat pure fine even deeper top tier =>
  exact uDNp (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflat:=flat) (bpure:=pure) (bfine:=fine) (beven:=even) (bdeeper:=deeper) (btop:=top) (tier:=tier) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 g.g60 g.g68 g.g63 g.g65 g.g67 g.g70 (g.g71 true)
 | @eighth520Parity flag flat pure fine even deeper top tier =>
  have paid0:=uDNo (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflat:=flat) (bpure:=pure) (bfine:=fine) (beven:=even) (bdeeper:=deeper) (btop:=top) (tier:=tier) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 g.g60 g.g62 g.g63 g.g65 g.g67 g.g70 (g.g71 true)
  have paid1:=uDNp (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflat:=flat) (bpure:=pure) (bfine:=fine) (beven:=even) (bdeeper:=deeper) (btop:=top) (tier:=tier) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 g.g60 g.g68 g.g63 g.g65 g.g67 g.g70 (g.g71 true)
  have rows:=eighthParityAt76 zk zl zs za zd zo zi zb zR zH zF cell.data.second_factor cell.par cell.data.second_source cell.bs cell.h0 cell.hc
    (by linarith only[paid0]) (by linarith only[paid1])
  simp only[ufq]
  linarith only[rows]
 | @eighth521_0 flat pure fine even deeper top tier =>
  exact uDNq (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflat:=flat) (bpure:=pure) (bfine:=fine) (beven:=even) (bdeeper:=deeper) (btop:=top) (tier:=tier) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 g.g68 g.g63 g.g64 g.g65 g.g67b g.g67 (g.g71 true)
 | @price77Dfx flat pure fine even deeper top tier =>
  exact uDNq77 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflat:=flat) (bpure:=pure) (bfine:=fine) (beven:=even) (bdeeper:=deeper) (btop:=top) (tier:=tier) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 g.g68 g.g63 g.g64 g.g65 g.g67b g.g67 (g.g71 true)
 | @eighth522_0 flat pure fine even deeper top tier =>
  exact uDNr (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflat:=flat) (bpure:=pure) (bfine:=fine) (beven:=even) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 g.g60 g.g64 g.g65 g.g70
 | @price77Dfy flat pure fine even deeper top tier =>
  exact uDNr77 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflat:=flat) (bpure:=pure) (bfine:=fine) (beven:=even) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 g.g60 g.g64 g.g65 g.g70
 | @b76gF flag active deeper top tier lv =>
  have d:(zg1%8=0∧zzd%8=0):=by
   have p:=site rfl
   clear * - p lv
   cases tier <;> simp only [utv,utO,uzm] at * <;> omega
  obtain ⟨sg,sz⟩:=d
  have extra1:=uDN6 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 sg sz ((deep (Or.inl rfl)).2 rfl rfl)
  have q:=checkgF76 cell prior small pair gd red2 tr exc0 exc1 sdef joint pol deep g extra1
  simp only[ufq]
  linarith only[q]
 | @b76gH flag active deeper top =>
  have extra1:=uDOA (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl rfl) g.g60
  have q:=checkgF76 cell prior small pair gd red2 tr exc0 exc1 sdef joint pol deep g extra1
  simp only[ufq]
  linarith only[q]
 | @price77L flag active top tier =>
  have prevL:=checkgL75 cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
  have root75:(zR-zT)%16=0:=(deep (Or.inr rfl)).2 rfl rfl
  have root:(zR-zT)%8=0:=by clear * - root75;omega
  have sg:zg1%2=0:=more.2
  have debt:zR-zT-(zR-zT)%32≤zPay:=layer rfl
  have pair75:ze=1→zi=0→zF=0→zm≤za∨2*zm≤zh:=by
   intro h1 h2 h3
   exact pair h1 h2 zd (by have e:=cell.data.second_factor;clear * - e h3;omega)
  have gd:=gd rfl
  have joint:=joint rfl
  have h1:=cell.data.leading
  have h2:=cell.data.middle
  have h3:=cell.data.source
  have h4:=cell.data.factor
  have h5:=cell.bs
  have h6:=cell.data.second_factor
  have h7:=cell.data.second_source
  have oji:0≤zo+zi:=by clear * - h1 h2 h3 h4 h5;omega
  have dji:0≤zd+zi:=by clear * - oji h5 h6 h7;omega
  have g60:=g.g60
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at g60
  have g62:=g.g62
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at g62
  have g64:=g.g64
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at g64
  have g65:=g.g65
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at g65
  have g66:=g.g66
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at g66
  have g67:=g.g67
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at g67
  have g68:=g.g68
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at g68
  have g70:=g.g70
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at g70
  have hi75:=g.g71 true
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at hi75
  have low75:=g.g71 false
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at low75
  have st:=cell_st cell
  obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
  have non:=cell.nz rfl
  have new:=pick.new
  simp only [Tag.extra] at new
  have choice:zzd+zR=zg1+zT ∨ zs=max 0 (-min (zzd+zR) (zg1+zT)):=by
   have tr0:=joint.1
   unfold Tri at tr0
   clear * - tr0 sdef
   omega
  exact uBceL77v (zP:=zP) (zPay:=zPay) (zl:=zl) (zoPhi2:=zoPhi2) (zexc:=zexc) (zF:=zF) (zH:=zH) (zQ:=zQ) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zm:=zm) (zo:=zo) (zpi:=zpi) (zs:=zs) (zsec:=zg1) (zth:=zth) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
   exc0
   gd
   cy
   root75
   sg
   debt
   non.1
   red2
   (by have b:=(prior.1 rfl);clear * - b;omega)
   (by have b:=g68;clear * - b;omega)
   (by have b:=g70;clear * - b;omega)
   joint.2.2.2
   tr.1
   tr.2.1
   cell.ke
   non.2.2.1
   new.2.1
   new.2.2.b
   cf
   cg
   joint.1
   joint.2.2.1
   sdef
   cell.data.factor
   cell.data.second_factor
   cell.data.second_wronskian
   cell.data.companion
   cx
   cell.g0
   (by have p:=cell.data.source;clear * - p;omega)
   (by have p:=cell.data.second_source;clear * - p;omega)
   cell.red
   cell.tp
   cell.ro
   cell.data.polar
   (by have b:=low75;clear * - b;omega)
   (by have b:=hi75;clear * - b;omega)
   pol.2.2
   non.2.2.2
   oji
   dji
   (by have b:=prevL;clear * - b;omega)
   exc1
   (by have b:=g60;clear * - b;omega)
   cell.s0
   cu
   pair75
   cell.data.parity37
   cell.par
   non.2.1
   cell.data.wronskian
   cell.boost
   cell.one
   cell.data.leading
   cell.data.middle
   cell.data.factor
   cell.data.wronskian
   cell.data.plane
   cell.data.plane_upper
   cell.data.determinant
   (by have a:=cell.data.source;omega)
   (by have a:=cell.data.second_source;omega)
   cell.data.denominator
   cell.data.second_factor
   cell.data.second_wronskian
   cell.data.quartic
   (by have a:=cell.data.fourth;omega)
   (by intro a;have e:=cell.data.second_companion a;rcases e with ⟨u,v⟩;rw [neg_add,neg_add] at u;exact ⟨u,v⟩)
   cell.g1
   cell.node
   cell.sharp
   cell.sharper
   cell.yr
   cx
   cu
   cz
   cf
   cg
   (by clear * - root;omega)
   new.2.2.a
   (pick.quo rfl)
   (by omega)
 | @price77Z flag active flat pure fine even deeper top tier =>
  have pe76extra0:=uDOI cell
  have rot76:=cell.red
  have dji:0≤zd+zi:=by have e:=cell.data.second_factor;have a:=cell.data.leading;have m:=cell.data.middle;have f:=cell.data.factor;have y:=cell.data.source;have b:=cell.data.second_source;have bs:=cell.bs;clear * - bs e a m f y b;omega
  have pe76first:=g.g60
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at pe76first
  have pe76bonus64:=g.g64
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at pe76bonus64
  have pe76bonus66b:=g.g66b
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at pe76bonus66b
  have pe76bonus68:=g.g68
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at pe76bonus68
  have pe76low:=g.g71 false
  simp only [ufq,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,ufS,ue7,grade,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at pe76low
  have st:=cell_st cell
  obtain ⟨zX,zY,zU,zZz,cx,cy,cu,cz,cf,cg,pick⟩:=cell.raw.atPlace
  have zer:=cell.ze rfl
  have old:=pick.old rfl
  have new:=pick.new
  change zU%2=0∧(zZz=1→zX≤1) at new
  exact uBchZ77v (zs:=zs) (zexc:=zexc) (zF:=zF) (zH:=zH) (zR:=zR) (zT:=zT) (zU:=zU) (zX:=zX) (zY:=zY) (zZz:=zZz) (za:=za) (zb:=zb) (zd:=zd) (ze:=ze) (zg:=zg) (zg1:=zg1) (zh:=zh) (zi:=zi) (zk:=zk) (zl:=zl) (zm:=zm) (zo:=zo) (zpi:=zpi) (zth:=zth) (zv:=zv) (zy:=zy) (zyy:=zyy) (zzd:=zzd) st
   cell.ke
   cell.yr
   (by have b:=pe76bonus64;clear * - b;omega)
   (by have b:=pe76bonus66b;clear * - b;omega)
   (by have b:=pe76bonus68;clear * - b;omega)
   (by have b:=pe76extra0;clear * - b;omega)
   (by have b:=pe76low;clear * - b;omega)
   rot76
   cell.tp
   tr.1
   zer.2.1
   cell.data.second_factor
   dji
   cell.data.leading
   zer.2.2.1
   (by have b:=pe76first;clear * - b;omega)
   (by have b:=(prior.2 rfl).1;clear * - b;omega)
   cell.data.middle
   cell.data.factor
   cell.data.wronskian
   cell.data.plane
   cell.data.plane_upper
   cell.data.determinant
   cell.data.companion
   (by have a:=cell.data.source;omega)
   (by have a:=cell.data.source;omega)
   cell.data.denominator
   cell.data.second_factor
   cell.data.quartic
   (by have a:=cell.data.fourth;omega)
   cell.g0
   cell.node
   (fun h => cell.boost h.1 h.2)
   cell.ro
   cx
   cy
   cu
   cz
   cf
   cg
   zer.2.1
   zer.2.2.2.2.2
   old
   new.1
   new.2
 | @b76gL flag active top tier =>
  have q:=checkgL76 cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
  simp only[ufq]
  linarith only[q]
 | @extra76f4 flag active flat pure fine even deeper top tier =>
  have extra0:=uDNv cell
  have q:=checkExtra76f4 cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g extra0
  simp only[ufq]
  linarith only[q]
 | @extra76f8 flag active tier lv =>
  have q:=checkExtra76f8 lv cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
  simp only[ufq]
  linarith only[q]
 | @extra76f9 flag active =>
  have extra0:=uDNy (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (layer rfl).1 (site rfl).1 (site rfl).2.1 (layer rfl).2 (site rfl).2.2 (contract (Or.inl rfl) rfl)
  have q:=checkExtra76f9 cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g extra0
  simp only[ufq]
  linarith only[q]
 | @extra76gA flag active tier lv =>
  have q:=checkExtra76gA lv cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
  simp only[ufq]
  linarith only[q]
 | @extra76gC flag active top tier lv =>
  have q:=checkExtra76gC lv cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
  simp only[ufq]
  linarith only[q]
 | @extra76gD flag active top =>
  have extra0:=uDN2 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).1 (site rfl).2.1 (layer rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl)
  have q:=checkExtra76gD cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g extra0
  simp only[ufq]
  linarith only[q]
 | @extra76gN flag active =>
  have q:=checkExtra76gN cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
  simp only[ufq]
  linarith only[q]
 | @extra76gR flag active deeper top tier =>
  have extra0:=uDOF (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inr rfl)).1.2 (by omega) (by omega) ((deep (Or.inr rfl)).2 rfl rfl) more.2 (contract (Or.inr rfl) rfl)
  have q:=checkExtra76gR cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g extra0
  simp only[ufq]
  linarith only[q]
 | @extra76gT flag active fine even deeper top tier =>
  have q:=checkExtra76gT cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g
  simp only[ufq]
  linarith only[q]
 | @extra76gZ flag active flat pure fine even deeper top tier =>
  have extra0:=uDOI cell
  have q:=checkExtra76gZ cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g extra0
  simp only[ufq]
  linarith only[q]
 | @rootHa76 active flat pure fine even deeper top tier =>
  have q:=rootHaAt76 cell prior ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ pol g
  simp only[ufq]
  linarith only[q]
 | @root410_0 active flat pure fine even deeper top tier =>
  exact uDOJ (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bactive:=active) (bflat:=flat) (bpure:=pure) (bfine:=fine) (beven:=even) (bdeeper:=deeper) (btop:=top) (tier:=tier) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 (g.g71 false) (g.g71 true)
 | @price77Dgg active flat pure fine even deeper top tier =>
  exact uDOJ77 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bactive:=active) (bflat:=flat) (bpure:=pure) (bfine:=fine) (beven:=even) (bdeeper:=deeper) (btop:=top) (tier:=tier) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 (g.g71 false) (g.g71 true)
 | @root411_0 active flat pure fine even deeper top tier =>
  exact uDOK (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1
 | @price77Dfz flag active flat pure fine even deeper top tier =>
  exact uDOK77E (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1
 | @price77Dgh active flat pure fine even deeper top tier =>
  exact uDOK77 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1
 | @even1_0 flag active flat pure fine even deeper top tier =>
  exact uDNs (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflag:=flag) (bflat:=flat) (bpure:=pure) (bfine:=fine) (beven:=even) cell prior det small pair red2 ⟨tr.1,tr.2.1,fun h=>False.elim h⟩ exc0 exc1 g.g60 g.g62 g.g67 g.g69
 | @product0_0 active flat pure fine even deeper top tier =>
  exact uDOH (active:=active) cell det
 | @product3_0 flag active flat pure fine even deeper top tier =>
  exact uDOI cell
 | @logarithm0_0 flag active flat pure fine even deeper top tier =>
  exact uDNv cell
 | @nq2_low_s2_0 flag active =>
  exact uDNy (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (layer rfl).1 (site rfl).1 (site rfl).2.1 (layer rfl).2 (site rfl).2.2 (contract (Or.inl rfl) rfl)
 | @nq2_low_g4_0 flag active tier lv =>
  have d:(zg1%4=0∧zzd%4=0):=by
   have p:=site rfl
   clear * - p lv
   cases tier <;> simp only [utv,utO,uzm] at * <;> omega
  obtain ⟨sg,sz⟩:=d
  exact uDNx (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflag:=flag) (bactive:=active) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (layer rfl).1 sg sz (layer rfl).2 g.g60 g.g62 g.g68 g.g63 g.g65 g.g67 g.g70
 | @nq2_tpl_s2_0 flag active =>
  exact uDN0 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (layer rfl).2 (site rfl).1 (site rfl).2.1  (site rfl).2.2 (contract (Or.inl rfl) rfl)
 | @nq2_tpl_g4_0 flag active tier lv =>
  have d:(zg1%4=0∧zzd%4=0):=by
   have p:=site rfl
   clear * - p lv
   cases tier <;> simp only [utv,utO,uzm] at * <;> omega
  obtain ⟨sg,sz⟩:=d
  exact uDNz (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflag:=flag) (bactive:=active) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (layer rfl).2 sg sz  g.g60 g.g62 g.g68 g.g63 g.g65 g.g67 g.g70
 | @nq3_s2_1 flag active top =>
  exact uDN2 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).1 (site rfl).2.1 (layer rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl)
 | @price77DgD flag active top =>
  exact uDN277 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).1 (site rfl).2.1 (layer rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl)
 | @nq3_g4_1 flag active top tier lv =>
  have d:(zg1%4=0∧zzd%4=0):=by
   have p:=site rfl
   clear * - p lv
   cases tier <;> simp only [utv,utO,uzm] at * <;> omega
  obtain ⟨sg,sz⟩:=d
  exact uDN1 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflag:=flag) (bactive:=active) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol ((deep (Or.inl rfl)).2 rfl rfl) sg sz (layer rfl) g.g60 g.g62 g.g68 g.g63 g.g65 g.g67 g.g70
 | @price77DgC flag active top tier lv =>
  have d:(zg1%4=0∧zzd%4=0):=by
   have p:=site rfl
   clear * - p lv
   cases tier <;> simp only [utv,utO,uzm] at * <;> omega
  obtain ⟨sg,sz⟩:=d
  exact uDN177 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflag:=flag) (bactive:=active) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol ((deep (Or.inl rfl)).2 rfl rfl) sg sz (layer rfl) g.g60 g.g62 g.g68 g.g63 g.g65 g.g67 g.g70
 | @nq4_1 flag active deeper top tier =>
  exact uDN3 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 (by omega) (by omega) ((deep (Or.inl rfl)).2 rfl rfl) more.2 (contract (Or.inl rfl) rfl)
 | @price77DgE flag active deeper top tier =>
  exact uDN377 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 (by omega) (by omega) ((deep (Or.inl rfl)).2 rfl rfl) more.2 (contract (Or.inl rfl) rfl)
 | @nq4_2 flag active deeper top tier =>
  exact uDN4 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 (by omega) (by omega) ((deep (Or.inl rfl)).2 rfl rfl) more.2 (contract (Or.inl rfl) rfl)
 | @nq5_s2_1 flag active deeper top =>
  exact uDN7 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflag:=flag) (bactive:=active) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl) g.g60 g.g62 g.g68 g.g63 g.g65 g.g67 g.g69 g.g70
 | @nq5_s2_3 flag active deeper top =>
  exact uDN8 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflag:=flag) (bactive:=active) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl) g.g60 g.g62 g.g68 g.g63 g.g64 g.g66 g.g67 g.g70
 | @nq5_s4_1 flag active deeper top =>
  exact uDN9 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl rfl)
 | @price77DgH flag active deeper top =>
  exact uDN977 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl rfl)
 | @nq5_s4_2 flag active deeper top =>
  exact uDOA (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inl rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inl rfl) rfl rfl) g.g60
 | @extra76F flag active deeper top tier lv =>
  have d:(zg1%8=0∧zzd%8=0):=by
   have p:=site rfl
   clear * - p lv
   cases tier <;> simp only [utv,utO,uzm] at * <;> omega
  obtain ⟨sg,sz⟩:=d
  exact uDN5v (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 sg sz ((deep (Or.inl rfl)).2 rfl rfl)
 | @nq5_g8_1 flag active deeper top tier lv =>
  have d:(zg1%8=0∧zzd%8=0):=by
   have p:=site rfl
   clear * - p lv
   cases tier <;> simp only [utv,utO,uzm] at * <;> omega
  obtain ⟨sg,sz⟩:=d
  exact uDN5 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 sg sz ((deep (Or.inl rfl)).2 rfl rfl)
 | @nq5_g8_2 flag active deeper top tier lv =>
  have d:(zg1%8=0∧zzd%8=0):=by
   have p:=site rfl
   clear * - p lv
   cases tier <;> simp only [utv,utO,uzm] at * <;> omega
  obtain ⟨sg,sz⟩:=d
  exact uDN6 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.2 sg sz ((deep (Or.inl rfl)).2 rfl rfl)
 | @price77Df6 flag active pure fine even deeper top tier =>
  exact uDOC77F (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (by omega) (deep (Or.inl rfl)).1
 | @nq6_s1_0 flag active fine deeper top tier =>
  exact uDOC (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.1 (by omega) (by omega) (deep (Or.inl rfl)).1.2 more.2 (contract (Or.inl rfl) rfl)
 | @price77DgJ flag active fine deeper top tier =>
  exact uDOC77 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.1 (by omega) (by omega) (deep (Or.inl rfl)).1.2 more.2 (contract (Or.inl rfl) rfl)
 | @nq6_g2_1 flag active fine deeper top tier =>
  have d:(zg1%2=0∧zzd%2=0):=by
   have p:=site rfl
   clear * - p
   cases tier <;> simp only [utv,utO,uzm] at * <;> omega
  obtain ⟨sg,sz⟩:=d
  exact uDOB (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inl rfl)).1.1 sg sz (deep (Or.inl rfl)).1.2
 | @nr3_1 flag active =>
  exact uDOD (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflag:=flag) (bactive:=active) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (layer rfl).1 (site rfl).1 (site rfl).2.1 (layer rfl).2 (site rfl).2.2 (contract (Or.inr rfl) rfl rfl rfl) g.g60 g.g61 g.g68 g.g64 g.g65 g.g66 g.g67 g.g70
 | @price77DgM flag active tier =>
  have bz:zzd%2=0:=by have p:(zg1-zzd)%2=0∧zg1%2=0:=more;clear * - p;omega
  exact uDOF77M (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (layer rfl).1 more.2 bz (layer rfl).2
 | @price77DgT flag active fine even deeper top tier =>
  exact uDOF77T (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inr rfl)).1.1 (deep (Or.inr rfl)).1.2
 | @price77DgP1 flag active tier =>
  have bz:zzd%2=0:=by have p:(zg1-zzd)%2=0∧zg1%2=0:=more;clear * - p;omega
  exact uDOF77P1 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (layer rfl).2 more.2 bz
    (by have q:=uDOF77M (zfee:=zfee) (zPay:=zR-zT) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (layer rfl).1 more.2 bz (by omega);clear * - q;omega)
    (by have q:=checkgP75 cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g;clear * - q;omega)
    (by have q:=g.g60;simp only [grade,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at q;clear * - q;omega)
 | @price77DgP13 flag active tier =>
  have bz:zzd%2=0:=by have p:(zg1-zzd)%2=0∧zg1%2=0:=more;clear * - p;omega
  exact uDOF77P13 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (layer rfl).2 more.2 bz
    (by have q:=checkgP75 cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g;clear * - q;omega)
 | @price77DgP14 flag active tier =>
  have bz:zzd%2=0:=by have p:(zg1-zzd)%2=0∧zg1%2=0:=more;clear * - p;omega
  exact uDOF77P14 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (layer rfl).2 more.2 bz
    (by have q:=uDOF77M (zfee:=zfee) (zPay:=zR-zT) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (layer rfl).1 more.2 bz (by omega);clear * - q;omega)
    (by have q:=checkgP75 cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g;clear * - q;omega)
 | @price77DgP17 flag active tier =>
  have bz:zzd%2=0:=by have p:(zg1-zzd)%2=0∧zg1%2=0:=more;clear * - p;omega
  exact uDOF77P17 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (layer rfl).2 more.2 bz
    (by have q:=uDOF77M (zfee:=zfee) (zPay:=zR-zT) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (layer rfl).1 more.2 bz (by omega);clear * - q;omega)
    (by have q:=checkgP75 cell prior det small pair gd red2 tr exc0 exc1 sdef joint pol deep layer more site contract g;clear * - q;omega)
    (by have q:=g.g60;simp only [grade,if_true,if_false,true_implies,Bool.false_eq_true,Bool.true_eq_false] at q;clear * - q;omega)
 | @nr6_s1_0 flag active deeper top tier =>
  exact uDOF (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inr rfl)).1.2 (by omega) (by omega) ((deep (Or.inr rfl)).2 rfl rfl) more.2 (contract (Or.inr rfl) rfl)
 | @price77DgR flag active deeper top tier =>
  exact uDOF77 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inr rfl)).1.2 (by omega) (by omega) ((deep (Or.inr rfl)).2 rfl rfl) more.2 (contract (Or.inr rfl) rfl)
 | @nr6_s2_0 flag active deeper top =>
  exact uDOG (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflag:=flag) (bactive:=active) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inr rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inr rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inr rfl) rfl) g.g60 g.g68 g.g65 g.g67 g.g70
 | @price77DgS flag active deeper top =>
  exact uDOG77 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) (bflag:=flag) (bactive:=active) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inr rfl)).1.2 (site rfl).1 (site rfl).2.1 ((deep (Or.inr rfl)).2 rfl rfl) (site rfl).2.2 (contract (Or.inr rfl) rfl) g.g60 g.g68 g.g65 g.g67 g.g70
 | @nr6_g4_0 flag active deeper top tier lv =>
  have d:(zg1%4=0∧zzd%4=0):=by
   have p:=site rfl
   clear * - p lv
   cases tier <;> simp only [utv,utO,uzm] at * <;> omega
  obtain ⟨sg,sz⟩:=d
  exact uDOE (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inr rfl)).1.2 sg sz ((deep (Or.inr rfl)).2 rfl rfl)
 | @price77DgQ flag active deeper top tier lv =>
  have d:(zg1%4=0∧zzd%4=0):=by
   have p:=site rfl
   clear * - p lv
   cases tier <;> simp only [utv,utO,uzm] at * <;> omega
  obtain ⟨sg,sz⟩:=d
  exact uDOE77 (zfee:=zfee) (zPay:=zPay) (zexc:=zexc) (zsec:=zsec) cell prior small pair (gd rfl) red2 ⟨tr.1,tr.2.1,fun _=>tr.2.2 rfl⟩ exc0 exc1 sdef (joint rfl) pol (deep (Or.inr rfl)).1.2 sg sz ((deep (Or.inr rfl)).2 rfl rfl)
theorem bill74 {n:Cut74} {c:Tag} {flag active flat pure fine even deeper top:Bool} {tier:SecTier73}
 {zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw zfee zPay zexc zsec zoPhi2:ℤ}

 (gate:Gate74 n c flag active flat pure fine even deeper top tier)
 (cell:Cell c zo zg za zh zy zm zk zQ zl zR zT zth zg1 zF zd zs zpi zzd zi ze zb zH zyy zP zv zw) (prior:Prior c zk zl zs za zd zo zi zb zyy zP zR zH zT zv)
 (det:ulN c flag active (zk+4*zH) zo zl za zg zyy zR zT zv zw zfee)
 (small:ze=1→zi=0→za=1→∀ j:ℤ,zh=4*j→2*j<zm→zm≤1)
 (pair:ze=1→zi=0→∀ j:ℤ,zo=2*j→zm≤za∨2*zm≤zh)
 (gd:c.zero=false→zd+2*min zg zg1≤zP)
 (red2:zg1=0∨zzd=0) (tr:ulQ ze zy zF zg zg1 zyy zzd zP zd (c.zero=false))
 (exc0:0≤zexc) (exc1:ze=1→zi=0→zH=0→0<za→1≤zexc)
 (exc77:zexc=0∨(zexc=1∧ze=1∧zi=0∧zH=0∧0<za))
 (sdef:zs=max 0 (-zoPhi2))
 (joint:c.zero=false→uoL zo zl zg zg1 zyy zzd zR zT zP zd zoPhi2)
 (pol:uoO za ze zi zm zo zd zg1 zyy zzd)
 (root:u2s c flat zR zT zPay)
 (deep:(c=.nq∨c=.nr)→uwk flat pure fine zR zT zPay)
 (layer:fine=true→if deeper then (zR-zT)%32=0 ∧ (if top then (zR-zT)%64=0 else zR-zT-(zR-zT)%64≤zPay) else zR-zT-(zR-zT)%32≤zPay)
 (more:if even then (zg1-zzd)%2=0 ∧ zg1%2=0 else zg1-(zg1-zzd)%2≤zsec ∧ zg1-zg1%2≤zsec)
 (site:even=true→utv tier zg1 zzd zsec)
 (contract:(c=.nq∨c=.nr)→flat=true→uAZC even pure fine tier zg1 zzd zsec zR zT zoPhi2)
 : 0≤ufq n zk zl zs za zd zo (za%2) zi zb zyy zP zR zH zT zv zw zfee zPay zexc zsec:=by
 refine uBcB gate cell prior det small pair gd red2 tr exc0 exc1 exc77 sdef joint pol deep layer more site contract ?_
 exact ⟨
  charge cell prior,
  uAD4 cell prior,
  uASV cell prior,
  uArS cell prior det,
  uArT cell prior det exc0 exc1,
  uz8 cell prior det exc0 exc1,
  uASW cell prior det small exc0 exc1,
  uArU cell prior det small exc0 exc1,
  uArW cell prior det small exc0 exc1,
  uArV cell prior det small gd root exc0 exc1,
  uArX cell prior det small gd ⟨root,fun e=>(deep (Or.inl e)).1⟩ exc0 exc1,
  uArY cell prior det small gd ⟨root,deep⟩ exc0 exc1 ⟨red2,more⟩,
  uArZ cell prior det small gd ⟨root,deep⟩ exc0 exc1 ⟨red2,more⟩,
  fun alt=>uAra cell prior det small gd ⟨root,deep⟩ pair exc0 exc1 ⟨red2,more⟩ layer site⟩
theorem uCHX {even pure fine:Bool} {tier:SecTier73} {R T g z pay cost:G}
 (rn:R≠0) (tn:T≠0) (nz:z*R+g*T≠0)
 (ch:uAnx even tier g z cost)
 (deep:∀ x:L,uwk true pure fine (ord x R) (ord x T) (ord x pay)) (x:L):
 uAZC even pure fine tier (ord x g) (ord x z) (ord x cost) (ord x R) (ord x T) (ord x (z*R+g*T)):=by
 cases even
 ·apply ch R T rn tn nz _ x
  intro y
  have h:(ord y R-ord y T)%4=0:=(deep y).1.1
  omega
 cases tier
 ·exact ch R T rn tn nz (fun y=>(deep y).1.1) x
 ·intro pp
  subst pure
  exact ch R T rn tn nz (fun y=>(deep y).1.2) x
 ·intro pp ff
  subst pure fine
  exact ch R T rn tn nz (fun y=>(deep y).2 rfl rfl) x
 ·exact True.intro
set_option maxHeartbeats 12000000 in
theorem uBgM {D:ubN} {s:ubh D}
    {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
    (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
    (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
     (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<529290)
    (cap: ∀ i,D.k i≤3)
    (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
     D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    {c:Tag} {v w:G} (j:Pass A r c v w):
    let k:=spatialDegree (udG p q r)-4*(D.n3:ℤ)
    let l:= -spatialDegree (ud5 s q r)
    let pole:ℤ:=A.secondPhiPoleDegree B
    let i:ℤ:=(D.n0+D.n1:ℕ)
    let a:ℤ:=(D.gj 2).natDegree
    let d:=spatialDegree B.next
    let o:=spatialDegree A.layer.next
    let b:ℤ:=D.n1
    let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
    let y:ℤ:=A.layer.den.natDegree
    ∃ flag active:Bool,0≤ufP c flag k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) ∧
    0≤ufT c flag active k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) (ucu.nativeExceptional D:ℤ) ∧
    0≤ufK c flag active k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) (ucu.nativeExceptional D:ℤ) ∧
    0≤ufb c flag active k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) (ucu.nativeExceptional D:ℤ) ∧
    0≤ufp c flag active k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) (ucu.nativeExceptional D:ℤ) ∧
    0≤ufh c flag active k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) (ucu.nativeExceptional D:ℤ) ∧
    ∃ flat pure fine even:Bool,
    0≤ufH c flag flat k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) ((NativeAlphaData.bound4 D s-2097152-4*spatialDegree T)/4) ∧
    0≤ufQ c flag flat pure k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) ((NativeAlphaData.bound4 D s-2097152-4*spatialDegree T)/4) ∧
    0≤ufi c flag flat pure fine even k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) ((NativeAlphaData.bound4 D s-2097152-4*spatialDegree T)/4) (ucu.nativeExceptional D:ℤ) (2*(max B.num.natDegree B.den.natDegree:ℤ)) ∧
    0≤ufL c flag flat pure fine even k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) ((NativeAlphaData.bound4 D s-2097152-4*spatialDegree T)/4) (ucu.nativeExceptional D:ℤ) (2*(max B.num.natDegree B.den.natDegree:ℤ)) ∧
    ∃ (deeper top:Bool) (tier:SecTier73), (∀ alt, 0≤ufY c flag active flat pure fine even alt deeper top tier k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) ((NativeAlphaData.bound4 D s-2097152-4*spatialDegree T)/4) (ucu.nativeExceptional D:ℤ) (2*(max B.num.natDegree B.den.natDegree:ℤ))) ∧
    ∀ n,Gate74 n c flag active flat pure fine even deeper top tier→0≤ufq n k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) ((NativeAlphaData.bound4 D s-2097152-4*spatialDegree T)/4) (ucu.nativeExceptional D:ℤ) ((max B.num.natDegree B.den.natDegree:ℤ)+B.den.natDegree):=by
  obtain ⟨flag,active,extra,_,limit,info⟩:=j.bonus
  obtain ⟨flat,pure,fine,deeper,top,charge,_,bound67,at67,layer73⟩:=uDIH A j Rn Tn norm
  obtain ⟨even,tier,cost2,_,lim2,charge2,at2⟩:=uDKa A B (A.uln B bn width).1
  refine ⟨flag,active,?_⟩
  let k:=udG p q r
  let u:=ud5 s q r
  let a:=planeMap (D.gj 2)
  let Φ:=ext (A.secondPhi B)
  let pΦ:=(ratModel Φ).denom.roots.toFinset
  let S₁:=ulK (ext k)∪ulK (ext u)
  let S₂:=ulK (ext B.next)∪(ulK (ext A.P)∪ulK (ext a))
  let lead:=((D.gj 2).map jK).roots.toFinset
  let S₃:=(pΦ∪uil D)∪((ui8 D∪lead)∪ulK (ext A.layer.next))
  let den:=planeMap A.layer.den
  let S₄:=ulK (ext den)∪(ulK v∪((ulK (ext R)∪ulK (ext T))∪(ulK w∪(ulK extra∪(ulK charge∪ulK cost2)))))
  let set:=(S₁∪S₂)∪(S₃∪S₄)
  have ck:ulK (ext k)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cu:ulK (ext u)⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cf:ulK (ext B.next)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have cp:ulK (ext A.P)⊆set:=Finset.subset_union_left.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have ca:ulK (ext a)⊆set:=Finset.subset_union_right.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have c₃:S₃⊆set:=Finset.subset_union_left.trans Finset.subset_union_right; have c₄:S₄⊆set:=Finset.subset_union_right.trans Finset.subset_union_right; have cd:ulK (ext den)⊆set:=Finset.subset_union_left.trans c₄; have cv:ulK v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₄)
  have crt:ulK (ext R)∪ulK (ext T)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
  have cwe:ulK w∪(ulK extra∪(ulK charge∪ulK cost2))⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
  have cw:ulK w⊆set:=Finset.subset_union_left.trans cwe
  have ce:ulK extra⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans cwe)
  have cc69:ulK charge∪ulK cost2⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans cwe)
  have cc67:ulK charge⊆set:=Finset.subset_union_left.trans cc69
  have cc2:ulK cost2⊆set:=Finset.subset_union_right.trans cc69
  have dc2:(∑ x∈set,ord x cost2)=spatialDegree cost2:=
   ujp cost2 set (Finset.subset_union_left.trans cc2) (Finset.subset_union_right.trans cc2)
  have dc67:(∑ x∈set,ord x charge)=spatialDegree charge:=
   ujp charge set (Finset.subset_union_left.trans cc67) (Finset.subset_union_right.trans cc67)
  have cr:ulK (ext R)⊆set:=Finset.subset_union_left.trans crt; have tsT:=u3H T Tn set (Finset.subset_union_right.trans crt); have rs:=u3H R Rn set cr; have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans c₃)
  have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans c₃); have co:ui8 D∪lead⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₃); have cl:ulK (ext A.layer.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans c₃); have ks:=u3H k (ukF s p q r p2 q2 r2) set ck
  have us:=u3H u (ukT s p0 q r q2 r2) set cu; have fs:=u3H B.next B.next_ne set cf; have ts:=uxK Φ set ct; have three:=uo9 D cap set cc
  have slots:=umP D set; have asum:=u3H a (nz63 _ D.ucc) set ca
  have asum':(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
   dsimp only[a] at asum
   rw[spatialDegree_algebraMap] at asum
   exact asum
  let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
  let odd (x:L):=ord x (ext a)%2
  have osum:(∑ x∈set,odd x)=z:=by
   have h:=unq jK (D.gj 2) D.ucc set
    (Finset.subset_union_right.trans co)
   unfold z
   rw[h,Nat.cast_sum]
   apply Finset.sum_congr rfl
   intro x _
   dsimp only[odd,a]
   rw[ucj];omega
  let b:=uem D
  have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co); have ls:=u3H A.layer.next A.layer.next_ne _ cl
  let pole (x:L):=((-ord x Φ).toNat:ℤ)
  have zs:(∑ x∈set,pole x)=((A.secondPhiPoleDegree B):ℤ):=by
   dsimp only[pole]
   rw[← Nat.cast_sum,ts]
   rfl
  have pn (x:L):pole x=max 0 (-ord x Φ):=by dsimp only[pole];omega
  let val (x:L):=ord x (ext k)-4*udQ D x
  have vs:(∑ x∈set,val x)=spatialDegree k-4*(D.n3:ℤ):=by
   dsimp only[val]
   rw[Finset.sum_sub_distrib,← Finset.mul_sum,ks,three]
  have ds:(∑ x∈set,ord x (ext den))=(A.layer.den.natDegree:ℤ):=by
   have h:=u3H den (nz63 _ A.layer.den_ne) set cd
   dsimp only[den] at h
   rwa [spatialDegree_algebraMap] at h
  have dv:(∑ x∈set,ord x v)=spatialDegree v:=
   ujp v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
  have dw:(∑ x∈set,ord x w)=spatialDegree w:=
   ujp w set (Finset.subset_union_left.trans cw) (Finset.subset_union_right.trans cw)
  have de:(∑ x∈set,ord x extra)=spatialDegree extra:=
   ujp extra set (Finset.subset_union_left.trans ce) (Finset.subset_union_right.trans ce)
  have ps:(∑ x∈set,ord x (ext A.P))=spatialDegree A.P:=by
   by_cases h:A.P=0
   ·rw[ujp _ _ (Finset.subset_union_left.trans cp) (Finset.subset_union_right.trans cp),
      h,map_zero]
    simp[spatialDegree]
   exact u3H A.P h set cp
  constructor
  ·have row (x:L) (_:x∈set):
     0≤ufP c flag (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
      (ord x (ext A.layer.next)) (odd x) (ucY D x) (b x) (ord x (ext den))
      (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra):=by
    obtain ⟨e,m,π₀,rw₀⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
    rw[pn]
    refine uArS (active:=active) rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_
    dsimp only[val]
    rw[sub_add_cancel]
    exact info x
   have cost:=Finset.sum_nonneg row; have form:=uCMQ c flag set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
      (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (ucY D) b
      (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
      (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra)
   rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de] at cost
   exact uCMP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit
  constructor
  ·have row (x:L) (_:x∈set):
     0≤ufT c flag active (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
      (ord x (ext A.layer.next)) (odd x) (ucY D x) (b x) (ord x (ext den))
      (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (fee64 D x):=by
    obtain ⟨e,m,π₀,me,_,_,rw₀⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
    rw[pn]
    refine uArT rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ (by unfold fee64;split <;> decide) ?_
    ·dsimp only[val]
     rw[sub_add_cancel]
     exact info x
    ·intro he hi hv ha
     exact uyb cap (me.trans he) hi hv ha
   have cost:=Finset.sum_nonneg row; have form:=uCMS c flag active set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
      (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (ucY D) b
      (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
      (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fee64 D)
   rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de] at cost
   exact uCMR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (u16 D set)
  constructor
  ·have row (x:L) (_:x∈set):
     0≤ufK c flag active (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
      (ord x (ext A.layer.next)) (odd x) (ucY D x) (b x) (ord x (ext den))
      (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (fee64 D x):=by
    obtain ⟨e,m,π₀,me,_,_,rw₀⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
    rw[pn]
    refine uz8 rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ (by unfold fee64;split <;> decide) ?_
    ·dsimp only[val]
     rw[sub_add_cancel]
     exact info x
    ·intro he hi hv ha
     exact uyb cap (me.trans he) hi hv ha
   have cost:=Finset.sum_nonneg row; have form:=uCMU c flag active set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
      (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (ucY D) b
      (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
      (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fee64 D)
   rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de] at cost
   exact uCMT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (u16 D set)
  constructor
  ·have row (x:L) (_:x∈set):
     0≤ufb c flag active (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
      (ord x (ext A.layer.next)) (odd x) (ucY D x) (b x) (ord x (ext den))
      (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (fee64 D x):=by
    obtain ⟨e,m,π₀,me,local66,_,rw₀⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
    rw[pn]
    refine uASW rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ local66 (by unfold fee64;split <;> decide) ?_
    ·dsimp only[val]
     rw[sub_add_cancel]
     exact info x
    ·intro he hi hv ha
     exact uyb cap (me.trans he) hi hv ha
   have cost:=Finset.sum_nonneg row; have form:=uCMW c flag active set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
      (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (ucY D) b
      (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
      (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fee64 D)
   rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de] at cost
   exact uCMV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (u16 D set)
  constructor
  ·have row (x:L) (_:x∈set):
     0≤ufp c flag active (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
      (ord x (ext A.layer.next)) (odd x) (ucY D x) (b x) (ord x (ext den))
      (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (fee64 D x):=by
    obtain ⟨e,m,π₀,me,local66,_,rw₀⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
    rw[pn]
    refine uArU rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ local66 (by unfold fee64;split <;> decide) ?_
    ·dsimp only[val]
     rw[sub_add_cancel]
     exact info x
    ·intro he hi hv ha
     exact uyb cap (me.trans he) hi hv ha
   have cost:=Finset.sum_nonneg row; have form:=uCMY c flag active set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
      (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (ucY D) b
      (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
      (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fee64 D)
   rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de] at cost
   exact uCMX _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (u16 D set)
  constructor
  ·have row (x:L) (_:x∈set):
     0≤ufh c flag active (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
      (ord x (ext A.layer.next)) (odd x) (ucY D x) (b x) (ord x (ext den))
      (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (fee64 D x):=by
    obtain ⟨e,m,π₀,me,local66,_,rw₀⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
    rw[pn]
    refine uArW rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ local66 (by unfold fee64;split <;> decide) ?_
    ·dsimp only[val]
     rw[sub_add_cancel]
     exact info x
    ·intro he hi hv ha
     exact uyb cap (me.trans he) hi hv ha
   have cost:=Finset.sum_nonneg row; have form:=uCMc c flag active set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
      (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (ucY D) b
      (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
      (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fee64 D)
   rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de] at cost
   exact uCMb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (u16 D set)
  ·refine ⟨flat,pure,fine,even,?_⟩
   constructor
   ·have row (x:L) (_:x∈set):
      0≤ufH c flag flat (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
       (ord x (ext A.layer.next)) (odd x) (ucY D x) (b x) (ord x (ext den))
       (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (ord x charge):=by
     obtain ⟨e,m,π₀,me,local66,_,rw₀⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
     rw[pn]
     refine uArV (active:=active) rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ local66 ?_ (at67 x).1 (show 0≤fee64 D x by unfold fee64;split <;> decide) ?_
     ·dsimp only[val]
      rw[sub_add_cancel]
      exact info x
     ·intro no
      have pn67:A.P≠0:=fun eq=>Bool.false_ne_true (no.symm.trans (j.same.mpr eq))
      exact uAAM A B x pn67
     ·intro he hi hv ha
      exact uyb cap (me.trans he) hi hv ha
    have cost:=Finset.sum_nonneg row; have form:=uCMa c flag flat set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
       (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (ucY D) b
       (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
       (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fun x=>ord x charge)
    rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de,dc67] at cost
    exact uCMZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (by clear * - bound67;omega)
   ·constructor
    ·have row (x:L) (_:x∈set):
       0≤ufQ c flag flat pure (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
        (ord x (ext A.layer.next)) (odd x) (ucY D x) (b x) (ord x (ext den))
        (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (ord x charge):=by
      obtain ⟨e,m,π₀,me,local66,_,rw₀⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
      rw[pn]
      refine uArX (active:=active) rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ local66 ?_ ⟨(at67 x).1,fun e=>((at67 x).2 (Or.inl e)).1⟩ (show 0≤fee64 D x by unfold fee64;split <;> decide) ?_
      ·dsimp only[val]
       rw[sub_add_cancel]
       exact info x
      ·intro no
       have pn67:A.P≠0:=fun eq=>Bool.false_ne_true (no.symm.trans (j.same.mpr eq))
       exact uAAM A B x pn67
      ·intro he hi hv ha
       exact uyb cap (me.trans he) hi hv ha
     have cost:=Finset.sum_nonneg row; have form:=uCMe c flag flat pure set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
        (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (ucY D) b
        (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
        (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fun x=>ord x charge)
     rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de,dc67] at cost
     exact uCMd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (by clear * - bound67;omega)
    ·constructor
     ·have row (x:L) (_:x∈set):
        0≤ufi c flag flat pure fine even (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
         (ord x (ext A.layer.next)) (odd x) (ucY D x) (b x) (ord x (ext den))
         (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (ord x charge) (fee64 D x) (ord x cost2):=by
       obtain ⟨e,m,π₀,me,local66,_,rw₀⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
       rw[pn]
       refine uArY (active:=active) rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ local66 ?_ (at67 x) (show 0≤fee64 D x by unfold fee64;split <;> decide) ?_ (at2 x).1
       ·dsimp only[val]
        rw[sub_add_cancel]
        exact info x
       ·intro no
        have pn67:A.P≠0:=fun eq=>Bool.false_ne_true (no.symm.trans (j.same.mpr eq))
        exact uAAM A B x pn67
       ·intro he hi hv ha
        exact uyb cap (me.trans he) hi hv ha
      have cost:=Finset.sum_nonneg row; have form:=uCMg c flag flat pure fine even set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
         (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (ucY D) b
         (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
         (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fun x=>ord x charge) (fee64 D) (fun x=>ord x cost2)
      rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de,dc67,dc2] at cost
      exact uCMf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (by clear * - bound67;omega) (u16 D set) (by clear * - lim2;omega)
     ·constructor
      ·have row (x:L) (_:x∈set):
         0≤ufL c flag flat pure fine even (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
          (ord x (ext A.layer.next)) (odd x) (ucY D x) (b x) (ord x (ext den))
          (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (ord x charge) (fee64 D x) (ord x cost2):=by
        obtain ⟨e,m,π₀,me,local66,_,rw₀⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
        rw[pn]
        refine uArZ (active:=active) rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ local66 ?_ (at67 x) (show 0≤fee64 D x by unfold fee64;split <;> decide) ?_ (at2 x).1
        ·dsimp only[val]
         rw[sub_add_cancel]
         exact info x
        ·intro no
         have pn67:A.P≠0:=fun eq=>Bool.false_ne_true (no.symm.trans (j.same.mpr eq))
         exact uAAM A B x pn67
        ·intro he hi hv ha
         exact uyb cap (me.trans he) hi hv ha
       have cost:=Finset.sum_nonneg row; have form:=uCMi c flag flat pure fine even set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
          (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (ucY D) b
          (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
          (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fun x=>ord x charge) (fee64 D) (fun x=>ord x cost2)
       rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de,dc67,dc2] at cost
       exact uCMh _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (by clear * - bound67;omega) (u16 D set) (by clear * - lim2;omega)
      ·refine ⟨deeper,top,tier,?_,?_⟩
       ·intro alt
        have row (x:L) (_:x∈set):
          0≤ufY c flag active flat pure fine even alt deeper top tier (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
           (ord x (ext A.layer.next)) (odd x) (ucY D x) (b x) (ord x (ext den))
           (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (ord x charge) (fee64 D x) (ord x cost2):=by
         obtain ⟨e,m,π₀,me,local66,hard72,rw₀⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
         rw[pn]
         refine uAra (active:=active) rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ local66 ?_ (at67 x) hard72 (show 0≤fee64 D x by unfold fee64;split <;> decide) ?_ (at2 x).1 (fun he=>layer73 he x) (at2 x).2
         ·dsimp only[val]
          rw[sub_add_cancel]
          exact info x
         ·intro no
          have pn67:A.P≠0:=fun eq=>Bool.false_ne_true (no.symm.trans (j.same.mpr eq))
          exact uAAM A B x pn67
         ·intro he hi hv ha
          exact uyb cap (me.trans he) hi hv ha
        have cost:=Finset.sum_nonneg row; have form:=uCMk c flag active flat pure fine even alt deeper top tier set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
           (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (ucY D) b
           (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
           (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fun x=>ord x charge) (fee64 D) (fun x=>ord x cost2)
        rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de,dc67,dc2] at cost
        exact uCMj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (by clear * - bound67;omega) (u16 D set) (by clear * - lim2;omega)

       ·intro n gate
        have row (x:L) (_:x∈set):
          0≤ufq n (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
           (ord x (ext A.layer.next)) (odd x) (ucY D x) (b x) (ord x (ext den))
           (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (ord x charge) (fee64 D x) (ord x cost2):=by
         obtain ⟨e,m,π₀,me,local66,hard72,pol74,tr74,joint74,rw₀⟩:=site74 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm
          (A.uln B bn width).1 (A.uABu bn width).1 cap primitive x j
         have non (t:c.zero=false):A.P≠0:=fun eq=>Bool.false_ne_true (t.symm.trans (j.same.mpr eq))
         rw[pn]
         refine bill74 gate rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ local66 hard72
           (fun no=>uAAM A B x (non no)) (at2 x).1.1 ⟨tr74.1,tr74.2.1,fun no=>tr74.2.2 (non no)⟩
           (show 0≤fee64 D x by unfold fee64;split <;> decide) ?_ (reverseFee77 (D:=D) me) rfl (fun no=>joint74 (non no))
           pol74 (at67 x).1 (at67 x).2 (fun he=>layer73 he x) (at2 x).1.2 (at2 x).2 ?_
         ·dsimp only[val]
          rw[sub_add_cancel]
          exact info x
         ·intro he hi hv ha
          exact uyb cap (me.trans he) hi hv ha
         ·intro tg flat0
          have eq74:ext (A.secondPhi B)=ext (planeMap B.den)*ext R+ext (planeMap (A.secondG B))*ext T:=by
           simp only[NativeAlphaData.secondPhi,map_add,map_mul]
          have nz74:=(_root_.map_ne_zero ext).mpr Φn
          rw[eq74] at nz74
          dsimp only[Φ]
          rw[eq74]
          exact uCHX (pay:=charge) ((_root_.map_ne_zero ext).mpr Rn) ((_root_.map_ne_zero ext).mpr Tn)
            nz74 charge2 (fun y=>by have h:=(at67 y).2 tg;rw[flat0] at h;exact h) x
        have cost:=Finset.sum_nonneg row; have form:=uCMm n set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
           (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (ucY D) b
           (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
           (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fun x=>ord x charge) (fee64 D) (fun x=>ord x cost2)
        rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de,dc67,dc2] at cost
        exact uCMl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (by clear * - bound67;omega) (exactFee77 D set (Finset.subset_union_right.trans co)) lim2

end

end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionGather63
end ProofsCompanionGather63
