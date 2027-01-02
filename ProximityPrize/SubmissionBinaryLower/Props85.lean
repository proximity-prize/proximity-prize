import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ue5
abbrev bZA(m0 f b a c d e g h:ℤ):Prop:=(((((((((2*m0)+f)+(2*b))+a)-((2*c)+d))-(2*(a+(32*e))))>=((((((2*m0)+f)+b)+g)-((2*c)+d))-(a+(32*e))))\/(((((((2*m0)+f)+(2*b))+a)-((2*c)+d))-(2*(a+(32*e))))>=((((m0+b)-h)-((2*c)+d))-(2*(a+(32*e))))))/\((((((((2*m0)+f)+b)+g)-((2*c)+d))-(a+(32*e)))>=((((((2*m0)+f)+(2*b))+a)-((2*c)+d))-(2*(a+(32*e)))))\/(((((((2*m0)+f)+b)+g)-((2*c)+d))-(a+(32*e)))>=((((m0+b)-h)-((2*c)+d))-(2*(a+(32*e))))))/\((((((m0+b)-h)-((2*c)+d))-(2*(a+(32*e))))>=((((((2*m0)+f)+(2*b))+a)-((2*c)+d))-(2*(a+(32*e)))))\/(((((m0+b)-h)-((2*c)+d))-(2*(a+(32*e))))>=((((((2*m0)+f)+b)+g)-((2*c)+d))-(a+(32*e))))))
abbrev bZB(m0 b a c d e f g:ℤ):Prop:=(((((((-((2*m0)+b))-((2*a)+b))+(2*(8*c)))-(2*d))>=((((2*e)+((2*f)-a))-a)-(2*d)))\/(((((-((2*m0)+b))-((2*a)+b))+(2*(8*c)))-(2*d))>=(2*((e+(8*c))+(8*g)))))/\((((((2*e)+((2*f)-a))-a)-(2*d))>=((((-((2*m0)+b))-((2*a)+b))+(2*(8*c)))-(2*d)))\/(((((2*e)+((2*f)-a))-a)-(2*d))>=(2*((e+(8*c))+(8*g)))))/\(((2*((e+(8*c))+(8*g)))>=((((-((2*m0)+b))-((2*a)+b))+(2*(8*c)))-(2*d)))\/((2*((e+(8*c))+(8*g)))>=((((2*e)+((2*f)-a))-a)-(2*d)))))
abbrev Ha(m0 c a b d e:ℤ):Prop:=0<=m0+c-a-b\/0<=-b\/0<=(d+2*a-b+e+c-a)-2\/0<=0-(d+2*a-b+e+c-a)
abbrev bZD(m0 e b h c f a g j k d:ℤ):Prop:=(((((((-((2*m0)+e))-((2*b)+e))+(2*((((8*(0:ℤ))+(16*h))-(8*c))+(8*c))))-(2*((f-a)+a)))>=((((2*(g+(32*j)))+((2*k)-b))-b)-(2*((f-a)+a))))\/(((((-((2*m0)+e))-((2*b)+e))+(2*((((8*(0:ℤ))+(16*h))-(8*c))+(8*c))))-(2*((f-a)+a)))>=(2*((g+(8*c))+(8*d)))))/\((((((2*(g+(32*j)))+((2*k)-b))-b)-(2*((f-a)+a)))>=((((-((2*m0)+e))-((2*b)+e))+(2*((((8*(0:ℤ))+(16*h))-(8*c))+(8*c))))-(2*((f-a)+a))))\/(((((2*(g+(32*j)))+((2*k)-b))-b)-(2*((f-a)+a)))>=(2*((g+(8*c))+(8*d)))))/\(((2*((g+(8*c))+(8*d)))>=((((-((2*m0)+e))-((2*b)+e))+(2*((((8*(0:ℤ))+(16*h))-(8*c))+(8*c))))-(2*((f-a)+a))))\/((2*((g+(8*c))+(8*d)))>=((((2*(g+(32*j)))+((2*k)-b))-b)-(2*((f-a)+a))))))
abbrev bZE(m0 e b h c f a g j k d:ℤ):Prop:=(((((((-((2*m0)+e))-((2*b)+e))+(2*((((8*(1:ℤ))+(16*h))-(8*c))+(8*c))))-(2*((f-a)+a)))>=((((2*(g+(32*j)))+((2*k)-b))-b)-(2*((f-a)+a))))\/(((((-((2*m0)+e))-((2*b)+e))+(2*((((8*(1:ℤ))+(16*h))-(8*c))+(8*c))))-(2*((f-a)+a)))>=(2*((g+(8*c))+(8*d)))))/\((((((2*(g+(32*j)))+((2*k)-b))-b)-(2*((f-a)+a)))>=((((-((2*m0)+e))-((2*b)+e))+(2*((((8*(1:ℤ))+(16*h))-(8*c))+(8*c))))-(2*((f-a)+a))))\/(((((2*(g+(32*j)))+((2*k)-b))-b)-(2*((f-a)+a)))>=(2*((g+(8*c))+(8*d)))))/\(((2*((g+(8*c))+(8*d)))>=((((-((2*m0)+e))-((2*b)+e))+(2*((((8*(1:ℤ))+(16*h))-(8*c))+(8*c))))-(2*((f-a)+a))))\/((2*((g+(8*c))+(8*d)))>=((((2*(g+(32*j)))+((2*k)-b))-b)-(2*((f-a)+a))))))
abbrev bZF(m0 a b c d e f g:ℤ):Prop:=((((((m0+(2*(0:ℤ)))-((2*a)+b))-(2*(c+(32*d))))>=((((e+f)-g)-((2*a)+b))-(2*(c+(32*d)))))\/((((m0+(2*(0:ℤ)))-((2*a)+b))-(2*(c+(32*d))))>=0))/\((((((e+f)-g)-((2*a)+b))-(2*(c+(32*d))))>=(((m0+(2*(0:ℤ)))-((2*a)+b))-(2*(c+(32*d)))))\/(((((e+f)-g)-((2*a)+b))-(2*(c+(32*d))))>=0))/\(((((m0+(2*(0:ℤ)))-((2*a)+b))-(2*(c+(32*d))))<=0)\/(((((e+f)-g)-((2*a)+b))-(2*(c+(32*d))))<=0)))
abbrev AU(m0 a b c d:ℤ):Prop:=0<=-m0\/0<=-m0-a-b\/0<=-m0-c-d
abbrev oS(m0:ℤ):Prop:=0<=-m0\/0<=-1+m0
abbrev bZI(m0 a b c d:ℤ):Prop:=((((2*((8*m0)+(a+(32*b))))>=(2*(((((8*(0:ℤ))+(16*c))-(8*m0))+(8*m0))+a)))\/((2*((8*m0)+(a+(32*b))))>=(2*((a+(8*m0))+(8*d)))))/\(((2*(((((8*(0:ℤ))+(16*c))-(8*m0))+(8*m0))+a))>=(2*((8*m0)+(a+(32*b)))))\/((2*(((((8*(0:ℤ))+(16*c))-(8*m0))+(8*m0))+a))>=(2*((a+(8*m0))+(8*d)))))/\(((2*((a+(8*m0))+(8*d)))>=(2*((8*m0)+(a+(32*b)))))\/((2*((a+(8*m0))+(8*d)))>=(2*(((((8*(0:ℤ))+(16*c))-(8*m0))+(8*m0))+a)))))
abbrev bZJ(m0 f b a c d e g h:ℤ):Prop:=(((((((((2*m0)+f)+(2*b))+a)-((2*c)+d))-(2*(a+(8*e))))>=((((((2*m0)+f)+b)+g)-((2*c)+d))-(a+(8*e))))\/(((((((2*m0)+f)+(2*b))+a)-((2*c)+d))-(2*(a+(8*e))))>=((((m0+b)-h)-((2*c)+d))-(2*(a+(8*e))))))/\((((((((2*m0)+f)+b)+g)-((2*c)+d))-(a+(8*e)))>=((((((2*m0)+f)+(2*b))+a)-((2*c)+d))-(2*(a+(8*e)))))\/(((((((2*m0)+f)+b)+g)-((2*c)+d))-(a+(8*e)))>=((((m0+b)-h)-((2*c)+d))-(2*(a+(8*e))))))/\((((((m0+b)-h)-((2*c)+d))-(2*(a+(8*e))))>=((((((2*m0)+f)+(2*b))+a)-((2*c)+d))-(2*(a+(8*e)))))\/(((((m0+b)-h)-((2*c)+d))-(2*(a+(8*e))))>=((((((2*m0)+f)+b)+g)-((2*c)+d))-(a+(8*e))))))
abbrev CB(m0 a b c d e f g h j:ℤ):Prop:=0<=6*m0-4*a-2*b+c+11*d-4*e-f+28*g-6*h+3*j
abbrev UX(m0 a b c d e:ℤ):Prop:=0<=2*m0+4*a-3*b\/0<=m0+2*a-b-c-d-2*e/\0<=-m0-2*a+b+c+d+2*e
abbrev Ip(m0 a b c d:ℤ):Prop:=0<=m0+3*a+2*b-c\/0<=4*a-d+4*b-c
abbrev bZO(m0 a b c:ℤ):Prop:=0<=m0-2\/0<=-m0\/0<=a-2\/0<=-a\/0<=b+1\/0<=-b-3\/0<=c
abbrev RY(m0 a b c e d f g h:ℤ):Prop:=0<=m0+a-b+c-e+2*d\/0<=2+2*m0+4*a-2*b+2*f+4*c-2*g-h+8*d
abbrev Gc(m0 a:ℤ):Prop:=0<=1-m0\/0<=m0-3\/0<=-a
abbrev Gk(m0 a b c:ℤ):Prop:=0<=-m0\/0<=-a\/0<=b-2*c-1
abbrev bZS(m0:ℤ):Prop:=0<=-(m0)+(-1)\/0<=(m0)-(0)
abbrev bZU(m0 b a c d e f g:ℤ):Prop:=(((((((-((2*m0)+b))-((2*a)+b))+(2*(2*c)))-(2*d))>=((((2*e)+((2*f)-a))-a)-(2*d)))\/(((((-((2*m0)+b))-((2*a)+b))+(2*(2*c)))-(2*d))>=(2*((e+(2*c))+(2*g)))))/\((((((2*e)+((2*f)-a))-a)-(2*d))>=((((-((2*m0)+b))-((2*a)+b))+(2*(2*c)))-(2*d)))\/(((((2*e)+((2*f)-a))-a)-(2*d))>=(2*((e+(2*c))+(2*g)))))/\(((2*((e+(2*c))+(2*g)))>=((((-((2*m0)+b))-((2*a)+b))+(2*(2*c)))-(2*d)))\/((2*((e+(2*c))+(2*g)))>=((((2*e)+((2*f)-a))-a)-(2*d)))))
abbrev bZV(m0:ℤ):Prop:=(0<=-1+-1*m0\/0<=m0)
abbrev bZW(m0 e b h c f a g j k d:ℤ):Prop:=(((((((-((2*m0)+e))-((2*b)+e))+(2*((((2*(1:ℤ))+(4*h))-(2*c))+(2*c))))-(2*((f-a)+a)))>=((((2*(g+(8*j)))+((2*k)-b))-b)-(2*((f-a)+a))))\/(((((-((2*m0)+e))-((2*b)+e))+(2*((((2*(1:ℤ))+(4*h))-(2*c))+(2*c))))-(2*((f-a)+a)))>=(2*((g+(2*c))+(2*d)))))/\((((((2*(g+(8*j)))+((2*k)-b))-b)-(2*((f-a)+a)))>=((((-((2*m0)+e))-((2*b)+e))+(2*((((2*(1:ℤ))+(4*h))-(2*c))+(2*c))))-(2*((f-a)+a))))\/(((((2*(g+(8*j)))+((2*k)-b))-b)-(2*((f-a)+a)))>=(2*((g+(2*c))+(2*d)))))/\(((2*((g+(2*c))+(2*d)))>=((((-((2*m0)+e))-((2*b)+e))+(2*((((2*(1:ℤ))+(4*h))-(2*c))+(2*c))))-(2*((f-a)+a))))\/((2*((g+(2*c))+(2*d)))>=((((2*(g+(8*j)))+((2*k)-b))-b)-(2*((f-a)+a))))))
abbrev VR(m0 e f g h j k l m n a b c d:ℤ):Prop:=0<=83*m0-15*e-93*f+22*g+27*h+13*j-22*k+299*l-48*m+48*n+5*a-8*b+c+24*d
abbrev TL(m0 a b c:ℤ):Prop:=0<=-m0-2*a-2*b-4*c\/0<=-4+m0+2*a+2*b+4*c
abbrev Mh(m0:ℤ):Prop:=0<=-(m0)+(1)\/0<=(m0)-(2)
abbrev bZa(m0:ℤ):Prop:=(0<=(-1)*m0\/0<=-1+m0)
abbrev Ll(m0 a b c:ℤ):Prop:=0<=-m0\/0<=a-1\/0<=-b+2*c
abbrev bZc(m0 a b c d e:ℤ):Prop:=((((((2*m0)-a)-a)>=(2*(b+(8*c))))\/((((2*m0)-a)-a)>=(2*(((8*(1:ℤ))+(16*d))+e))))/\(((2*(b+(8*c)))>=(((2*m0)-a)-a))\/((2*(b+(8*c)))>=(2*(((8*(1:ℤ))+(16*d))+e))))/\(((2*(((8*(1:ℤ))+(16*d))+e))>=(((2*m0)-a)-a))\/((2*(((8*(1:ℤ))+(16*d))+e))>=(2*(b+(8*c))))))
abbrev NP(m0 a b c:ℤ):Prop:=0<=-m0\/0<=-a\/0<=-1+b+2*c-a
abbrev bZe(m0 a b c e d f:ℤ):Prop:=((((0:ℤ)>=(((((2*m0)+a)+(((2*((2*b)+c))+e)-((2*m0)+a)))-(2*((2*b)+c)))-(4*d)))\/((0:ℤ)>=(4*(f-d))))/\(((((((2*m0)+a)+(((2*((2*b)+c))+e)-((2*m0)+a)))-(2*((2*b)+c)))-(4*d))>=(0:ℤ))\/((((((2*m0)+a)+(((2*((2*b)+c))+e)-((2*m0)+a)))-(2*((2*b)+c)))-(4*d))>=(4*(f-d))))/\(((4*(f-d))>=(0:ℤ))\/((4*(f-d))>=(((((2*m0)+a)+(((2*((2*b)+c))+e)-((2*m0)+a)))-(2*((2*b)+c)))-(4*d)))))
abbrev bZf(m0 a b c d e f g:ℤ):Prop:=((((((m0+(2*(0:ℤ)))-((2*a)+b))-(2*(c+(8*d))))>=((((e+f)-g)-((2*a)+b))-(2*(c+(8*d)))))\/((((m0+(2*(0:ℤ)))-((2*a)+b))-(2*(c+(8*d))))>=0))/\((((((e+f)-g)-((2*a)+b))-(2*(c+(8*d))))>=(((m0+(2*(0:ℤ)))-((2*a)+b))-(2*(c+(8*d)))))\/(((((e+f)-g)-((2*a)+b))-(2*(c+(8*d))))>=0))/\(((((m0+(2*(0:ℤ)))-((2*a)+b))-(2*(c+(8*d))))<=0)\/(((((e+f)-g)-((2*a)+b))-(2*(c+(8*d))))<=0)))
abbrev bZg(m0 d a b e c f:ℤ):Prop:=0<=-m0\/0<=d-1\/0<=-a\/0<=a-2\/0<=1-b\/0<=-e\/0<=c-2*f-1\/0<=c-b
abbrev tO(m0 a b c d e:ℤ):Prop:=0<=-m0-2*a+b-4*c+2*d-2*e
abbrev Gv(m0 a b c:ℤ):Prop:=0<=m0-a-2*b\/0<=m0-a-2*c
abbrev tC(m0 a b c d:ℤ):Prop:=0<=m0-2*a-4*b+4*c-2*d
abbrev Rl(m0 a b:ℤ):Prop:=0<=-m0+2*a-b\/0<=-2+m0-2*a+b
abbrev AD(m0 a b c d e:ℤ):Prop:=0<=m0+2*a-b+4*c-2*d+2*e
abbrev sR(m0 a b:ℤ):Prop:=0<=-2*m0+4*a+3*b
abbrev Rt(m0:ℤ):Prop:=0<=-(m0)+(0)\/0<=(m0)-(1)
abbrev bZo(m0 a b c:ℤ):Prop:=0<=m0-2\/0<=-m0\/0<=-a\/0<=b+2*c-a-1
abbrev bZp(m0 d b e f c a g:ℤ):Prop:=(((((((((((6*(2*m0))-(4*((2*d)+b)))-(2*e))+((2*f)+c))+(11*a))-(4*((2*a)+b)))-c)+(28*(0:ℤ)))-(6*(0:ℤ)))+(3*((2*g)-a)))>=0)
abbrev Dy(m0 a b c d:ℤ):Prop:=0<=-m0+2*a+4*b-4*c+2*d
abbrev bZr(m0 a b c d e:ℤ):Prop:=0<=-4-m0-2*a+2*b-2*c+2*d+2*e\/0<=m0+2*a-2*b+2*c-2*d-2*e
abbrev EZ(m0 a:ℤ):Prop:=0<=-m0\/0<=a-1
abbrev Ow(m0 d e f g h j k l m a b c:ℤ):Prop:=0<=4*m0-d-5*e+f+g+2*h-j+16*k-4*l+m-a+2*(b+2*c)
abbrev bZu(m0 a b c:ℤ):Prop:=0<=-m0\/0<=-a\/0<=-2+a\/0<=1+b\/0<=c
abbrev bZv(m0 f d g h e c j k l a b:ℤ):Prop:=((((((((((((((38*(2*m0))-(6*((2*f)+d)))-(44*g))+(10*((2*h)+e)))+(22*c))-(4*((2*c)+d)))-(10*e))+(131*(0:ℤ)))-(15*(0:ℤ)))+(8*j))+(6*((2*k)-c)))-(1*(l+(32*a))))+(4*b))>=0)
abbrev bZw(m0 a b c d e:ℤ):Prop:=(((((((2*m0)+1)+0)+(a-(32*b)))=(((((2*c)+1)+d)-((2*e)+0))-a))/\(((((2*m0)+1)+0)+(a-(32*b)))<=0))\/((((((2*m0)+1)+0)+(a-(32*b)))=0)/\((((((2*c)+1)+d)-((2*e)+0))-a)>=0))\/(((((((2*c)+1)+d)-((2*e)+0))-a)=0)/\(((((2*m0)+1)+0)+(a-(32*b)))>=0)))
abbrev bZx(m0 a b c:ℤ):Prop:=(0<=(-1)*m0\/0<=(-1)*m0+a+-1*b+-1*c)
abbrev bZy(m0 a b c d:ℤ):Prop:=((((2*((2*m0)+(a+(8*b))))>=(2*(((((2*(1:ℤ))+(4*c))-(2*m0))+(2*m0))+a)))\/((2*((2*m0)+(a+(8*b))))>=(2*((a+(2*m0))+(2*d)))))/\(((2*(((((2*(1:ℤ))+(4*c))-(2*m0))+(2*m0))+a))>=(2*((2*m0)+(a+(8*b)))))\/((2*(((((2*(1:ℤ))+(4*c))-(2*m0))+(2*m0))+a))>=(2*((a+(2*m0))+(2*d)))))/\(((2*((a+(2*m0))+(2*d)))>=(2*((2*m0)+(a+(8*b)))))\/((2*((a+(2*m0))+(2*d)))>=(2*(((((2*(1:ℤ))+(4*c))-(2*m0))+(2*m0))+a)))))
abbrev UE(m0 c d e f g h j k l a b:ℤ):Prop:=0<=12*m0-4*c-10*d+e+4*f-g+49*h-8*j+4*k-2*l+a+2*b
abbrev bZ1(m0 a b c d:ℤ):Prop:=0<=-m0-a-b-4*c-d\/0<=-2+m0+a+b+4*c+d
abbrev Gp(m0 a b:ℤ):Prop:=0<=m0-a\/0<=m0-b
abbrev bZ3(m0 a b c d e f g:ℤ):Prop:=((((((m0+(2*(1:ℤ)))-((2*a)+b))-(2*(c+(32*d))))>=((((e+f)-g)-((2*a)+b))-(2*(c+(32*d)))))\/((((m0+(2*(1:ℤ)))-((2*a)+b))-(2*(c+(32*d))))>=0))/\((((((e+f)-g)-((2*a)+b))-(2*(c+(32*d))))>=(((m0+(2*(1:ℤ)))-((2*a)+b))-(2*(c+(32*d)))))\/(((((e+f)-g)-((2*a)+b))-(2*(c+(32*d))))>=0))/\(((((m0+(2*(1:ℤ)))-((2*a)+b))-(2*(c+(32*d))))<=0)\/(((((e+f)-g)-((2*a)+b))-(2*(c+(32*d))))<=0)))
abbrev bZ5(m0 e b f g c d h j k a:ℤ):Prop:=(((((((((((((74*(2*m0))-(8*((2*e)+b)))-(92*f))+(24*((2*g)+c)))+(38*d))+(6*((2*d)+b)))-(24*c))+(265*(0:ℤ)))-(56*(0:ℤ)))+(50*h))-(3*(j+(32*k))))+(25*a))>=0)
abbrev Tp(m0 a b c d e f g h j:ℤ):Prop:=0<=7*m0-3*a-6*b-c+2*d+24*e+3*f-2*g+2*h+2*j
abbrev bZ7(m0 a b c d e f g:ℤ):Prop:=0<=m0+a-b+c+d\/0<=2+2*m0+4*a-2*b+2*e+4*c+8*d-2*f-g
abbrev GH(m0 a:ℤ):Prop:=0<=m0-a\/0<=m0
abbrev abp(m0 a:ℤ):Prop:=0<=-(m0-a)+(2)\/0<=(m0-a)-(4)
abbrev Ms(m0:ℤ):Prop:=0<=-1-m0\/0<=m0
abbrev GB(m0 a:ℤ):Prop:=0<=-m0\/0<=-a
abbrev kgC(m0 e f g h c d j k l a b:ℤ):Prop:=(((((((((((((21*(2*m0))-(4*((2*e)+f)))-(24*g))+(4*((2*h)+c)))+(11*d))-(4*c))+(74*(0:ℤ)))-(8*(0:ℤ)))+(8*j))+(3*((2*k)-d)))-(2*(l+(32*a))))+(4*b))>=0)
abbrev am1(m0 a b:ℤ):Prop:=(0<=m0+-1*a\/0<=m0+-1*b)
abbrev MR(m0 a b c d e f:ℤ):Prop:=0<=-m0\/0<=a+2*b-c+d-e+4*f
abbrev kgD(m0 f d g h e c j k l a b:ℤ):Prop:=(((((((((((((4*(2*m0))-((2*f)+d))-(5*g))+((2*h)+e))+c)+(2*((2*c)+d)))-e)+(16*(0:ℤ)))-(3*(0:ℤ)))+((2*j)-c))-(k+(32*l)))+(2*(a+(2*b))))>=0)
abbrev aj4(m0 a b c d e:ℤ):Prop:=0<=2*m0+4*a-3*b\/0<=c-m0+d+2*e-2*a+b/\0<=-c+m0-d-2*e+2*a-b
abbrev dRU(m0 a b c d e f g:ℤ):Prop:=(m0=(max (((2*a)+b)+(3*(0:ℤ))) (max (((4*((2*c)+d))+(4*(0:ℤ)))-(0:ℤ)) ((((2*((2*c)+d))+((2*a)+b))+(2*(0:ℤ)))-(((2*((2*e)+f))+g)-((2*a)+b))))))
abbrev CJ(m0 a b c:ℤ):Prop:=0<=2*m0+2*a+4*b+c
abbrev eUt(m0 b a c:ℤ):Prop:=((((0:ℤ)>=((((2*m0)+b)-(2*m0))-(4*(2*a))))\/((0:ℤ)>=(4*(((2*(1:ℤ))+(4*c))-(2*a)))))/\((((((2*m0)+b)-(2*m0))-(4*(2*a)))>=(0:ℤ))\/(((((2*m0)+b)-(2*m0))-(4*(2*a)))>=(4*(((2*(1:ℤ))+(4*c))-(2*a)))))/\(((4*(((2*(1:ℤ))+(4*c))-(2*a)))>=(0:ℤ))\/((4*(((2*(1:ℤ))+(4*c))-(2*a)))>=((((2*m0)+b)-(2*m0))-(4*(2*a))))))
abbrev abY(m0 a:ℤ):Prop:=0<=(0)-(m0-a)\/0<=(m0-a)-(8)
abbrev auV(m0:ℤ):Prop:=(0<=1+-1*m0\/0<=-2+m0)
abbrev adx(m0 a:ℤ):Prop:=0<=(0)-(m0+a)\/0<=(m0+a)-(1)
abbrev kgE(m0 a b c d e f g h j:ℤ):Prop:=(((((((2*m0)+a)+b)-((2*c)+d))-(e+(32*f)))-(((max 0 (((((2*m0)+a)+(2*b))-(g+h))-((2*c)+d)))+1)/2))<=(m0+(2*((8*(0:ℤ))+(16*j)))))
abbrev Pq(m0 a:ℤ):Prop:=0<=-m0+a\/0<=a
abbrev aan(m0 d e f g h j k l m a b c:ℤ):Prop:=0<=4*m0-d-5*e+f+g+2*h-j+16*k-3*l+m-a+2*(b+2*c)
abbrev sX(m0 a b:ℤ):Prop:=0<=2*m0+4*a-b
abbrev kgF(m0 a b c d:ℤ):Prop:=((((8*m0)+(a+(32*b)))=(((8*(0:ℤ))+(16*c))+a))\/(d=(max 0 (-(min ((8*m0)+(a+(32*b))) (((8*(0:ℤ))+(16*c))+a))))))
abbrev aTI(m0 a b c d:ℤ):Prop:=(0<=(-1)*m0+-1*a+-1*b\/0<=(-1)*m0+-1*c+-1*d)
abbrev dRV(m0 a b c d e:ℤ):Prop:=((((((2*m0)-a)-a)>=(2*(b+(2*c))))\/((((2*m0)-a)-a)>=(2*(((2*(1:ℤ))+(4*d))+e))))/\(((2*(b+(2*c)))>=(((2*m0)-a)-a))\/((2*(b+(2*c)))>=(2*(((2*(1:ℤ))+(4*d))+e))))/\(((2*(((2*(1:ℤ))+(4*d))+e))>=(((2*m0)-a)-a))\/((2*(((2*(1:ℤ))+(4*d))+e))>=(2*(b+(2*c))))))
abbrev bZAY(m0 a:ℤ):Prop:=0<=-m0+a\/0<=-2+m0-a
abbrev Qj(m0 a b:ℤ):Prop:=0<=m0-a\/0<=-b+m0
abbrev ae7(m0 a c b d e f g:ℤ):Prop:=0<=m0+a-c+b\/0<=2+2*d-2*e+2*m0+4*a-f-2*g+4*b
abbrev kgG(m0 a b c d e f g:ℤ):Prop:=(m0=(max (((2*a)+b)+(3*(0:ℤ))) (max (((4*((2*c)+d))+(4*(0:ℤ)))-(1:ℤ)) ((((2*((2*c)+d))+((2*a)+b))+(2*(0:ℤ)))-(((2*((2*e)+f))+g)-((2*a)+b))))))
abbrev kgH(m0 a b c d e f g:ℤ):Prop:=(m0=(max (((2*a)+b)+(3*(1:ℤ))) (max (((4*((2*c)+d))+(4*(1:ℤ)))-(1:ℤ)) ((((2*((2*c)+d))+((2*a)+b))+(2*(1:ℤ)))-(((2*((2*e)+f))+g)-((2*a)+b))))))
abbrev aen(m0 a:ℤ):Prop:=0<=-m0\/0<=m0-2\/0<=a-1
abbrev aVK(m0 d e b c a f g h j:ℤ):Prop:=(((((((-m0)-d)+(2*((e-b)+b)))-(2*((c-a)+a)))>=((((2*f)+g)-h)-(2*((c-a)+a))))\/(((((-m0)-d)+(2*((e-b)+b)))-(2*((c-a)+a)))>=(2*j)))/\((((((2*f)+g)-h)-(2*((c-a)+a)))>=((((-m0)-d)+(2*((e-b)+b)))-(2*((c-a)+a))))\/(((((2*f)+g)-h)-(2*((c-a)+a)))>=(2*j)))/\(((2*j)>=((((-m0)-d)+(2*((e-b)+b)))-(2*((c-a)+a))))\/((2*j)>=((((2*f)+g)-h)-(2*((c-a)+a))))))
abbrev acj(m0 a:ℤ):Prop:=0<=1+-1*m0+2*a
abbrev ayG(m0 a b:ℤ):Prop:=(0<=(-1)*m0\/0<=(-1)*m0+2*a+-1*b)
abbrev tZ(m0 a:ℤ):Prop:=0<=1+4*m0+a
abbrev abz(m0:ℤ):Prop:=0<=-m0\/0<=-2+m0
abbrev kgI(m0 a b c d e f g h j:ℤ):Prop:=(((((((2*m0)+a)+b)-((2*c)+d))-(e+(32*f)))-(((max 0 (((((2*m0)+a)+(2*b))-(g+h))-((2*c)+d)))+1)/2))<=(m0+(2*((8*(1:ℤ))+(16*j)))))
abbrev dRW(m0 e c f g d b h j k a:ℤ):Prop:=((((((((((((((38*(2*m0))-(21*((2*e)+c)))-(43*f))+(17*((2*g)+d)))-(10*b))+(24*((2*b)+c)))-(17*d))+(130*(0:ℤ)))-(8*(0:ℤ)))+(38*((2*h)-b)))-(31*(j+(8*k))))+(21*(0:ℤ)))+(32*a))>=0)
abbrev ace(m0 a b:ℤ):Prop:=0<=-m0\/0<=-a\/0<=b-1
abbrev am2(m0 a b c:ℤ):Prop:=((m0=((16*a)+8))\/(b=(c+(2*(min m0 ((16*a)+8))))))
abbrev aip(m0 a b c:ℤ):Prop:=0<=-m0-2*a-4*b-2*c\/0<=-4+m0+2*a+4*b+2*c
abbrev auW(m0 b c a d:ℤ):Prop:=0<=m0+b-c-a\/0<=-a\/0<=(a-m0-b+c-(2*d))-6\/0<=4-(a-m0-b+c-(2*d))
abbrev aX5(m0 a b c:ℤ):Prop:=((((((2*m0)+1)+0)-1)+(min (max 0 ((((2*a)+0)+(min (((((2*a)+0)+3)+1)/2) (((m0+1)+2)-0)))-1)) (((2*b)+1)+1)))<=(((2*a)+0)+(2*(b+(2*((16*c)+8))))))
abbrev dRX(m0 a b c d e:ℤ):Prop:=(((2*m0)+a)<=((max 0 ((2*((2*b)+c))-(((2*d)+a)+(2*e))))+(2*(0:ℤ))))
abbrev BL(m0 a b c d e:ℤ):Prop:=0<=m0-a+2*b-c-2*d+e
abbrev XW(m0 a:ℤ):Prop:=0<=(-1)*m0+a
abbrev eUu(m0 f d g h e c j k l a b:ℤ):Prop:=(((((((((((((((16*(2*m0))-(6*((2*f)+d)))-(16*g))+(4*((2*h)+e)))+(6*c))+(1*((2*c)+d)))-(4*e))+(57*(0:ℤ)))-(1*(0:ℤ)))+(8*((2*j)-c)))-(4*(k+(8*l))))+(1*(0:ℤ)))+(4*a))+(1*b))>=0)
abbrev agq(m0 a b:ℤ):Prop:=0<=-m0-2*a+6*b\/0<=-4+m0+2*a-6*b
abbrev aBk(m0 b c a d:ℤ):Prop:=0<=m0+b-c-a\/0<=-a\/0<=(a-m0-b+c-(2*d))-8\/0<=6-(a-m0-b+c-(2*d))
abbrev ahR(m0 a b:ℤ):Prop:=0<=m0+-1*a+-2*b
abbrev aaJ(m0 a:ℤ):Prop:=0<=(-1)*m0+2*a
abbrev afd(m0 a b:ℤ):Prop:=0<=-2-m0+2*a-b\/0<=m0-2*a+b
abbrev Xl(m0 a b:ℤ):Prop:=0<=m0+2*a-2\/0<=-b
abbrev awx(m0 a:ℤ):Prop:=(0<=(-1)*m0\/0<=(-1)*a)
abbrev auU(m0 b c a:ℤ):Prop:=0<=m0+b-c-a\/0<=-a\/0<=(a-m0-b+c-(0))-8\/0<=6-(a-m0-b+c-(0))
abbrev bCN(m0 a b c d e:ℤ):Prop:=(((((((2*m0)+0)+0)+(a-(32*b)))=(((((2*c)+0)+d)-((2*e)+0))-a))/\(((((2*m0)+0)+0)+(a-(32*b)))<=0))\/((((((2*m0)+0)+0)+(a-(32*b)))=0)/\((((((2*c)+0)+d)-((2*e)+0))-a)>=0))\/(((((((2*c)+0)+d)-((2*e)+0))-a)=0)/\(((((2*m0)+0)+0)+(a-(32*b)))>=0)))
abbrev bCO(m0 a b c d e:ℤ):Prop:=(((((((2*m0)+1)+0)+(a-(32*b)))=(((((2*c)+0)+d)-((2*e)+1))-a))/\(((((2*m0)+1)+0)+(a-(32*b)))<=0))\/((((((2*m0)+1)+0)+(a-(32*b)))=0)/\((((((2*c)+0)+d)-((2*e)+1))-a)>=0))\/(((((((2*c)+0)+d)-((2*e)+1))-a)=0)/\(((((2*m0)+1)+0)+(a-(32*b)))>=0)))
abbrev bCP(m0 a b c d e:ℤ):Prop:=(((((((2*m0)+0)+0)+(a-(32*b)))=(((((2*c)+1)+d)-((2*e)+1))-a))/\(((((2*m0)+0)+0)+(a-(32*b)))<=0))\/((((((2*m0)+0)+0)+(a-(32*b)))=0)/\((((((2*c)+1)+d)-((2*e)+1))-a)>=0))\/(((((((2*c)+1)+d)-((2*e)+1))-a)=0)/\(((((2*m0)+0)+0)+(a-(32*b)))>=0)))
abbrev bCQ(m0 a b c d e:ℤ):Prop:=(((((((2*m0)+0)+1)+(a-(32*b)))=(((((2*c)+1)+d)-((2*e)+0))-a))/\(((((2*m0)+0)+1)+(a-(32*b)))<=0))\/((((((2*m0)+0)+1)+(a-(32*b)))=0)/\((((((2*c)+1)+d)-((2*e)+0))-a)>=0))\/(((((((2*c)+1)+d)-((2*e)+0))-a)=0)/\(((((2*m0)+0)+1)+(a-(32*b)))>=0)))
abbrev bCR(m0 a b c d e:ℤ):Prop:=(((((((2*m0)+1)+1)+(a-(32*b)))=(((((2*c)+1)+d)-((2*e)+1))-a))/\(((((2*m0)+1)+1)+(a-(32*b)))<=0))\/((((((2*m0)+1)+1)+(a-(32*b)))=0)/\((((((2*c)+1)+d)-((2*e)+1))-a)>=0))\/(((((((2*c)+1)+d)-((2*e)+1))-a)=0)/\(((((2*m0)+1)+1)+(a-(32*b)))>=0)))
abbrev dRT(m0 e b f g c d h j k a:ℤ):Prop:=(((((((((((((5*(2*m0))-(3*((2*e)+b)))-(6*f))+(4*((2*g)+c)))+(3*((2*d)+b)))-(4*c))+(20*(0:ℤ)))-(1*(0:ℤ)))+(6*((2*h)-d)))-(4*(j+(8*k))))+(2*(0:ℤ)))+(4*a))>=0)
abbrev dRY(m0 e c f g d b h j k a:ℤ):Prop:=(((((((((((((16*(2*m0))-(5*((2*e)+c)))-(18*f))+(5*((2*g)+d)))+(6*b))+(1*((2*b)+c)))-(5*d))+(55*(0:ℤ)))+(8*((2*h)-b)))-(6*(j+(8*k))))+(11*(0:ℤ)))+(6*a))>=0)
abbrev aic(m0:ℤ):Prop:=0<=-(m0)+(0)\/0<=(m0)-(2)
abbrev aX6(m0 a:ℤ):Prop:=(0<=(-1)*m0+2*a\/0<=-1+m0+-2*a)
abbrev acy(m0 a b c d e f g:ℤ):Prop:=0<=2+2*m0+4*a-2*b+2*c+4*d-2*e-f+8*g
abbrev afe(m0 a b c d e f g:ℤ):Prop:=0<=15*m0-20*a+3*b+6*c+2*d-e+50*f-2*g
abbrev aff(m0 a:ℤ):Prop:=0<=0-(m0-a)\/0<=(m0-a)-(4)
abbrev adq(m0 a:ℤ):Prop:=0<=m0-a\/0<=-1-m0+a
abbrev aMd(m0 a:ℤ):Prop:=(0<=(-1)*m0\/0<=(-1)*m0+a)
abbrev GC(m0 a b c d e:ℤ):Prop:=0<=-m0+a-2*b+c+2*d-e
abbrev aOe(m0:ℤ):Prop:=(0<=2+-1*m0\/0<=-3+m0)
abbrev dRZ(m0 f d g h e c j k l a b:ℤ):Prop:=(((((((((((((8*(2*m0))-(3*((2*f)+d)))-(8*g))+(2*((2*h)+e)))+(2*c))+(1*((2*c)+d)))-(2*e))+(28*(0:ℤ)))+(4*((2*j)-c)))-(2*(k+(8*l))))+(2*a))+(2*b))>=0)
abbrev acZ(m0 a b:ℤ):Prop:=0<=(-1)*m0+a+2*b
abbrev adU(m0 a:ℤ):Prop:=0<=-m0-a\/0<=-1+m0+a
abbrev baT(m0 a b c d:ℤ):Prop:=(0<=m0+-1*a+-1*b\/0<=m0+-1*a+-1*c+-2*d)
abbrev a6R(m0 a:ℤ):Prop:=(0<=-1+-1*m0+a\/0<=m0+-1*a)
abbrev aiw(m0 a:ℤ):Prop:=0<=(8)-(m0-a)\/0<=(m0-a)-(16)
abbrev aX7(m0 a b c d e:ℤ):Prop:=(((((((2*m0)+1)+a)-((2*b)+0))-c)-(max (((((((((2*m0)+1)+(2*a))-(d+1))-((2*b)+0))-1)+0)+1)/2) 0))<=(m0+(2*((16*e)+8))))
abbrev aOf(m0 a b c d e:ℤ):Prop:=((((m0-a)>=(2*(b+c)))\/((m0-a)>=(2*(d+e))))/\(((2*(b+c))>=(m0-a))\/((2*(b+c))>=(2*(d+e))))/\(((2*(d+e))>=(m0-a))\/((2*(d+e))>=(2*(b+c)))))
abbrev ahd(m0 a:ℤ):Prop:=0<=4-(m0-a)\/0<=(m0-a)-(8)
abbrev eUv(m0 e f g h b c j d k a:ℤ):Prop:=(((((((((((((12*(2*m0))-(4*((2*e)+f)))-(10*g))+((2*h)+b))+(4*c))-b)+(49*(0:ℤ)))-(8*(0:ℤ)))+(4*((2*j)-c)))-(2*(d+(8*k))))+d)+(2*a))>=0)
abbrev aj5(m0 a b:ℤ):Prop:=0<=0-(m0-a-b)\/0<=(m0-a-b)-(2)
abbrev ag0(m0 a:ℤ):Prop:=0<=-m0+2*a\/0<=m0-2*a-1
abbrev ab4(m0:ℤ):Prop:=0<=-m0\/0<=m0-1
abbrev baU(m0 a b c:ℤ):Prop:=(0<=3+-1*m0+4*a\/0<=2+-1*m0+2*a+b+-1*c)
abbrev aw9(m0 a b c d e:ℤ):Prop:=0<=(-2)*m0+a+2*b+-1*c+-2*d+-4*e
abbrev ad5(m0 a:ℤ):Prop:=0<=-1-m0-a\/0<=m0+a
abbrev anS(m0 a b c d e:ℤ):Prop:=0<=-m0\/0<=-4*m0-4*a+b\/0<=-4*m0+2*c-d-4*e
abbrev asE(m0 b c d a e:ℤ):Prop:=(((m0>=(((b+c)-(2*d))-(4*a)))\/(m0>=(4*(e-a))))/\(((((b+c)-(2*d))-(4*a))>=m0)\/((((b+c)-(2*d))-(4*a))>=(4*(e-a))))/\(((4*(e-a))>=m0)\/((4*(e-a))>=(((b+c)-(2*d))-(4*a)))))
abbrev acR(m0 a:ℤ):Prop:=0<=m0+-1*a
abbrev ahz(m0 a:ℤ):Prop:=0<=1+m0+-2*a
abbrev apY(m0 a b:ℤ):Prop:=(((m0>=a)\/(m0>=b))/\((a>=m0)\/(a>=b))/\((b>=m0)\/(b>=a)))
abbrev dR0(m0 c b d a e f g h:ℤ):Prop:=(((((((((((7*(2*m0))-(3*((2*c)+b)))-(6*d))-a)+(2*((2*a)+b)))+(24*(0:ℤ)))+(3*((2*e)-a)))-(2*(f+(8*g))))+(2*(0:ℤ)))+(2*h))>=0)
abbrev aj6(m0 a b c d:ℤ):Prop:=0<=-m0\/0<=-1+a\/0<=-1+b+2*c-d
abbrev Dh(m0 a b c:ℤ):Prop:=0<=-m0+2*a+b+c
abbrev Go(m0 a b:ℤ):Prop:=0<=1+4*m0-a+b
abbrev aj7(m0:ℤ):Prop:=0<=-(m0)+(2)\/0<=(m0)-(4)
abbrev azA(m0 a b c d e:ℤ):Prop:=0<=m0+-1*a+-2*b+-1*c+d+2*e
abbrev dR1(m0 d a e f b c g h:ℤ):Prop:=(((((((((((5*(2*m0))-(2*((2*d)+a)))-(4*e))+((2*f)+b))+((2*c)+a))-b)+(18*(0:ℤ)))-(4*(0:ℤ)))+(2*((2*g)-c)))+(2*h))>=0)
abbrev aqk(m0 a:ℤ):Prop:=0<=(-4)-(5*m0-1*a)\/0<=(5*m0-1*a)-(0)
abbrev dR2(m0 d e b c f g h j k a:ℤ):Prop:=((((m0-(0:ℤ))-(d+(8*e)))-(((max 0 ((((((2*b)+c)+(2*m0))-(f+g))-(((2*((2*b)+c))+h)-((2*j)+k)))-(0:ℤ)))+1)/2))<=((2*a)-b))
abbrev aKn(m0 a b c d:ℤ):Prop:=0<=-m0+3*a+b\/0<=-m0+4*c+4*a-d\/0<=-m0+2*c+b+2*a+a
abbrev aEm(m0 a:ℤ):Prop:=(0<=m0+-1*a\/0<=m0)
abbrev bvR(m0 a b c:ℤ):Prop:=(0<=-1+-1*m0+4*a\/0<=(-1)*m0+2*a+b+-1*c)
abbrev apO(m0 a:ℤ):Prop:=(((m0>=a)\/(m0>=0))/\((a>=m0)\/(a>=0))/\((m0<=0)\/(a<=0)))
abbrev bvS(m0 b c a d e f g:ℤ):Prop:=(((((((-m0)-b)+(2*c))-(2*a))>=((((2*d)+e)-f)-(2*a)))\/(((((-m0)-b)+(2*c))-(2*a))>=(2*g)))/\((((((2*d)+e)-f)-(2*a))>=((((-m0)-b)+(2*c))-(2*a)))\/(((((2*d)+e)-f)-(2*a))>=(2*g)))/\(((2*g)>=((((-m0)-b)+(2*c))-(2*a)))\/((2*g)>=((((2*d)+e)-f)-(2*a)))))
abbrev ajx(m0 a b c d:ℤ):Prop:=0<=-m0+2*a\/0<=-m0-b+2*a-2*c+2*d
abbrev atJ(m0 a b:ℤ):Prop:=0<=(-8)-(-1*m0+a+8*b)\/0<=(-1*m0+a+8*b)-(0)
abbrev b6E(m0 a b c d:ℤ):Prop:=(0<=(-1)*m0+a+-4*b\/0<=(-1)*m0+-1*c+-4*d)
abbrev aqw(m0 a:ℤ):Prop:=0<=(0)-(5*m0-1*a)\/0<=(5*m0-1*a)-(4)
abbrev aPW(m0 a b c d e:ℤ):Prop:=0<=(-1)*m0+a+2*b+c+-1*d+-2*e
abbrev aMc(m0:ℤ):Prop:=(0<=-1+m0\/0<=(-1)*m0)
abbrev a0z(m0 a c b d e:ℤ):Prop:=(m0>=(((a-0)-c)-(max ((((((((2*b)+1)+(2*a))-(d+1))-(((2*((2*b)+1))+1)-((2*e)+0)))-0)+1)/2) 0)))
abbrev af3(m0 a:ℤ):Prop:=0<=-m0-a\/0<=-2+m0+a
abbrev awy(m0 a b c d e:ℤ):Prop:=0<=m0+-1*a+-1*b+-1*c+d+e
abbrev aog(m0 a b:ℤ):Prop:=0<=-m0-2*a-2*b\/0<=-4+m0+2*a+2*b
abbrev arn(m0 a b c:ℤ):Prop:=0<=(-1)*m0+-1*a+2*b+c
abbrev aKp(m0 b c a d:ℤ):Prop:=0<=m0+b-c-a\/0<=-a\/0<=(a-m0-b+c-(2*d))-2\/0<=0-(a-m0-b+c-(2*d))
abbrev kgM(m0 a b c d e f g h j:ℤ):Prop:=(((((((2*m0)+a)+b)-((2*c)+d))-(e+(32*f)))-(((max 0 (((((((2*m0)+a)+(2*b))-(g+h))-((2*c)+d))-(1:ℤ))+(0:ℤ)))+1)/2))<=(m0+(2*((8*(0:ℤ))+(16*j)))))
abbrev cDF(m0 a b c d:ℤ):Prop:=(((2*m0)+a)<=(2*(((2*b)+c)+(2*d))))
abbrev bpf(m0 a b c d:ℤ):Prop:=(0<=m0+-1*a+-1*b\/0<=-1+m0+-1*a+-1*c+-2*d)
abbrev ak5(m0 a:ℤ):Prop:=0<=0-(m0-a)\/0<=(m0-a)-(2)
abbrev amO(m0 a b c:ℤ):Prop:=0<=-m0+a-b-2*c\/0<=-2+m0-a+b+2*c
abbrev dR3(m0 a b c d:ℤ):Prop:=((((2*((2*m0)+a))+b)-((2*c)+d))>=(-(0:ℤ)))
abbrev kgN(m0 e b f g c d h j k a:ℤ):Prop:=(((((((((((((74*(2*m0))-(8*((2*e)+b)))-(92*f))+(24*((2*g)+c)))+(38*d))+(6*((2*d)+b)))-(24*c))+(265*(1:ℤ)))-(56*(0:ℤ)))+(50*h))-(3*(j+(32*k))))+(25*a))>=0)
abbrev kgO(m0 e b f g c d h j k a:ℤ):Prop:=(((((((((((((74*(2*m0))-(8*((2*e)+b)))-(92*f))+(24*((2*g)+c)))+(38*d))+(6*((2*d)+b)))-(24*c))+(265*(1:ℤ)))-(56*(1:ℤ)))+(50*h))-(3*(j+(32*k))))+(25*a))>=0)
abbrev aHO(m0 a b c d e:ℤ):Prop:=0<=2*m0+-1*a+-2*b+c+2*d+4*e
abbrev akl(m0 a:ℤ):Prop:=0<=-m0-2*a\/0<=-2+m0+2*a
abbrev anT(m0 b a c d e:ℤ):Prop:=(m0=(max (b+(3*a)) (max (((4*c)+(4*a))-d) ((((2*c)+b)+(2*a))-e))))
abbrev aTJ(m0 a b c d:ℤ):Prop:=((((2*(m0+a))>=(2*(((b-m0)+m0)+c)))\/((2*(m0+a))>=(2*d)))/\(((2*(((b-m0)+m0)+c))>=(2*(m0+a)))\/((2*(((b-m0)+m0)+c))>=(2*d)))/\(((2*d)>=(2*(m0+a)))\/((2*d)>=(2*(((b-m0)+m0)+c)))))
abbrev aVL(m0 a b c d e:ℤ):Prop:=(0<=m0+-1*a+-2*b+-2*c\/0<=m0+-1*a+-2*d+-2*e)
abbrev aVM(m0 a b c:ℤ):Prop:=(0<=m0+-1*a\/0<=m0+-1*b+c)
abbrev aX8(m0 a b:ℤ):Prop:=(0<=(-1)*m0+a\/0<=(-1)*m0+b)
abbrev awz(m0 a b c:ℤ):Prop:=0<=-4-m0+2*a+4*b+2*c\/0<=m0-2*a-4*b-2*c
abbrev amP(m0 a:ℤ):Prop:=0<=8-(m0-a)\/0<=(m0-a)-(12)
abbrev alP(m0 a b:ℤ):Prop:=0<=m0+-2*a+-1*b
abbrev aGN(m0 b c a d:ℤ):Prop:=(((m0>=((b-(2*c))-(4*a)))\/(m0>=(4*(d-a))))/\((((b-(2*c))-(4*a))>=m0)\/(((b-(2*c))-(4*a))>=(4*(d-a))))/\(((4*(d-a))>=m0)\/((4*(d-a))>=((b-(2*c))-(4*a)))))
abbrev am3(m0 a b c:ℤ):Prop:=(m0>=(a+(2*(min b ((16*c)+8)))))
abbrev ahe(m0 a:ℤ):Prop:=0<=-2-m0+a\/0<=m0-a
abbrev kgP(m0 e f g h c d j k l a b:ℤ):Prop:=(((((((((((((21*(2*m0))-(4*((2*e)+f)))-(24*g))+(4*((2*h)+c)))+(11*d))-(4*c))+(74*(1:ℤ)))-(8*(0:ℤ)))+(8*j))+(3*((2*k)-d)))-(2*(l+(32*a))))+(4*b))>=0)
abbrev auv(m0 a b c:ℤ):Prop:=0<=-4-m0+2*a+2*b+2*c\/0<=m0-2*a-2*b-2*c
abbrev ak6(m0 a:ℤ):Prop:=0<=-m0-2*a\/0<=-4+m0+2*a
abbrev baV(m0:ℤ):Prop:=(0<=3+-1*m0\/0<=-4+m0)
abbrev kgQ(m0 a b c d e f g h:ℤ):Prop:=(((min (m0+a) ((((2*b)+c)+(2*d))-((2*m0)+a)))-(1:ℤ))<=(((2*e)+f)+(2*(g+(32*h)))))
abbrev a3y(m0 d a b c e:ℤ):Prop:=0<=-m0\/0<=d-1\/0<=-a\/0<=a-2\/0<=2*b+c-a-1\/0<=a-2*b-c-1\/0<=1-e
abbrev bTI(m0 a b c:ℤ):Prop:=((((((2*m0)+0)+0)-0)+(min (max 0 ((((2*a)+0)+(min (((((2*a)+0)+0)+1)/2) (((m0+0)+0)-0)))-1)) (((2*b)+0)+0)))<=(((2*a)+0)+(2*(b+(2*((16*c)+8))))))
abbrev bTJ(m0 a b c:ℤ):Prop:=((((((2*m0)+1)+0)-0)+(min (max 0 ((((2*a)+1)+(min (((((2*a)+1)+0)+1)/2) (((m0+1)+0)-0)))-1)) (((2*b)+0)+0)))<=(((2*a)+1)+(2*(b+(2*((16*c)+8))))))
abbrev bTK(m0 a b c:ℤ):Prop:=((((((2*m0)+0)+0)-1)+(min (max 0 ((((2*a)+1)+(min (((((2*a)+1)+3)+1)/2) (((m0+0)+2)-0)))-1)) (((2*b)+1)+1)))<=(((2*a)+1)+(2*(b+(2*((16*c)+8))))))
abbrev bK8(m0 a b c:ℤ):Prop:=((((((2*m0)+0)+1)-1)+(min (max 0 ((((2*a)+0)+(min (((((2*a)+0)+0)+1)/2) (((m0+0)+2)-1)))-1)) (((2*b)+1)+1)))<=(((2*a)+0)+(2*(b+(2*((16*c)+8))))))
abbrev bK9(m0 a b c:ℤ):Prop:=((((((2*m0)+1)+1)-1)+(min (max 0 ((((2*a)+1)+(min (((((2*a)+1)+0)+1)/2) (((m0+1)+2)-1)))-1)) (((2*b)+1)+1)))<=(((2*a)+1)+(2*(b+(2*((16*c)+8))))))
abbrev acf(m0 a b c:ℤ):Prop:=0<=-4-m0+2*a+4*b+2*c
abbrev aoQ(m0 a b c d e:ℤ):Prop:=0<=(-1)*m0+-1*a+b+c+d+e
abbrev bpg(m0 e a b c d f:ℤ):Prop:=((((((m0+e)-(2*a))-(4*b))>=((a-(2*c))-(4*d)))\/((((m0+e)-(2*a))-(4*b))>=(((2*(f-c))-(4*b))-(4*d))))/\((((a-(2*c))-(4*d))>=(((m0+e)-(2*a))-(4*b)))\/(((a-(2*c))-(4*d))>=(((2*(f-c))-(4*b))-(4*d))))/\(((((2*(f-c))-(4*b))-(4*d))>=(((m0+e)-(2*a))-(4*b)))\/((((2*(f-c))-(4*b))-(4*d))>=((a-(2*c))-(4*d)))))
abbrev aKq(m0 a b c:ℤ):Prop:=0<=-(m0+a-b+-2*(c))+(-8)\/0<=(m0+a-b+-2*(c))-(0)
abbrev bCS(m0 a:ℤ):Prop:=(0<=-1+-1*m0+-1*a\/0<=m0+a)
abbrev kgR(m0 f d g h e c j k l a b:ℤ):Prop:=(((((((((((((4*(2*m0))-((2*f)+d))-(5*g))+((2*h)+e))+c)+(2*((2*c)+d)))-e)+(16*(1:ℤ)))-(3*(0:ℤ)))+((2*j)-c))-(k+(32*l)))+(2*(a+(2*b))))>=0)
abbrev kgJ(m0 f d g h e c j k l a b:ℤ):Prop:=(((((((((((((4*(2*m0))-((2*f)+d))-(5*g))+((2*h)+e))+c)+(2*((2*c)+d)))-e)+(16*(1:ℤ)))-(4*(1:ℤ)))+((2*j)-c))-(k+(32*l)))+(2*(a+(2*b))))>=0)
abbrev axK(m0 c d e f g h j k l a b:ℤ):Prop:=0<=10*m0-2*c-10*d+3*e+6*f-2*g-h+34*j-2*k+4*l+a+2*b
abbrev bvT(m0 a:ℤ):Prop:=(0<=-1+-1*m0+2*a\/0<=m0+-2*a)
abbrev aKo(m0 a b:ℤ):Prop:=0<=1+-1*m0+a+2*b
abbrev agg(m0 a b:ℤ):Prop:=0<=-m0+a\/0<=-b+a
abbrev ayH(m0 a b c d e f g h:ℤ):Prop:=0<=13*m0-20*a+6*b+12*c-4*d+52*e-8*f+16*g+8*h
abbrev aql(m0 a b:ℤ):Prop:=0<=-m0+a+5*b\/0<=-2+m0-a-5*b
abbrev aky(m0 a b c d e f g h:ℤ):Prop:=0<=9*m0-a-10*b+2*c+4*d-e-3*f+31*g+3*h
abbrev kgK(m0 d b e f c a g:ℤ):Prop:=(((((((((((6*(2*m0))-(4*((2*d)+b)))-(2*e))+((2*f)+c))+(11*a))-(4*((2*a)+b)))-c)+(28*(1:ℤ)))-(6*(0:ℤ)))+(3*((2*g)-a)))>=0)
abbrev kgL(m0 d b e f c a g:ℤ):Prop:=(((((((((((6*(2*m0))-(4*((2*d)+b)))-(2*e))+((2*f)+c))+(11*a))-(4*((2*a)+b)))-c)+(28*(1:ℤ)))-(6*(1:ℤ)))+(3*((2*g)-a)))>=0)
abbrev baW(m0:ℤ):Prop:=(0<=5+-1*m0\/0<=-6+m0)
abbrev aqX(m0 a:ℤ):Prop:=0<=(0)-(m0-a)\/0<=(m0-a)-(4)
abbrev ahf(m0 a b c d:ℤ):Prop:=0<=m0+a+b\/0<=m0+a-c+d
abbrev eUw(m0 a b c d e f g h j:ℤ):Prop:=(((((((2*m0)+a)+b)-((2*c)+d))-(e+(8*f)))-(((max 0 (((((2*m0)+a)+(2*b))-(g+h))-((2*c)+d)))+1)/2))<=(m0+(2*((2*(1:ℤ))+(4*j)))))
abbrev kgS(m0 a b:ℤ):Prop:=((((-m0)-1)+(1:ℤ))<=(4*(a+(32*b))))
abbrev kgT(m0 a b c d e:ℤ):Prop:=(((2*m0)+a)<=((max 0 ((2*((2*b)+c))-(((2*d)+a)+(2*e))))+(2*(1:ℤ))))
abbrev ayI(m0 a b c:ℤ):Prop:=0<=-4-m0-2*a-2*b+2*c\/0<=m0+2*a+2*b-2*c
abbrev baX(m0 a b:ℤ):Prop:=(0<=3+-1*m0+a\/0<=(-1)*m0+b)
abbrev kgU(m0 a b c:ℤ):Prop:=((m0+(2*(min a ((8*(0:ℤ))+(16*b)))))<=((2*c)-m0))
abbrev aPX(m0 a b c:ℤ):Prop:=0<=-m0\/0<=-a/\0<=2*b-c\/0<=-1+a/\0<=-1-2*b+c
abbrev kgV(m0 a b c d e:ℤ):Prop:=(0<=(-1)*m0\/0<=(-1)*m0+4*a+2*b+-2*c+-1*d+-2*e)
abbrev aqm(m0 a b:ℤ):Prop:=0<=-m0+2*a+b\/0<=-2+m0-2*a-b
abbrev arM(m0 a:ℤ):Prop:=0<=12-(m0-a)\/0<=(m0-a)-(16)
abbrev aab(m0 a b c:ℤ):Prop:=0<=-m0-2*a+3*b+c
abbrev dR4(m0 a b:ℤ):Prop:=(((2*(m0+a))-(2*(0:ℤ)))<=(2*b))
abbrev eUx(m0 a b c d:ℤ):Prop:=((((2*m0)+(a+(8*b)))=(((2*(1:ℤ))+(4*c))+a))\/(d=(max 0 (-(min ((2*m0)+(a+(8*b))) (((2*(1:ℤ))+(4*c))+a))))))
abbrev aKs(m0 a b:ℤ):Prop:=0<=(0)-(-2*m0+2*a+8*b)\/0<=(-2*m0+2*a+8*b)-(8)
abbrev eUy(m0 a b c:ℤ):Prop:=(m0=(max 0 (-((a+(8*b))+(8*c)))))
abbrev bjC(m0 a:ℤ):Prop:=(0<=(-1)*m0\/0<=-1+a)
abbrev akm(m0:ℤ):Prop:=0<=1-m0\/0<=-2+m0
abbrev ao6(m0 b a c d e f:ℤ):Prop:=(((((m0+b)-a)-c)-(((max 0 ((d-((e+1)/2))-a))+1)/2))<=f)
abbrev aqx(m0 a b c:ℤ):Prop:=0<=-m0\/0<=-a+2*b\/0<=c-1
abbrev bvU(m0 a:ℤ):Prop:=(0<=-1+m0\/0<=(-1)*a)
abbrev aEn(m0 a b c:ℤ):Prop:=0<=m0-2*a-4*b-2*c\/0<=-4-m0+2*a+4*b+2*c
abbrev arN(m0 a b:ℤ):Prop:=0<=-4-m0+2*a+b\/0<=m0-2*a-b
abbrev b6F(m0 a:ℤ):Prop:=(0<=(-1)*m0+a\/0<=-1+m0+-1*a)
abbrev ao7(m0 a b:ℤ):Prop:=0<=-m0+a-b\/0<=-2+m0-a+b
abbrev ajg(m0:ℤ):Prop:=0<=-m0-2\/0<=m0
abbrev bjD(m0 b c a:ℤ):Prop:=0<=m0+b-c-a\/0<=-a\/0<=(a-m0-b+c-(0))-2\/0<=0-(a-m0-b+c-(0))
abbrev ak7(m0 a:ℤ):Prop:=0<=m0-a\/0<=-2-m0+a
abbrev aqy(m0 a b:ℤ):Prop:=0<=-2-m0+a+2*b\/0<=m0-a-2*b
abbrev aEo(m0 a b c:ℤ):Prop:=0<=-m0-2*a-2*b-2*c\/0<=-4+m0+2*a+2*b+2*c
abbrev bfr(m0:ℤ):Prop:=(0<=4+-1*m0\/0<=-5+m0)
abbrev aFF(m0 a b:ℤ):Prop:=0<=(0)-(m0+a-1*b)\/0<=(m0+a-1*b)-(2)
abbrev dR5(m0 c a b d e f g:ℤ):Prop:=(0<=m0+-2*c+a+b\/0<=(-1)*d+a+e+-1*f+-2*g+b)
abbrev afv(m0 a:ℤ):Prop:=0<=m0+-2*a
abbrev axa(m0:ℤ):Prop:=0<=1+-1*m0
abbrev dR6(m0 a:ℤ):Prop:=(((m0+(2*a))+(3*(0:ℤ)))>=0)
abbrev axb(m0 a b:ℤ):Prop:=0<=(-2)-(m0-a-b)\/0<=(m0-a-b)-(0)
abbrev arO(m0 a b:ℤ):Prop:=0<=-2-m0-2*a-b\/0<=m0+2*a+b
abbrev bLb(m0 a b c d e:ℤ):Prop:=(((((((2*m0)+0)+a)-((2*b)+0))-c)-(max (((((((((2*m0)+0)+(2*a))-(d+0))-((2*b)+0))-0)+0)+1)/2) 0))<=(m0+(2*((16*e)+8))))
abbrev bLc(m0 a b c d e:ℤ):Prop:=(((((((2*m0)+0)+a)-((2*b)+1))-c)-(max (((((((((2*m0)+0)+(2*a))-(d+1))-((2*b)+1))-0)+0)+1)/2) 0))<=(m0+(2*((16*e)+8))))
abbrev bLd(m0 a b c d e:ℤ):Prop:=(((((((2*m0)+1)+a)-((2*b)+1))-c)-(max (((((((((2*m0)+1)+(2*a))-(d+0))-((2*b)+1))-1)+0)+1)/2) 0))<=(m0+(2*((16*e)+8))))
abbrev bLe(m0 a b c d e:ℤ):Prop:=(((((((2*m0)+1)+a)-((2*b)+0))-c)-(max (((((((((2*m0)+1)+(2*a))-(d+0))-((2*b)+0))-1)+1)+1)/2) 0))<=(m0+(2*((16*e)+8))))
abbrev bLf(m0 a b c d e:ℤ):Prop:=(((((((2*m0)+1)+a)-((2*b)+1))-c)-(max (((((((((2*m0)+1)+(2*a))-(d+1))-((2*b)+1))-1)+1)+1)/2) 0))<=(m0+(2*((16*e)+8))))
abbrev eUz(m0 a b c d e f g h:ℤ):Prop:=(((min (m0+a) ((((2*b)+c)+(2*d))-((2*m0)+a)))-(0:ℤ))<=(((2*e)+f)+(2*(g+(8*h)))))
abbrev aOg(m0 a b c:ℤ):Prop:=0<=(-2)*m0+a+-2*b+-4*c
abbrev bCT(m0 a:ℤ):Prop:=(((2*m0)+a)>=0)
abbrev ajh(m0:ℤ):Prop:=0<=-2-m0\/0<=m0
abbrev abn(m0 a b c:ℤ):Prop:=0<=m0+2*a+4*b+2*c
abbrev baY(m0:ℤ):Prop:=(0<=-2+-1*m0\/0<=1+m0)
abbrev ao5(m0 a:ℤ):Prop:=(((-m0)-1)<=(4*a))
abbrev aKr(m0 a b c d:ℤ):Prop:=0<=-4-m0+4*a-2*b-2*c-2*d\/0<=m0-4*a+2*b+2*c+2*d
abbrev bLa(m0 a:ℤ):Prop:=(0<=-1+m0+-1*a\/0<=(-1)*m0+a)
abbrev anU(m0 a:ℤ):Prop:=0<=-m0+a\/0<=-4+m0-a
abbrev auw(m0 b c a d e f:ℤ):Prop:=0<=m0-2*b-4*c+4*a\/0<=m0+d-e+4*a-2*f
abbrev cjL(m0 a b c d e:ℤ):Prop:=(0<=2*m0+2*a+-1*b+c\/0<=m0+a+-1*d+-1*e)
abbrev awA(m0 a:ℤ):Prop:=0<=(0)-(m0-a)\/0<=(m0-a)-(2)
abbrev aX9(m0 c d e f g h j k l a b:ℤ):Prop:=0<=-1+-4*m0+2*c+3*d+-2*e+-4*f+-4*g+-2*h+j+32*k+-2*l+-2*a+-2*b
abbrev aYa(m0 c d e f g h j k l a b:ℤ):Prop:=0<=-9+-4*m0+2*c+3*d+-2*e+-4*f+-4*g+-2*h+j+32*k+-2*l+-2*a+-2*b
abbrev bTL(m0 a b:ℤ):Prop:=(0<=-1+m0+-1*a+-1*b\/0<=(-1)*m0+a+b)
abbrev auX(m0 a:ℤ):Prop:=0<=8-(m0+a)\/0<=(m0+a)-(10)
abbrev awB(m0 c d e f g h j k l a b:ℤ):Prop:=0<=8*m0-c-4*d+4*e+4*f-3*g-2*h+26*j-8*k+2*l+2*a+2*b
abbrev kgW(m0 a:ℤ):Prop:=((((8*(0:ℤ))+(16*m0))-(8*(0:ℤ)))<=a)
abbrev bvV(m0 a b c:ℤ):Prop:=(0<=(-1)*m0\/0<=-1+-1*m0+a+-1*b+-1*c)
abbrev anW(m0 a:ℤ):Prop:=0<=-4-m0+a\/0<=m0-a
abbrev baZ(m0 a b c d:ℤ):Prop:=0<=4-4*m0+4*a-b-4*c+d\/0<=-8+4*m0-4*a+b+4*c-d
abbrev eUA(m0 a b c d e f g:ℤ):Prop:=(0<=(-1)*m0\/0<=(-1)*m0+2*a+b+2*c+-1*d+-1*e+-2*f+-1*g)
abbrev kgX(m0 a b:ℤ):Prop:=(0<=m0+-1*a\/0<=-8+m0+-16*b)
abbrev aJb(m0 a:ℤ):Prop:=0<=(-4)-(4*m0-2*a)\/0<=(4*m0-2*a)-(0)
abbrev axL(m0 a b c d e f g h j:ℤ):Prop:=0<=3*m0-a-3*b+2*c+2*d-3*e+13*f-g+6*h+3*j
abbrev axM(m0:ℤ):Prop:=0<=(0)-(m0)\/0<=(m0)-(1)
abbrev av5(m0 a b c d e f g h j:ℤ):Prop:=0<=17*m0-22*a+5*b+6*c-5*d+58*e-8*f+g+2*h+5*j
abbrev aKv(m0 a b c:ℤ):Prop:=0<=-4-m0-2*a-4*b-2*c\/0<=m0+2*a+4*b+2*c
abbrev a6S(m0 a b d c e f:ℤ):Prop:=0<=m0+3*a-b\/0<=4*a-d+4*c-b\/0<=2*m0+2*e-3*f+2*a+2*c-b
abbrev ata(m0 a b:ℤ):Prop:=((((2*m0)+(a-(32*b)))+0)>=0)
abbrev axN(m0 a:ℤ):Prop:=0<=(2)-(m0-a)\/0<=(m0-a)-(4)
abbrev aCa(m0 a b c:ℤ):Prop:=0<=2*m0+-1*a+2*b+4*c
abbrev cDG(m0 a:ℤ):Prop:=((((2*m0)-a)+a)>=0)
abbrev asg(m0 a b:ℤ):Prop:=0<=-2-m0+a+b\/0<=m0-a-b
abbrev UW(m0 a b c:ℤ):Prop:=0<=4*m0-a+4*b-c
abbrev b6G(m0 a:ℤ):Prop:=(0<=-2+m0+-2*a\/0<=1+-1*m0+2*a)
abbrev aVN(m0 a b c:ℤ):Prop:=0<=(-2)-(2*m0-1*a+b+c)\/0<=(2*m0-1*a+b+c)-(0)
abbrev bLg(m0 a:ℤ):Prop:=(0<=(-1)*m0\/0<=(-4)*m0+a)
abbrev arP(m0 a:ℤ):Prop:=0<=-m0+a\/0<=-1+m0-a
abbrev aOh(m0 a:ℤ):Prop:=0<=(-8)-(10*m0-2*a)\/0<=(10*m0-2*a)-(0)
abbrev ang(m0 a b:ℤ):Prop:=0<=(0)-(-2*m0+2*a+8*b)
abbrev aKw(m0 a b c d e:ℤ):Prop:=0<=2*m0+2*a+4*b-c\/0<=m0-d+a+2*b-2*e+c
abbrev b6H(m0 a b c:ℤ):Prop:=(0<=(-1)*m0+4*a\/0<=(-1)*m0+2*a+b+-1*c)
abbrev aJc(m0 a b:ℤ):Prop:=0<=(0)-(m0-a-b)\/0<=(m0-a-b)-(8)
abbrev kgY(m0 a b c d e f g h j:ℤ):Prop:=0<=2*m0+2*a+b+-4*c+-2*d+-3*e+-96*f+g+-2*h+j
abbrev bTM(m0 a c b d e:ℤ):Prop:=(m0>=(((a-0)-c)-(max ((((((((2*b)+0)+(2*a))-(d+0))-(((2*((2*b)+0))+0)-((2*e)+0)))-0)+1)/2) 0)))
abbrev bLh(m0 a c b d e:ℤ):Prop:=(m0>=(((a-0)-c)-(max ((((((((2*b)+0)+(2*a))-(d+1))-(((2*((2*b)+0))+0)-((2*e)+1)))-0)+1)/2) 0)))
abbrev bLi(m0 a c b d e:ℤ):Prop:=(m0>=(((a-0)-c)-(max ((((((((2*b)+1)+(2*a))-(d+0))-(((2*((2*b)+1))+1)-((2*e)+1)))-0)+1)/2) 0)))
abbrev bTN(m0 a c b d e:ℤ):Prop:=(m0>=(((a-1)-c)-(max ((((((((2*b)+1)+(2*a))-(d+0))-(((2*((2*b)+1))+1)-((2*e)+0)))-1)+1)/2) 0)))
abbrev bTO(m0 a c b d e:ℤ):Prop:=(m0>=(((a-1)-c)-(max ((((((((2*b)+1)+(2*a))-(d+1))-(((2*((2*b)+1))+1)-((2*e)+1)))-1)+1)/2) 0)))
abbrev av6(m0 a b:ℤ):Prop:=0<=-2-m0+a-b\/0<=m0-a+b
abbrev kgZ(m0 a:ℤ):Prop:=((((8*(1:ℤ))+(16*m0))-(8*(1:ℤ)))<=a)
abbrev a3z(m0 a b c:ℤ):Prop:=(0<=(-1)*m0\/0<=(-1)*a+b+2*c)
abbrev aJd(m0 a b:ℤ):Prop:=0<=m0-a+b\/0<=-4-m0+a-b
abbrev amQ(m0:ℤ):Prop:=0<=m0/\0<=1-m0
abbrev b6I(m0:ℤ):Prop:=(0<=7+-1*m0\/0<=-8+m0)
abbrev aOi(m0:ℤ):Prop:=0<=(-4)-(m0)\/0<=(m0)-(0)
abbrev avs(m0 a:ℤ):Prop:=0<=2*m0-a\/0<=-1-2*m0+a
abbrev aoh(m0:ℤ):Prop:=0<=-m0-1\/0<=m0
abbrev aoR(m0:ℤ):Prop:=0<=-m0\/0<=m0-2
abbrev bZEv(m0 a b:ℤ):Prop:=0<=(-1)*m0+2*a+b
abbrev aVO(m0 a b c d:ℤ):Prop:=((2*m0)=((((((2*a)+1)+(2*b))-((2*c)+1))-0)-((2*d)+0)))
abbrev aOj(m0 a:ℤ):Prop:=0<=-(m0-a)+(0)\/0<=(m0-a)-(2)
abbrev aGQ(m0 a b:ℤ):Prop:=0<=(0)-(m0-a-b)\/0<=(m0-a-b)-(2)
abbrev cjM(m0 a:ℤ):Prop:=(0<=(-1)*m0+a\/0<=(-1)*m0)
abbrev aKt(m0 d e f g h j k l m a b c:ℤ):Prop:=0<=14*m0-d-12*e+5*f+8*g-4*h-4*j+47*k-8*l+4*m+2*a+4*b+2*c
abbrev aKu(m0 a b c:ℤ):Prop:=0<=m0+a+-2*b+-1*c
abbrev aGO(m0 a b c:ℤ):Prop:=0<=-m0-a+2*b-c\/0<=-2+m0+a-2*b+c
abbrev aGP(m0 a:ℤ):Prop:=0<=(16)-(m0-a)\/0<=(m0-a)-(24)
abbrev aHP(m0 a b:ℤ):Prop:=(((2*m0)+1)<=(2*(((2*a)+1)+(2*b))))
abbrev bjE(m0 a b c:ℤ):Prop:=0<=-(m0-a+-2*(b-c))+(-8)\/0<=(m0-a+-2*(b-c))-(0)
abbrev ajH(m0 a:ℤ):Prop:=0<=(-2)*m0+a
abbrev anV(m0 a:ℤ):Prop:=((m0=0)\/(a=0))
abbrev bjF(m0 a:ℤ):Prop:=(0<=(-1)*m0\/0<=(-1)*m0+-1*a)
abbrev aHQ(m0 a b:ℤ):Prop:=0<=-4-m0+2*a+2*b\/0<=m0-2*a-2*b
abbrev aKx(m0 a b:ℤ):Prop:=0<=m0+-1*a+-8*b
abbrev kg0(m0 a b c d:ℤ):Prop:=0<=(-2)*m0+-1*a+4*b+2*c+4*d
abbrev aMf(m0 a b:ℤ):Prop:=0<=(-4)-(m0-a-b)\/0<=(m0-a-b)-(-2)
abbrev aBl(m0 a b:ℤ):Prop:=0<=-2+m0-a+b\/0<=-m0+a-b
abbrev a6T(m0 b c d e f g h j k a:ℤ):Prop:=0<=2*m0-3*b+2*c+6*d-2*e-2*f+13*g-4*h+2*j+3*k+a
abbrev c4X(m0 a b c d e f g:ℤ):Prop:=(0<=(-1)*m0+-1*a+2*b+-2*c+-1*d+e\/0<=(-1)*m0+-1*a+2*b+-2*f+-2*g)
abbrev aeM(m0 a b c:ℤ):Prop:=0<=m0-2*a-4*b-2*c
abbrev bCU(m0 a b:ℤ):Prop:=0<=1+-1*m0+-1*a+2*b
abbrev asi(m0 a b c d e f:ℤ):Prop:=0<=2+2*m0-2*a+2*b+4*c-d-2*e+4*f
abbrev awC(m0 a:ℤ):Prop:=0<=-1+m0-a\/0<=-m0+a
abbrev bfu(m0:ℤ):Prop:=(0<=m0\/0<=-1+-1*m0)
abbrev aFG(m0 a b:ℤ):Prop:=0<=-m0+a+2*b\/0<=-2+m0-a-2*b
abbrev aMg(m0 a:ℤ):Prop:=0<=-4-m0+2*a\/0<=m0-2*a
abbrev kg1(m0 a b c d e:ℤ):Prop:=0<=6*m0+-4*a+-4*b+-1*c+d+3*e
abbrev b6J(m0:ℤ):Prop:=(0<=11+-1*m0\/0<=-12+m0)
abbrev aHR(m0 a b:ℤ):Prop:=0<=-m0+2*a+b\/0<=-4+m0-2*a-b
abbrev kg2(m0 a:ℤ):Prop:=((m0+(2*(8*a)))>=(-(0:ℤ)))
abbrev kg3(m0 a b c d:ℤ):Prop:=((((2*((2*m0)+a))+b)-((2*c)+d))>=(-(1:ℤ)))
abbrev ba1(m0 a b c d e:ℤ):Prop:=0<=(-1)*m0+a+b+c+-1*d+-1*e
abbrev bTP(m0 a b c d:ℤ):Prop:=(0<=m0+-1*a+-1*b\/0<=m0+-1*c+-1*d)
abbrev kg4(m0 k l d e m f g h j a b c:ℤ):Prop:=(0<=m0+-4*k+-2*l+-4*d+-32*e+-2*m+f+g+-1*h+j\/0<=(-1)*f+-1*a+-2*b+-1*d+-8*e+-1*h+g+-2*c+j)
abbrev aFH(m0 a b c d:ℤ):Prop:=0<=-1+6*m0+3*a+-4*b+-2*c+-4*d
abbrev bjG(m0 b c d e f g h j k a:ℤ):Prop:=0<=253*m0-254*b+260*c-180*d+234*e+180*f+660*g-240*h+50*j-100*k+100*a
abbrev b6K(m0:ℤ):Prop:=(0<=10+-1*m0\/0<=-11+m0)
abbrev c4Y(m0:ℤ):Prop:=(0<=-3+-1*m0\/0<=2+m0)
abbrev aGR(m0 a:ℤ):Prop:=0<=2-(m0+a)\/0<=(m0+a)-(4)
abbrev aCb(m0 b a c d e f g h:ℤ):Prop:=(((((m0+b)-a)-c)-(((max 0 ((((d-((e+1)/2))-a)-f)+g))+1)/2))<=h)
abbrev bLj(m0:ℤ):Prop:=(0<=8+-1*m0\/0<=-9+m0)
abbrev kg5(m0 b a c d:ℤ):Prop:=(0<=(-1)*m0+-8*b+-1*a+-32*c\/0<=(-1)*m0+-16*d+-1*a)
abbrev ba2(m0 a b c:ℤ):Prop:=0<=-m0-2*a+4*b-2*c\/0<=-4+m0+2*a-4*b+2*c
abbrev kg6(m0 a b c d e f g h j:ℤ):Prop:=0<=148*m0+-16*a+-2*b+-92*c+48*d+50*e+50*f+-3*g+-96*h+25*j
abbrev kg7(m0:ℤ):Prop:=(((8*(0:ℤ))+(16*m0))>=0)
abbrev a3A(m0 a:ℤ):Prop:=0<=(8)-(4*m0-2*a)\/0<=(4*m0-2*a)-(12)
abbrev acn(m0 a b c d e:ℤ):Prop:=0<=m0+2*a-b+c-d+4*e
abbrev cDH(m0 a:ℤ):Prop:=(m0<=((2*a)-m0))
abbrev gL4(m0 a b c d e:ℤ):Prop:=(0<=-1+-2*m0+-1*a+32*b\/(0<=-1+-2*m0+-1*a+32*b\/0<=-1+-2*c+-1*d+2*e+a))
abbrev b6L(m0:ℤ):Prop:=(0<=9+-1*m0\/0<=-10+m0)
abbrev aJf(m0 a:ℤ):Prop:=0<=4-(m0-a)\/0<=(m0-a)-(6)
abbrev bLk(m0:ℤ):Prop:=(0<=6+-1*m0\/0<=-7+m0)
abbrev aPY(m0 a:ℤ):Prop:=0<=(0)-(m0-a)\/0<=(m0-a)-(16)
abbrev kg8(m0 a b c:ℤ):Prop:=(0<=(-1)*m0\/0<=(-1)*m0+-1*a+-8*b+-8*c)
abbrev axc(m0:ℤ):Prop:=0<=-m0\/0<=-4+m0
abbrev Pa(m0 a b c d e:ℤ):Prop:=0<=1+m0+a-b+c-d+e
abbrev a3B(m0 a b:ℤ):Prop:=0<=(2)-(m0-a-b)\/0<=(m0-a-b)-(4)
abbrev PD(m0 a b c:ℤ):Prop:=0<=1+m0+a-b+c
abbrev ahq(m0 a b:ℤ):Prop:=0<=(m0-a-b)-(0)
abbrev ba3(m0 a:ℤ):Prop:=0<=(-12)-(4*m0-2*a)\/0<=(4*m0-2*a)-(-8)
abbrev aRU(m0 c d e f g h j k l a b:ℤ):Prop:=0<=17*m0-c-20*d+5*e+10*f-3*g-3*h+56*j-8*k+l+2*a+4*b
abbrev atK(m0 a b c d e:ℤ):Prop:=0<=2*m0-1*a-2*b+1*c+8*d+2*e
abbrev aJe(m0 a b c d e f g h:ℤ):Prop:=0<=27*m0-a-6*b+9*c+6*d-3*e-5*f+86*g+28*h
abbrev DV(m0 a b c d e:ℤ):Prop:=0<=-m0+a+b-c+d-e
abbrev atM(m0 a b c d:ℤ):Prop:=(((min ((m0+1)/2) (a-m0))-b)<=(c+(2*d)))
abbrev dR7(m0 a b c d:ℤ):Prop:=0<=(-1)*m0+a+b+-1*c+-1*d
abbrev ba0(m0 a b c d:ℤ):Prop:=0<=-8-3*m0-a+b+3*c+d\/0<=4+3*m0+a-b-3*c-d
abbrev eUB(m0 a b c d:ℤ):Prop:=0<=-4-4*m0+4*a-b-4*c+d\/0<=4*m0-4*a+b+4*c-d
abbrev bft(m0 a b:ℤ):Prop:=0<=(-1)*m0+a+-1*b
abbrev eUC(m0 a b c:ℤ):Prop:=(0<=-1+m0+-1*a+-1*b+-1*c\/0<=(-1)*m0+a+b+c)
abbrev aYb(m0 a:ℤ):Prop:=((((2*((2*m0)+1))+1)-((2*a)+0))>=0)
abbrev khb(m0 d e f g h j k l m a b c:ℤ):Prop:=0<=46*m0-28*d-20*e+20*f+40*g-20*h-8*j+148*k+74*l-8*m+16*a+37*b+16*c
abbrev aRV(m0 a b c d e:ℤ):Prop:=0<=-m0-a-2*b-2*c\/0<=-m0-a-2*d-2*e
abbrev c4Z(m0:ℤ):Prop:=(0<=14+-1*m0\/0<=-15+m0)
abbrev asF(m0 a b c d e:ℤ):Prop:=((2*m0)=((((a+(2*b))-c)-(2*d))-(4*e)))
abbrev cDL(m0 a b c:ℤ):Prop:=0<=-2+m0+-2*a+-1*b+c
abbrev bfv(m0 a b c:ℤ):Prop:=0<=m0+-2*a+-1*b+c
abbrev aro(m0 a b c d:ℤ):Prop:=((2*m0)=(((a+(4*b))-(2*c))-(4*d)))
abbrev cjN(m0 a b c d:ℤ):Prop:=0<=m0-2\/0<=-m0\/0<=a-1\/0<=b+2*c-d-1
abbrev aMh(m0 a b c:ℤ):Prop:=0<=m0+-1*a+b+c
abbrev aGS(m0:ℤ):Prop:=0<=(m0)-3\/0<=2-(m0)
abbrev anX(m0 a b:ℤ):Prop:=(((2*((m0+1)/2))-(2*a))<=b)
abbrev aTK(m0 a b c:ℤ):Prop:=0<=-m0-2*a+b-c\/0<=-4+m0+2*a-b+c
abbrev a3C(m0 a b:ℤ):Prop:=0<=-8-m0+a+2*b\/0<=4+m0-a-2*b
abbrev aTL(m0:ℤ):Prop:=0<=(-2)-(m0)\/0<=(m0)-(0)
abbrev khc(m0 a b:ℤ):Prop:=(((2*(m0+a))-(2*(1:ℤ)))<=(2*b))
abbrev aVQ(m0 a b c d e f g h j:ℤ):Prop:=0<=10*m0-6*a+3*b+4*c-6*d-11*e+49*f-21*g+2*h+9*j
abbrev khd(m0 e f g h j k l m n a b c d:ℤ):Prop:=0<=21*m0-13*e-6*f+11*g+24*h-13*j-7*k+70*l+36*m-2*n+4*a+2*b+18*c+4*d
abbrev dR9(m0 a b:ℤ):Prop:=(0<=-1+-1*m0+-1*a+b\/0<=m0+a+-1*b)
abbrev khe(m0:ℤ):Prop:=(((8*(1:ℤ))+(16*m0))>=0)
abbrev a0A(m0 a b:ℤ):Prop:=(((2*m0)+0)<=(2*(((2*a)+1)+(2*b))))
abbrev aqz(m0 a b c:ℤ):Prop:=(m0<=((max 0 ((2*a)-b))+(2*c)))
abbrev bLl(m0 c d e f g h j k l a b:ℤ):Prop:=0<=-3+-4*m0+2*c+3*d+-2*e+-4*f+-4*g+-2*h+j+32*k+-2*l+-2*a+-2*b
abbrev gL5(m0 a b c d e f g h j:ℤ):Prop:=0<=-25+-4*m0+4*a+-7*b+-2*c+-2*d+96*e+-80*f+-2*g+-1*h+-4*j
abbrev aOk(m0 a:ℤ):Prop:=0<=-4-m0-2*a\/0<=m0+2*a
abbrev aPZ(m0 a b:ℤ):Prop:=0<=m0+a-b\/0<=-2-m0-a+b
abbrev aTM(m0 a:ℤ):Prop:=0<=2-(m0-a)\/0<=(m0-a)-(4)
abbrev b6M(m0 a b c:ℤ):Prop:=(0<=(-1)*m0\/0<=1+-1*a+b+2*c)
abbrev gL6(m0 a b c d:ℤ):Prop:=0<=-4*m0+4*a-b-4*c+d\/0<=-4+4*m0-4*a+b+4*c-d
abbrev c40(m0:ℤ):Prop:=(0<=13+-1*m0\/0<=-14+m0)
abbrev bLm(m0 a b c:ℤ):Prop:=0<=-(m0-a+-2*(b-c))+(0)\/0<=(m0-a+-2*(b-c))-(8)
abbrev aKy(m0 a:ℤ):Prop:=0<=(-1)*m0+4*a
abbrev khf(m0 a b c d e f g h:ℤ):Prop:=0<=1+-1*m0+4*a+2*b+3*c+32*d+-2*e+-1*f+-2*g+2*h
abbrev khg(m0 b c d e f g h j k a:ℤ):Prop:=0<=8*m0+-2*b+c+-5*d+2*e+4*f+2*g+-1*h+-32*j+2*k+4*a
abbrev gL7(m0 a b:ℤ):Prop:=(0<=-2+-2*m0+-1*a+32*b\/0<=2*m0+a+-32*b)
abbrev dSa(m0:ℤ):Prop:=(0<=22+-1*m0\/0<=-23+m0)
abbrev a6U(m0 a b:ℤ):Prop:=0<=m0+-1*a+-4*b
abbrev khh(m0 a b c d:ℤ):Prop:=0<=4*m0+2*a+b+-2*c+-1*d
abbrev khi(m0 a:ℤ):Prop:=(0<=(-1)*m0+-1*a\/0<=-1+m0+a)
abbrev bTQ(m0 a b c:ℤ):Prop:=(0<=m0+-1*a\/0<=-1+m0+-1*b+-2*c)
abbrev ba4(m0 a b c d e f g:ℤ):Prop:=0<=-1+-4*m0+2*a+2*b+-6*c+d+16*e+-2*f+-1*g
abbrev aTN(m0 a b c:ℤ):Prop:=0<=-2-m0+a-b+c\/0<=m0-a+b-c
abbrev aYc(m0 a b:ℤ):Prop:=0<=-4-m0+a+2*b\/0<=m0-a-2*b
abbrev khj(m0 a:ℤ):Prop:=(((m0+(2*a))+(3*(1:ℤ)))>=0)
abbrev c41(m0:ℤ):Prop:=(0<=17+-1*m0\/0<=-18+m0)
abbrev a3D(m0 c a b d e:ℤ):Prop:=0<=m0+c+2*a+2*b\/0<=-2*d-2*e+2*a+2*b
abbrev a0B(m0 a:ℤ):Prop:=0<=(4)-(m0-a)\/0<=(m0-a)-(6)
abbrev aRW(m0 a b c d e f:ℤ):Prop:=((((m0-a)-b)-(((max 0 (((c-((d+1)/2))-e)-a))+1)/2))<=f)
abbrev aEp(m0 a:ℤ):Prop:=0<=m0+-4*a
abbrev khk(m0 a b c d e f g h:ℤ):Prop:=(0<=2*m0+a+2*b+-3*c+-2*d\/0<=-1+2*m0+a+2*b+-2*c+-1*d+-2*e+-1*f+-2*g+-64*h)
abbrev aHS(m0 a:ℤ):Prop:=((2*m0)>=((2*(a+1))-0))
abbrev gL8(m0 a b c d e:ℤ):Prop:=(0<=2*m0+2*a+-32*b+-2*c+-1*d+2*e\/(0<=1+2*m0+a+-32*b\/0<=1+2*m0+a+-32*b))
abbrev aCc(m0 a b c d e:ℤ):Prop:=0<=-4-m0-2*a+2*b-2*c+2*d+2*e
abbrev aVP(m0 a:ℤ):Prop:=0<=4-(m0+a)\/0<=(m0+a)-(6)
abbrev dR8(m0 a b c d:ℤ):Prop:=(0<=-1+-1*m0+2*a\/(0<=-1+m0+-2*a\/(0<=(-1)*b+c\/0<=(-2)*b+d)))
abbrev cDI(m0:ℤ):Prop:=(0<=15+-1*m0\/0<=-16+m0)
abbrev kg9(m0 a b c d e f g h j:ℤ):Prop:=0<=m0+-4*a+-2*b+-3*c+-32*d+2*e+f+2*g+-2*h+j
abbrev eUD(m0:ℤ):Prop:=(0<=21+-1*m0\/0<=-22+m0)
abbrev cDJ(m0:ℤ):Prop:=(0<=18+-1*m0\/0<=-19+m0)
abbrev cDK(m0:ℤ):Prop:=(0<=24+-1*m0\/0<=-25+m0)
abbrev kha(m0 b a c d:ℤ):Prop:=(0<=(-1)*m0+-8*b+-1*a+-32*c\/0<=-8+-1*m0+-16*d+-1*a)
abbrev gMa(m0 a b c d e:ℤ):Prop:=(0<=2*m0+2*a+-32*b+-2*c+-1*d+2*e\/(0<=2*m0+a+-32*b\/0<=2*m0+a+-32*b))
abbrev a6V(m0 a:ℤ):Prop:=0<=(24)-(m0-a)\/0<=(m0-a)-(32)
abbrev khn(m0 a b c d e f g:ℤ):Prop:=(0<=m0+a+-1*b+-1*c\/0<=m0+a+-1*b+-2*d+-1*e+-2*f+-64*g)
abbrev aTO(m0 a:ℤ):Prop:=0<=-1+2*m0+-1*a
abbrev bvW(m0 a b:ℤ):Prop:=0<=-8-4*m0+4*a-b\/0<=4+4*m0-4*a+b
abbrev bjH(m0 a b:ℤ):Prop:=0<=-2*m0-4*a+2*b\/0<=-4+2*m0+4*a-2*b
abbrev a6W(m0 a:ℤ):Prop:=0<=4-5*m0+a\/0<=-8+5*m0-a
abbrev cDM(m0 c a b d e:ℤ):Prop:=0<=m0+c-a-b\/0 <=-b\/0<=(d+2*a-b+e+c-a)-2\/0<=0-(d+2*a-b+e+c-a)
abbrev bTS(m0 a b:ℤ):Prop:=(0<=(-1)*m0\/0<=a+-2*m0+b)
abbrev bph(m0 c a b d e f:ℤ):Prop:=(0<=m0+-2*c+a+b\/0<=(-1)*d+a+e+-2*f+b)
abbrev kho(m0 a b c d e:ℤ):Prop:=0<=1+-1*m0+2*a+b+2*c+64*d+2*e
abbrev eUF(m0 a b c:ℤ):Prop:=((m0+(2*(min a ((2*(1:ℤ))+(4*b)))))<=((2*c)-m0))
abbrev bpi(m0 a:ℤ):Prop:=0<=(0)-(4*m0-1*a)\/0<=(4*m0-1*a)-(4)
abbrev ba6(m0:ℤ):Prop:=0<=-4-4*m0\/0<=4*m0
abbrev c43(m0:ℤ):Prop:=(0<=12+-1*m0\/0<=-13+m0)
abbrev gMb(m0 a b:ℤ):Prop:=(0<=-2+m0+-2*a+-1*b\/0<=1+-1*m0+2*a+b)
abbrev aYd(m0 a b:ℤ):Prop:=0<=(-1)*m0+2*a+-1*b
abbrev avt(m0 a:ℤ):Prop:=0<=1+m0+4*a
abbrev a6X(m0:ℤ):Prop:=0<=(2)-(m0)\/0<=(m0)-(4)
abbrev a6Y(m0 a b c d e f g h:ℤ):Prop:=0<=11*m0-16*a+4*b+8*c-2*d+40*e-4*f+8*g+4*h
abbrev a3F(m0 a b:ℤ):Prop:=0<=-4+m0-a+b\/0<=-m0+a-b
abbrev aP0(m0 a b:ℤ):Prop:=0<=(-1)*m0+a+8*b
abbrev eUG(m0:ℤ):Prop:=(0<=-4+-1*m0\/0<=3+m0)
abbrev aOl(m0:ℤ):Prop:=0<=2-m0\/0<=-3+m0
abbrev bjI(m0 a b:ℤ):Prop:=0<=-4-(m0-a-b)\/0<=(m0-a-b)-(0)
abbrev bTT(m0 a b c d e f:ℤ):Prop:=0<=6*m0+-4*a+-2*b+11*c+-4*d+2*e+3*f
abbrev bvX(m0 a b c d:ℤ):Prop:=0<=-4-3*m0-a+b+3*c+d\/0<=3*m0+a-b-3*c-d
abbrev gMc(m0 a b c d e:ℤ):Prop:=(0<=(-2)*m0+-1*a+32*b\/(0<=(-2)*m0+-1*a+32*b\/0<=(-2)*c+-1*d+2*e+a))
abbrev bCV(m0 a b c d:ℤ):Prop:=((2*m0)=((((((2*a)+0)+(2*b))-((2*c)+0))-0)-((2*d)+0)))
abbrev bCW(m0 a b c d:ℤ):Prop:=((2*m0)=((((((2*a)+0)+(2*b))-((2*c)+1))-0)-((2*d)+1)))
abbrev bCX(m0 a b c d:ℤ):Prop:=((2*m0)=((((((2*a)+1)+(2*b))-((2*c)+0))-0)-((2*d)+1)))
abbrev bCY(m0 a b c d:ℤ):Prop:=((2*m0)=((((((2*a)+1)+(2*b))-((2*c)+0))-1)-((2*d)+0)))
abbrev bCZ(m0 a b c d:ℤ):Prop:=((2*m0)=((((((2*a)+1)+(2*b))-((2*c)+1))-1)-((2*d)+1)))
abbrev c44(m0 a b:ℤ):Prop:=(0<=(-1)*m0\/(0<=a+-1*m0\/0<=(-1)*a+m0+2*b))
abbrev bC0(m0 a b:ℤ):Prop:=0<=(0)-(2*m0-2*a+b)\/0<=(2*m0-2*a+b)-(4)
abbrev bfw(m0 a:ℤ):Prop:=0<=8-m0-2*a\/0<=-12+m0+2*a
abbrev ao8(m0 a b c d e:ℤ):Prop:=(m0=((((a+(2*b))+c)-d)-(2*e)))
abbrev bpj(m0 a b:ℤ):Prop:=0<=-4-m0-2*a+2*b\/0<=m0+2*a-2*b
abbrev khp(m0 d a b c e f:ℤ):Prop:=(0<=(-1)*m0+-1*d+-1*a+-1*b+-1*c\/0<=(-1)*m0+-1*a+-1*b+-32*e+-1*c+-1*f)
abbrev a6Z(m0 a b:ℤ):Prop:=0<=-4+m0+2*a-b\/0<=-m0-2*a+b
abbrev awD(m0 a b c:ℤ):Prop:=0<=-4-m0-2*a-4*b-2*c
abbrev bfx(m0 b c d e f g h j k a:ℤ):Prop:=0<=10*m0-7*b-c+4*d+9*e-7*f-2*g+39*h-6*j+10*k+5*a
abbrev aP1(m0:ℤ):Prop:=0<=-m0\/0<=m0-4
abbrev khq(m0 a b c d e f g h:ℤ):Prop:=(0<=2*m0+a+2*b+-3*c+-2*d\/0<=(-2)*m0+-1*a+-2*b+2*c+d+2*e+f+2*g+64*h)
abbrev dSb(m0:ℤ):Prop:=(0<=16+-1*m0\/0<=-17+m0)
abbrev khr(m0 a b c d e:ℤ):Prop:=0<=-16+m0-a+b-c+2*d+e\/0<=12-m0+a-b+c-2*d-e
abbrev aOm(m0 a:ℤ):Prop:=0<=-1-m0+a\/0<=m0-a
abbrev cDN(m0 a b c:ℤ):Prop:=(m0=(max 0 (-((a+(2*b))+(2*c)))))
abbrev a0C(m0 a b:ℤ):Prop:=((((2*m0)+(a-(32*b)))+3)>=0)
abbrev eUH(m0 a b:ℤ):Prop:=(0<=(-1)*m0+a+b\/0<=-1+m0+-1*a+-1*b)
abbrev aVR(m0 a b:ℤ):Prop:=0<=m0-(16)\/0<=(12)-a+b
abbrev aid(m0 a b c:ℤ):Prop:=0<=m0+3*a+2*b-c
abbrev ba5(m0 a b:ℤ):Prop:=0<=-m0-2*a+b\/0<=-4+m0+2*a-b
abbrev c42(m0 a b c d e:ℤ):Prop:=(0<=(-1)*m0\/0<=2*a+4*b+2*c+d+-1*m0+-1*e)
abbrev aKz(m0 b c d e f g h j k a:ℤ):Prop:=0<=7*m0-b-7*c+2*d+3*e-f-g+23*h-8*j+k+a
abbrev a3E(m0 a:ℤ):Prop:=0<=-m0+2*a\/0<=-4+m0-2*a
abbrev gL9(m0 a b c d e:ℤ):Prop:=0<=4+4*m0-a+b-4*c+2*d+4*e\/0<=-8-4*m0+a-b+4*c-2*d-4*e
abbrev eUE(m0:ℤ):Prop:=(0<=20+-1*m0\/0<=-21+m0)
abbrev bTR(m0 a:ℤ):Prop:=0<=-3+m0+-4*a
abbrev khl(m0 a b c d e f g h j:ℤ):Prop:=0<=-23+-4*m0+4*a+-7*b+-2*c+-2*d+96*e+-80*f+-2*g+-1*h+-4*j
abbrev khm(m0 a b c d e f g h j:ℤ):Prop:=0<=-29+-4*m0+4*a+-7*b+-2*c+-2*d+96*e+-80*f+-2*g+-1*h+-4*j
abbrev khu(m0 a b c d e f g h j:ℤ):Prop:=0<=-33+-4*m0+4*a+-7*b+-2*c+-2*d+96*e+-80*f+-2*g+-1*h+-4*j
abbrev khv(m0 a b c d e f g h j:ℤ):Prop:=0<=-31+-4*m0+4*a+-7*b+-2*c+-2*d+96*e+-80*f+-2*g+-1*h+-4*j
abbrev cDO(m0 a b c d e:ℤ):Prop:=0<=2*m0+4*a-3*b\/0<=m0+2*a-b-c-d-2*e/\0 <=-m0-2*a+b+c+d+2*e
abbrev c46(m0 b c d a e f g:ℤ):Prop:=(0<=2*m0+b+c+-2*d+2*a\/0<=2*m0+-2*e+-1*f+g+2*a)
abbrev khw(m0 a b c d e f g:ℤ):Prop:=(0<=-1+-1*m0+8*a+4*b\/0<=(-1)*m0+4*a+2*b+4*c+2*d+-4*e+-2*f+-1*g)
abbrev aGT(m0 a b c d e f:ℤ):Prop:=0<=6*m0+2*a-b+20*c-d+3*e+4*f
abbrev dSc(m0 a:ℤ):Prop:=((m0+(2*(2*a)))>=(-(0:ℤ)))
abbrev c47(m0 a b c d e f g h:ℤ):Prop:=0<=12*m0+-4*a+-10*b+4*c+2*d+4*e+-2*f+g+2*h
abbrev bTV(m0 a b c d e:ℤ):Prop:=0<=m0-a+b+2*c-2*d+e/\0<=-m0+a-b-2*c+2*d-e
abbrev b6N(m0 a b c d e f g h j:ℤ):Prop:=(((((((((((7*m0)-(3*a))-(6*b))-c)+(2*d))+(24*e))+(3*f))-(2*g))+(2*h))+(2*j))>=0)
abbrev bTW(m0 e f g h j k l m n a b c d:ℤ):Prop:=21*m0-13*e-6*f+11*g+24*h-13*j-7*k+70*l+36*m-2*n+4*a+2*b+18*c+4*d<=-1
abbrev dSd(m0 a b c d e f g h:ℤ):Prop:=0<=(-1)*m0+-1*a+-1*b+2*c+d+e+32*f+g+32*h
abbrev khx(m0 a b e f c g d h j:ℤ):Prop:=(0<=m0+8*a+8*b+e+f+c+-16*g+d\/0<=8*a+8*b+-32*h+-1*j+c+d)
abbrev b6O(m0 a b:ℤ):Prop:=0<=-m0\/0<=-a/\0<=-b\/0<=-1+a/\0<=-1+b
abbrev a62(m0:ℤ):Prop:=0 <=-m0\/0 <=-1+m0
abbrev khy(m0 a b c d e:ℤ):Prop:=0<=4*m0-a+b-4*c+2*d+4*e\/0<=-4-4*m0+a-b+4*c-2*d-4*e
abbrev aTP(m0 a:ℤ):Prop:=0<=2+-2*m0+a
abbrev ba7(m0 a:ℤ):Prop:=0<=(m0+a)+0\/0<=-1-(m0+a)
abbrev b6P(m0 a b c d e:ℤ):Prop:=0<=15*m0+-20*a+2*b+6*c+2*d+2*e
abbrev khz(m0:ℤ):Prop:=(0<=25+-1*m0\/0<=-26+m0)
abbrev khA(m0 a:ℤ):Prop:=(0<=2+-1*m0+4*a\/0<=-3+m0+-4*a)
abbrev dSe(m0 a:ℤ):Prop:=((((2*(1:ℤ))+(4*m0))=0)\/((2*a)=0))
abbrev anw(m0 a b c d:ℤ):Prop:=0<=-2+m0+a+b+4*c+d
abbrev bLn(m0 a b:ℤ):Prop:=0<=(-1)*m0+-2*a+b
abbrev bjJ(m0 a:ℤ):Prop:=0<=(-16)*m0+a
abbrev bvY(m0 b c d e f g h j k a:ℤ):Prop:=0<=22*m0-9*b-10*c+9*d+14*e-12*f+69*g-30*h+j+4*k+4*a
abbrev aP2(m0:ℤ):Prop:=0<=1-m0\/0<=m0-2
abbrev khB(m0 a b c:ℤ):Prop:=(0<=-1+m0+-1*a+-1*b+c\/0<=(-1)*m0+a+b+-1*c)
abbrev khC(m0 a b c d e:ℤ):Prop:=(0<=m0+-1*a+-1*b\/0<=m0+-2*c+-1*d+-2*e+2*a+b)
abbrev bjK(m0:ℤ):Prop:=0<=-8-4*m0\/0<=4+4*m0
abbrev cDP(m0 a b c d e:ℤ):Prop:=0 <=-m0-2*a-2*b-2*c+2*d-2*e\/0 <=-4+m0+2*a+2*b+2*c-2*d+2*e
abbrev gMe(m0 a b c d:ℤ):Prop:=0<=-1+-1*m0+a+b+-1*c+-1*d
abbrev khD(m0 a b c:ℤ):Prop:=(0<=-2+m0+-1*a+-2*b+-3*c\/0<=1+-1*m0+a+2*b+3*c)
abbrev aP3(m0 a b:ℤ):Prop:=0<=m0+-2*a+b
abbrev bvZ(m0:ℤ):Prop:=0<=(0)-(m0)\/0<=(m0)-(1)
abbrev khE(m0 b c d e f g h j k a:ℤ):Prop:=0<=76*m0+-12*b+-10*c+-44*d+20*e+8*f+8*g+12*h+-1*j+-32*k+4*a
abbrev aP4(m0 a b:ℤ):Prop:=0<=-m0\/0<=a-2*m0+b
abbrev bv0(m0 a:ℤ):Prop:=0<=(16)-(m0-a)\/0<=(m0-a)-(32)
abbrev bv1(m0 a b:ℤ):Prop:=0<=6-(m0-a-b)\/0<=(m0-a-b)-(8)
abbrev bv2(m0 b a c d e f g:ℤ):Prop:=0<=m0+2*b+a-1\/0<=c+m0+3*a-2*d+2*e+2*f-4*g
abbrev eUI(m0 a b c d e f g:ℤ):Prop:=0<=24+7*m0+-3*a+-6*b+-1*c+2*d+3*e+-2*f+2*g
abbrev khF(m0 a b e f c g d h j:ℤ):Prop:=(0<=-8+m0+8*a+8*b+e+f+c+-16*g+d\/0<=8*a+8*b+-32*h+-1*j+c+d)
abbrev a0D(m0 a:ℤ):Prop:=((2*m0)>=((2*(a+0))-0))
abbrev bLo(m0 a:ℤ):Prop:=((((2*((2*m0)+1))+1)-((2*a)+0))>=(-1))
abbrev bLp(m0 a:ℤ):Prop:=((((2*((2*m0)+1))+1)-((2*a)+1))>=(-1))
abbrev khG(m0:ℤ):Prop:=(0<=23+-1*m0\/0<=-24+m0)
abbrev dSf(m0 a b c d e f g:ℤ):Prop:=0<=7*m0+-3*a+-6*b+-1*c+2*d+3*e+-2*f+2*g
abbrev eUJ(m0 d a b e c f:ℤ):Prop:=0 <=-m0\/0<=d-1\/0 <=-a\/0<=a-2\/0<=1-b\/0 <=-e\/0<=c-2*f-1\/0<=c-b
abbrev aP5(m0 a:ℤ):Prop:=0<=2+-1*m0+a
abbrev khH(m0 a b c d e f g h j:ℤ):Prop:=0<=2*m0+2*a+b+-3*c+-96*d+e+-4*f+-2*g+-2*h+j
abbrev khI(m0 a b c d e f g:ℤ):Prop:=(0<=3+-1*m0+8*a+4*b\/0<=2+-1*m0+4*a+2*b+4*c+2*d+-4*e+-2*f+-1*g)
abbrev a60(m0 a:ℤ):Prop:=0<=2-(m0+a)\/0<=m0+a-4
abbrev gMd(m0 a b:ℤ):Prop:=(0<=(-1)*m0\/(0<=1+a+-1*m0\/0<=-1+-1*a+m0+2*b))
abbrev bfy(m0 a b c d e f g:ℤ):Prop:=0<=2+2*m0+4*a-2*b+2*c+4*d+8*e-2*f-g
abbrev a3G(m0 a b:ℤ):Prop:=0<=m0-(16)\/0<=(8)-a+b
abbrev cjO(m0 a b c d e:ℤ):Prop:=2*m0<=a+2*b-c-2*d-4*e/\a+2*b-c-2*d-4*e<=2*m0
abbrev a61(m0 a b c:ℤ):Prop:=0<=m0-a+b-c\/0<=-2-m0+a-b+c
abbrev c45(m0 a b c d:ℤ):Prop:=(0<=m0+-1*a+-1*b\/0<=(-1)*m0+a+c+2*d)
abbrev khs(m0 a b:ℤ):Prop:=(0<=-1+-1*m0+a+-1*b\/0<=m0+-1*a+b)
abbrev kht(m0 a b c d e f g h:ℤ):Prop:=(0<=2*m0+a+2*b+-3*c+-2*d\/0<=2*m0+a+2*b+-2*c+-1*d+-2*e+-1*f+-2*g+-16*h)
abbrev bTU(m0 a b c d e f:ℤ):Prop:=0<=-1+-2*m0+a+-1*b+-2*c+-1*d+-2*e+-1*f
abbrev khK(m0 a b c d e f g h:ℤ):Prop:=(0<=2*m0+a+2*b+-3*c+-2*d\/0<=2*m0+a+2*b+-2*c+-1*d+-2*e+-1*f+-2*g+-64*h)
abbrev khL(m0 a:ℤ):Prop:=(0<=-2+-3*m0+2*a\/0<=1+3*m0+-2*a)
abbrev gMg(m0 a:ℤ):Prop:=0<=8+-1*m0+16*a
abbrev aTQ(m0 b c d e f g h j k a:ℤ):Prop:=0<=4*m0-2*b-c+d+e-f-4*g+17*h-8*j+k+4*a
abbrev bLs(m0:ℤ):Prop:=0 <=-(m0)+(0)\/0<=(m0)-(1)
abbrev khM(m0 a b c d e f g:ℤ):Prop:=(0<=-2+m0+a+-1*b+-1*c\/0<=m0+a+-1*b+-2*d+-1*e+-2*f+-64*g)
abbrev bv3(m0:ℤ):Prop:=0<=-(m0)+(0)\/0<=(m0)-(4)
abbrev atO(m0 a:ℤ):Prop:=0<=(m0-a)-(4)
abbrev c49(m0 a b c d e f g:ℤ):Prop:=(0<=2*m0+a+-1*b+c+d+-2*e\/0<=2*m0+a+-1*b+-2*f+-2*g)
abbrev gMh(m0 a b c d:ℤ):Prop:=0<=8-4*m0+4*a-b-4*c+d\/0<=-12+4*m0-4*a+b+4*c-d
abbrev bfA(m0 a b:ℤ):Prop:=0<=-8-m0+a+b\/0<=m0-a-b
abbrev bfB(m0:ℤ):Prop:=0<=-(m0)\/0<=(m0)-8
abbrev ba8(m0:ℤ):Prop:=0<=-4*m0\/0<=-4+4*m0
abbrev b6Q(m0 a b c d e:ℤ):Prop:=(0<=(-1)*m0\/0<=1+2*a+4*b+2*c+d+-1*m0+-1*e)
abbrev gMi(m0:ℤ):Prop:=(0<=-5+-1*m0\/0<=4+m0)
abbrev bfC(m0 a b:ℤ):Prop:=0<=-m0+a+b\/0<=-8+m0-a-b
abbrev khN(m0 a b c d e f g:ℤ):Prop:=(0<=(-1)*m0+8*a+4*b\/0<=(-1)*m0+4*a+2*b+4*c+2*d+-4*e+-2*f+-1*g)
abbrev bLt(m0 a:ℤ):Prop:=((((2*((2*m0)+0))+0)-((2*a)+0))>=0)
abbrev bLu(m0 a:ℤ):Prop:=((((2*((2*m0)+0))+0)-((2*a)+1))>=0)
abbrev bLv(m0 a:ℤ):Prop:=((((2*((2*m0)+1))+1)-((2*a)+1))>=0)
abbrev cjP(m0 a b c d e f g h:ℤ):Prop:=0<=38*m0+-21*a+-43*b+-10*c+24*d+34*e+38*f+-31*g+32*h
abbrev cDS(m0 a b c e d f g h:ℤ):Prop:=0<=m0+a-b+c-e+2*d\/0<=2+2*m0+4*a-2*b+2*f+4*c-2*g-h+8*d
abbrev c5a(m0 a b:ℤ):Prop:=(0<=m0+-1*a\/0<=-2+m0+-2*b)
abbrev gMj(m0 a b:ℤ):Prop:=0<=4+m0-a+b\/0<=-8-m0+a-b
abbrev bTX(m0 a b:ℤ):Prop:=0<=-m0-2*a+2*b\/0<=-4+m0+2*a-2*b
abbrev bpk(m0 a b:ℤ):Prop:=0<=-m0-a-b\/0<=-2+m0+a+b
abbrev khO(m0 a b:ℤ):Prop:=(0<=-1+-2*m0+-1*a+32*b\/0<=-1+2*m0+a+-32*b)
abbrev bpl(m0 a b c d:ℤ):Prop:=0<=2*m0+a+b\/0<=2*m0+a-c+d
abbrev khP(m0 a:ℤ):Prop:=0<=3+-1*m0+4*a
abbrev bpm(m0 a b:ℤ):Prop:=0<=m0-(4)\/0<=(2)-a+b
abbrev khQ(m0 a b c d:ℤ):Prop:=0<=1+4*m0+2*a+b+-2*c+-1*d
abbrev bC1(m0:ℤ):Prop:=0<=-(m0)+(0)\/0<=(m0)-(8)
abbrev gMk(m0 a b c:ℤ):Prop:=(0<=(-1)*m0+2*a+b\/0<=(-1)*m0+c)
abbrev khR(m0 a b:ℤ):Prop:=((((0:ℤ)+((2*m0)+a))+(2*b))>=0)
abbrev cjQ(m0 a b c d e:ℤ):Prop:=0<=m0+2*a-b-c-d-2*e/\0<=-m0-2*a+b+c+d+2*e
abbrev cjR(m0 a:ℤ):Prop:=0<=-3+m0+-1*a
abbrev bC2(m0 a b c d:ℤ):Prop:=(((m0+a)=(b+c))\/(d=(max 0 (-(min (m0+a) (b+c))))))
abbrev bv4(m0 a b c:ℤ):Prop:=(((((((2*m0)+1)+0)+a)-(32*b))=0)/\(c=0))
abbrev gMl(m0:ℤ):Prop:=(0<=19+-1*m0\/0<=-20+m0)
abbrev khS(m0:ℤ):Prop:=(0<=29+-1*m0\/0<=-30+m0)
abbrev bTY(m0 a b:ℤ):Prop:=(((2*m0)+0)<=(2*(((2*a)+0)+(2*b))))
abbrev bLw(m0 a b:ℤ):Prop:=(((2*m0)+1)<=(2*(((2*a)+0)+(2*b))))
abbrev khT(m0 a b:ℤ):Prop:=(0<=-1+m0+-1*a+b\/0<=(-1)*m0+a+-1*b)
abbrev khU(m0 a b c d e:ℤ):Prop:=(0<=2*m0+2*a+-32*b+-2*c+-1*d+2*e\/(0<=1+2*m0+a+-32*b\/0<=-1+-2*c+-1*d+2*e+a))
abbrev khV(m0 a b c d e f g h j:ℤ):Prop:=0<=2+2*m0+2*a+b+-4*c+-2*d+-3*e+-96*f+g+-2*h+j
abbrev a3H(m0 a b c d e f:ℤ):Prop:=0<=3*m0+a-2*b+3*c+10*d-3*e+4*f
abbrev dSh(m0 a b c:ℤ):Prop:=0<=-4+2*m0+-1*a+2*b+4*c
abbrev cjS(m0 a b c d:ℤ):Prop:=0<=32+-2*m0+-1*a+2*b+2*c+64*d
abbrev axd(m0 a b c d e f:ℤ):Prop:=0<=3*m0-2*a+b+c+d+8*e+f
abbrev bpn(m0 a b:ℤ):Prop:=0<=(-1)*m0+a+4*b
abbrev bLq(m0 a:ℤ):Prop:=0<=1+m0+-4*a
abbrev khJ(m0 b c d e f g h j k a:ℤ):Prop:=0<=12+8*m0+-2*b+c+-5*d+2*e+4*f+2*g+-1*h+-32*j+2*k+4*a
abbrev gMf(m0 a:ℤ):Prop:=0<=28-m0-2*a\/0<=-32+m0+2*a
abbrev bLr(m0:ℤ):Prop:=0<=(-1)-(m0)\/0<=(m0)-(0)
abbrev dSg(m0 a b d c e f:ℤ):Prop:=0<=m0+3*a-b\/0<=4*a-d+4*c-b\/0<=2*m0-2*e+2*a+2*c-b-f
abbrev c48(m0:ℤ):Prop:=0<=(-8)-(m0)\/0<=(m0)-(-4)
abbrev a0E(m0 a b c:ℤ):Prop:=0<=-m0\/0<=a+2*b-m0-c
abbrev bfz(m0 a b c d e f:ℤ):Prop:=0<=9*m0-12*a+2*b+4*c-2*d+30*e+2*f
abbrev cDQ(m0 a b c:ℤ):Prop:=0<=m0-2*a-4*b-2*c\/0 <=-4-m0+2*a+4*b+2*c
abbrev cDR(m0 a:ℤ):Prop:=0<=(0)-(2*m0+2*a)\/0<=(2*m0+2*a)-(2)
abbrev gMn(m0 a b c d e f g:ℤ):Prop:=0<=7*m0+-3*a+-6*b+3*c+2*d+3*e+-2*f+2*g
abbrev dSi(m0 a b:ℤ):Prop:=(0<=m0+-1*a\/0<=-1+m0+-1*b)
abbrev cDU(m0 a b:ℤ):Prop:=(0<=(-1)*m0\/0<=-1+-1*m0+a+b)
abbrev dSj(m0 a b:ℤ):Prop:=0<=-1+-2*m0+-1*a+32*b
abbrev bLx(m0 b c a d e f:ℤ):Prop:=(0<=m0+-2*b+c+a\/0<=(-1)*d+m0+e+-2*f+a)
abbrev cDV(m0 a b c d:ℤ):Prop:=2*m0<=a+4*b-2*c-4*d/\a+4*b-2*c-4*d<=2*m0
abbrev bjN(m0 a b:ℤ):Prop:=0<=-2-m0-a-b\/0<=m0+a+b
abbrev eUK(m0 a b:ℤ):Prop:=0<=(-1)*m0+-1*a+b
abbrev dSk(m0 a b c:ℤ):Prop:=0<=-4+m0-a-b+c\/0<=-m0+a+b-c
abbrev khW(m0 a b c d e:ℤ):Prop:=(0<=2+2*m0+2*a+-32*b+-2*c+-1*d+2*e\/(0<=1+2*m0+a+-32*b\/0<=1+2*m0+a+-32*b))
abbrev khX(m0 a b c d e:ℤ):Prop:=(0<=2+2*m0+2*a+-32*b+-2*c+-1*d+2*e\/(0<=2+2*m0+a+-32*b\/0<=2+2*m0+a+-32*b))
abbrev eUL(m0 a b:ℤ):Prop:=0<=-(m0+-1*(a-b))+(0)\/0<=(m0+-1*(a-b))-(8)
abbrev eUM(m0:ℤ):Prop:=(0<=41+-1*m0\/0<=-42+m0)
abbrev bC3(m0 a:ℤ):Prop:=(0<=(-1)*m0\/0<=1+-1*m0+a)
abbrev bT0(m0 a b:ℤ):Prop:=0<=m0+-1*a+-16*b
abbrev dSl(m0:ℤ):Prop:=(0<=30+-1*m0\/0<=-31+m0)
abbrev eUN(m0 a b c:ℤ):Prop:=(0<=-1+m0+-2*a+-4*b\/0<=m0+-2*a+-4*c)
abbrev khY(m0 a b c:ℤ):Prop:=((m0+(2*(min a ((2*(0:ℤ))+(4*b)))))<=((2*c)-m0))
abbrev eUO(m0:ℤ):Prop:=(0<=26+-1*m0\/0<=-27+m0)
abbrev khZ(m0:ℤ):Prop:=(0<=-6+-1*m0\/0<=5+m0)
abbrev eUP(m0:ℤ):Prop:=(0<=32+-1*m0\/0<=-33+m0)
abbrev bfD(m0 a b c d:ℤ):Prop:=0<=(-6)*m0+-3*a+4*b+2*c+4*d
abbrev cjU(m0 a b c d e:ℤ):Prop:=m0<=a+2*b+c-d-2*e/\a+2*b+c-d-2*e<=m0
abbrev bfE(m0 a b c d e f g h:ℤ):Prop:=0<=12*m0-a-6*b+4*c-d-e+40*f-3*g+4*h
abbrev c5d(m0 a b:ℤ):Prop:=(0<=(-1)*m0\/(0<=-2+m0\/(0<=-3+-1*a\/(0<=1+a\/0<=b))))
abbrev kh0(m0 a b c d e f g:ℤ):Prop:=0<=14*m0+-6*a+-1*b+-6*c+6*d+-2*e+-16*f+2*g
abbrev ae8(m0 a b c d e:ℤ):Prop:=0<=m0+a-b+c-d+2*e
abbrev cDW(m0 a b c:ℤ):Prop:=0 <=-m0-2*a-4*b-2*c\/0 <=-4+m0+2*a+4*b+2*c
abbrev kh1(m0 d a b c e f:ℤ):Prop:=(0<=(-1)*m0+-1*d+-1*a+-1*b+-1*c\/0<=(-1)*m0+-1*a+-1*b+-8*e+-1*c+-1*f)
abbrev gMo(m0 a b c d e f g h j:ℤ):Prop:=(m0=(max (((2*a)+b)+(3*c)) (max (((4*((2*d)+e))+(4*c))-f) ((((2*((2*d)+e))+((2*a)+b))+(2*c))-(((2*((2*g)+h))+j)-((2*a)+b))))))
abbrev dSm(m0 a b c d e f:ℤ):Prop:=0<=5*m0+-2*a+-4*b+c+2*d+2*e+2*f
abbrev kh2(m0 a b c d e:ℤ):Prop:=0<=m0+-4*a+-2*b+2*c+d+2*e
abbrev eUQ(m0 a b c d e:ℤ):Prop:=0<=16+-1*m0+-1*a+2*b+c+d+32*e
abbrev aTR(m0 a b c d e:ℤ):Prop:=0<=m0+2*a-2*b+2*c-2*d-2*e
abbrev gMp(m0 a:ℤ):Prop:=0<=32-m0-2*a\/0<=-36+m0+2*a
abbrev c5e(m0 a b c:ℤ):Prop:=0<=(-4)-(m0-1*a+b+c)\/0<=(m0-1*a+b+c)-(-2)
abbrev kh3(m0 a b c d e f g:ℤ):Prop:=0<=1+-1*m0+-1*a+b+2*c+d+2*e+64*f+2*g
abbrev kh4(m0 a b c d e:ℤ):Prop:=(0<=-1+-2*m0+-1*a+32*b\/(0<=-1+-2*m0+-1*a+32*b\/0<=1+-2*c+-1*d+2*e+a))
abbrev bLy(m0 a b c d e f g:ℤ):Prop:=0<=5*m0+-3*a+-6*b+3*c+8*d+6*e+-4*f+4*g
abbrev dSn(m0 a b c d:ℤ):Prop:=0<=m0+-1*a+-1*b+c+d
abbrev kh5(m0 a b c d:ℤ):Prop:=0<=2*m0+2*a+-1*b+-2*c+-2*d
abbrev dSo(m0 a b c d e:ℤ):Prop:=0<=-1+-1*m0+2*a+-2*b+-1*c+32*d+2*e
abbrev c5f(m0 a b c:ℤ):Prop:=0<=(-2)-(m0-1*a+b+c)\/0<=(m0-1*a+b+c)-(0)
abbrev c5g(m0 a b c:ℤ):Prop:=0<=(-2)-(2*m0-1*a-1*b+c)\/0<=(2*m0-1*a-1*b+c)-(0)
abbrev kh6(m0 a b c d e:ℤ):Prop:=(0<=-2+-2*m0+-1*a+32*b\/(0<=-2+-2*m0+-1*a+32*b\/0<=(-2)*c+-1*d+2*e+a))
abbrev dSp(m0 a b c d e f:ℤ):Prop:=0<=-m0+3*a+b\/0<=-m0+4*c+4*a-d\/0<=-m0+2*c+2*b+2*a-3*e+2*f
abbrev bjL(m0 a:ℤ):Prop:=0<=-m0+a\/0<=-8+m0-a
abbrev gMm(m0 a b:ℤ):Prop:=0<=8+m0-a+b\/0<=-12-m0+a-b
abbrev aBm(m0 a:ℤ):Prop:=0<=(m0-a)-(8)
abbrev cjT(m0 a b:ℤ):Prop:=0<=(-8)-(m0-a-b)\/0<=(m0-a-b)-(0)
abbrev bjM(m0 a b:ℤ):Prop:=0<=m0-(8)\/0<=(4)-a+b
abbrev c5b(m0 b a c d e f g:ℤ):Prop:=0<=m0+2*b+a-2\/0<=m0+2*b+a-1\/0<=c+m0+3*a-2*d+2*e+2*f-4*g
abbrev bTZ(m0 b c a d:ℤ):Prop:=(0<=(-1)*m0+-1*b+2*c+4*a\/0<=(-1)*d+a)
abbrev cDT(m0 a b c d e f g h:ℤ):Prop:=0<=130+38*m0+-21*a+-43*b+-10*c+24*d+34*e+38*f+-31*g+32*h
abbrev c5c(m0 a b c d e f g h:ℤ):Prop:=0<=122+38*m0+-21*a+-43*b+-10*c+24*d+34*e+38*f+-31*g+32*h
abbrev b6R(m0:ℤ):Prop:=0<=(-1)-(m0)\/0<=(m0)-(0)
abbrev bC4(m0 a b:ℤ):Prop:=0<=1+m0+-1*a+-1*b
abbrev dSq(m0:ℤ):Prop:=(((2*(1:ℤ))+(4*m0))>=0)
abbrev eUR(m0 b c a d e f g:ℤ):Prop:=(0<=m0+b+-2*c+a\/0<=(-1)*d+e+f+-2*g+a)
abbrev bT1(m0:ℤ):Prop:=0<=(-3)-(m0)\/0<=(m0)-(-2)
abbrev bT2(m0 a:ℤ):Prop:=0<=(6)-(m0-a)\/0<=(m0-a)-(8)
abbrev eUS(m0 a b c d:ℤ):Prop:=(0<=-1+m0+a+-2*b+-4*c\/0<=m0+a+-2*b+-4*d)
abbrev gMs(m0:ℤ):Prop:=(0<=28+-1*m0\/0<=-29+m0)
abbrev kib(m0 a b:ℤ):Prop:=(0<=1+-1*m0+a+4*b\/0<=-2+m0+-1*a+-4*b)
abbrev kic(m0 a b:ℤ):Prop:=(0<=2+-1*m0+a+4*b\/0<=-3+m0+-1*a+-4*b)
abbrev bv5(m0 a:ℤ):Prop:=0<=-m0-a\/0<=-4+m0+a
abbrev bC5(m0:ℤ):Prop:=0<=(m0)\/0<=-(m0)-8
abbrev eUT(m0:ℤ):Prop:=(0<=-7+-1*m0\/0<=6+m0)
abbrev cjV(m0 a b:ℤ):Prop:=0<=(0)-(m0+2*a+b)\/0<=(m0+2*a+b)-(2)
abbrev eUU(m0:ℤ):Prop:=(0<=34+-1*m0\/0<=-35+m0)
abbrev b6S(m0 a b c d:ℤ):Prop:=0<=-m0+a+b-c-d\/0<=-4+m0-a-b+c+d
abbrev dSr(m0 a:ℤ):Prop:=0<=-(m0-a+-2*(m0))+(-4)\/0<=(m0-a+-2*(m0))-(0)
abbrev bv6(m0 a b:ℤ):Prop:=0<=15+-1*m0+a+16*b
abbrev kid(m0 a b c d e f g h:ℤ):Prop:=(0<=(-1)*m0\/0<=(-1)*m0+-2*a+-1*b+2*c+-1*d+-1*e+-1*f+2*g+h)
abbrev cjW(m0 a:ℤ):Prop:=0<=(-1)-(m0-a)\/0<=(m0-a)-(0)
abbrev bC6(m0:ℤ):Prop:=0<=(m0)+2\/0<=-3-(m0)
abbrev bT3(m0 a b c d:ℤ):Prop:=0<=-1+m0+-2*a+-2*b+-2*c+-3*d
abbrev aJg(m0 a b c:ℤ):Prop:=0<=-m0-2*a-2*b-4*c
abbrev kie(m0 a:ℤ):Prop:=0<=(-1)-(m0+2*a)\/0<=(m0+2*a)-(0)
abbrev bjP(m0 a b c d e:ℤ):Prop:=0<=-m0\/0<=a+2*b-c+4*m0+d-e
abbrev kif(m0 a b c d e f g h j:ℤ):Prop:=0<=-27+-4*m0+4*a+-7*b+-2*c+-2*d+96*e+-80*f+-2*g+-1*h+-4*j
abbrev dSs(m0 a b:ℤ):Prop:=0<=(0)-(m0-1*a+b)\/0<=(m0-1*a+b)-(4)
abbrev cjX(m0 a b c:ℤ):Prop:=0<=-4-2*m0+2*a-b+c\/0<=2*m0-2*a+b-c
abbrev kig(m0 b c d e f g h j k a:ℤ):Prop:=0<=21*m0+-4*b+-2*c+-12*d+4*e+4*f+4*g+3*h+-1*j+-32*k+2*a
abbrev aDf(m0 a b:ℤ):Prop:=((((-m0)-1)+a)<=(4*b))
abbrev cjY(m0 a b:ℤ):Prop:=(0<=m0+-1*a\/0<=-2+m0+-1*b)
abbrev kih(m0 a b c d e f g:ℤ):Prop:=(0<=(-1)*m0+2*a+b+2*c+64*d\/0<=(-1)*e+-1*f+g+2*a+b+2*c+64*d)
abbrev eUV(m0 a:ℤ):Prop:=(0<=2+-1*m0+2*a\/0<=-3+m0+-2*a)
abbrev kii(m0 a b:ℤ):Prop:=(0<=-2+m0+-1*a+-1*b\/0<=1+-1*m0+a+b)
abbrev bT4(m0:ℤ):Prop:=0<=(0)-(m0)\/0<=(m0)-(1)
abbrev adJ(m0 a b:ℤ):Prop:=(m0=(a+(2*b)))
abbrev kij(m0 a b c d e f g h:ℤ):Prop:=(0<=2*m0+a+2*b+-3*c+-2*d\/0<=1+-2*m0+-1*a+-2*b+2*c+d+2*e+f+2*g+64*h)
abbrev dSt(m0 a b c d e:ℤ):Prop:=0 <=-m0-2*a-2*b-2*c-2*d-e\/0 <=-2+m0+2*a+2*b+2*c+2*d+e
abbrev kik(m0 a b c d e:ℤ):Prop:=(0<=m0+-1*a+-1*b+-2*c\/0<=-2+m0+-1*a+-4*d+-1*e)
abbrev kil(m0 a b c d e f g h j:ℤ):Prop:=0<=209+148*m0+-16*a+-2*b+-92*c+48*d+50*e+50*f+-3*g+-96*h+25*j
abbrev a63(m0 a b:ℤ):Prop:=0<=(-1*m0+a+8*b)-(0)
abbrev bC7(m0 a:ℤ):Prop:=0<=4-(m0+a)\/0<=m0+a-6
abbrev aFI(m0 a b:ℤ):Prop:=0<=(0)-(m0-a-b)
abbrev cDX(m0 a b c d:ℤ):Prop:=0<=m0+3*a+2*b-c\/0<=4*a-d+4*b-c
abbrev cDY(m0 a b c:ℤ):Prop:=0 <=-m0+2*a+b+c\/0 <=-2+m0-2*a-b-c
abbrev c5h(m0 a b c d e:ℤ):Prop:=0 <=-m0\/0<=a-4*b-4*m0\/0 <=-c+2*d-4*e-4*m0
abbrev c5i(m0 d a e b c f:ℤ):Prop:=0<=1-m0+d+a-2*e-1\/0<=b-c\/0<=2*a+f-b-2*c
abbrev c5j(m0 a b:ℤ):Prop:=0<=(4)-(m0-1*a+b)\/0<=(m0-1*a+b)-(6)
abbrev a64(m0 a b:ℤ):Prop:=0<=(m0-1*a+b)-(4)
abbrev b6T(m0:ℤ):Prop:=0<=(-5)-(m0)\/0<=(m0)-(-4)
abbrev cjZ(m0 a b c d:ℤ):Prop:=0<=2*m0-a\/0<=2*b-c-2*d+2*m0-a
abbrev dSu(m0 a b:ℤ):Prop:=0<=(0)-(-2*m0+2*a-2*b)\/0<=(-2*m0+2*a-2*b)-(2)
abbrev kh7(m0:ℤ):Prop:=(0<=35+-1*m0\/0<=-36+m0)
abbrev kh8(m0 a b:ℤ):Prop:=0<=-4-4*m0+4*a-b\/0<=4*m0-4*a+b
abbrev kh9(m0 a b:ℤ):Prop:=0<=-4-3*m0+3*a-b\/0<=3*m0-3*a+b
abbrev bjO(m0 a b:ℤ):Prop:=0<=m0+2*a-6\/0<=4-b
abbrev gMq(m0:ℤ):Prop:=(0<=31+-1*m0\/0<=-32+m0)
abbrev kia(m0 a:ℤ):Prop:=(0<=3+-1*m0+8*a\/0<=-4+m0+-8*a)
abbrev gMr(m0 a b c:ℤ):Prop:=(0<=-1+-1*m0+-1*a+b+c\/0<=m0+a+-1*b+-1*c)
abbrev c5l(m0 a b:ℤ):Prop:=(0<=-1+-1*m0\/(0<=-1+m0\/0<=1+-1*a+b))
abbrev cD0(m0 a b c:ℤ):Prop:=0 <=-m0\/0 <=-a\/0<=b-2*c-1
abbrev cD1(m0 a b c:ℤ):Prop:=0 <=-m0\/0<=a-1\/0 <=-b+2*c
abbrev cD2(m0 a:ℤ):Prop:=0<=(0)-(m0-a)\/0<=(m0-a)-(16)
abbrev cD3(m0:ℤ):Prop:=0<=(0)-(m0)\/0<=(m0)-(2)
abbrev cD4(m0 a b:ℤ):Prop:=0<=m0+-1*a+4*b
abbrev av7(m0 a b:ℤ):Prop:=(((m0+a)+(3*b))>=0)
abbrev kin(m0 a:ℤ):Prop:=(0<=(-1)*m0\/0<=a)
abbrev cj0(m0 a b c d e f g:ℤ):Prop:=0<=21*m0+-8*a+-22*b+5*c+16*d+10*e+-12*f+13*g
abbrev eUW(m0 a b c d e f g:ℤ):Prop:=0<=-4*m0-a+b+4*c-d-4*e+f-g\/0<=-4+4*m0+a-b-4*c+d+4*e-f+g
abbrev b6W(m0 a:ℤ):Prop:=0<=-2-(m0-a)\/0<=(m0-a)-(0)
abbrev b6X(m0 a b:ℤ):Prop:=0<=(m0-a+b)-0\/0<=-2-(m0-a+b)
abbrev kip(m0 a b c d e f:ℤ):Prop:=(0<=m0+-32*a+-1*b\/0<=c+d+m0+e+f)
abbrev cj1(m0 a b:ℤ):Prop:=0 <=-m0\/0<=a-1\/0 <=-b
abbrev cD5(m0 a:ℤ):Prop:=0<=(-2)-(2*m0+a)\/0<=(2*m0+a)-(0)
abbrev kiq(m0 a:ℤ):Prop:=((((2*(0:ℤ))+(4*m0))=0)\/((2*a)=0))
abbrev eUX(m0 a b c d e f:ℤ):Prop:=(0<=(-1)*m0\/0<=(-2)*a+-1*b+2*c+d+2*e+64*f)
abbrev dSw(m0 a b:ℤ):Prop:=0<=(6)-(-1*m0+2*a+b)\/0<=(-1*m0+2*a+b)-(8)
abbrev kir(m0 a b c d e:ℤ):Prop:=0<=1+m0+-2*a+2*b+c+-32*d+-2*e
abbrev cD6(m0 a b d c e f:ℤ):Prop:=(0<=m0+a+b+-2*d+c\/0<=(-1)*a+e+b+-2*f+c)
abbrev bpo(m0 a b:ℤ):Prop:=0<=m0+2*a-4\/0<=2-b
abbrev cj2(m0 a:ℤ):Prop:=0<=-(m0-a)+(4)\/0<=(m0-a)-(8)
abbrev b6Y(m0 c a b d e:ℤ):Prop:=0<=m0+c+2*a+2*b\/0<=2*a+2*b-2*d-2*e
abbrev eUY(m0 a b:ℤ):Prop:=0<=-(m0-a-b+-2*(m0-a))+(-8)\/0<=(m0-a-b+-2*(m0-a))-(0)
abbrev cj3(m0 a b c d e:ℤ):Prop:=m0<=a+b+c-d-e/\a+b+c-d-e<=m0
abbrev kis(m0 a b c d e f g:ℤ):Prop:=0<=5*m0+-3*a+-3*b+4*c+6*d+-2*e+-16*f+2*g
abbrev bT6(m0 a b c:ℤ):Prop:=(((((((2*m0)+0)+0)+a)-(32*b))=0)/\(c=0))
abbrev eUZ(m0 a b c:ℤ):Prop:=0 <=-m0\/0 <=-a\/0 <=-2+a\/0<=1+b\/0<=c
abbrev eU0(m0 a b d c e f:ℤ):Prop:=0<=m0+3*a-b\/0<=4*a-d+4*c-b\/0<=2*c+2*m0+2*a-2*e-f-b
abbrev amR(m0 a b c:ℤ):Prop:=((m0+a)=((2*b)+c))
abbrev eU1(m0 a b:ℤ):Prop:=0<=m0+-16*a+-16*b
abbrev dSx(m0 a b c d e f g h:ℤ):Prop:=0<=21+38*m0+-21*a+-43*b+-10*c+24*d+34*e+38*f+-31*g+32*h
abbrev gMu(m0:ℤ):Prop:=(0<=-8+-1*m0\/0<=7+m0)
abbrev dSy(m0:ℤ):Prop:=(0<=-9+-1*m0\/0<=8+m0)
abbrev kit(m0 a b c d:ℤ):Prop:=(0<=-1+m0+-1*a+-1*b+-1*c+-1*d\/0<=(-1)*m0+a+b+c+d)
abbrev kiu(m0 a b:ℤ):Prop:=0<=(-2)*m0+-1*a+b
abbrev kiv(m0 a:ℤ):Prop:=0<=7+-1*m0+16*a
abbrev dSz(m0 a b:ℤ):Prop:=0<=1+2*m0+a+-32*b
abbrev bT7(m0 a b:ℤ):Prop:=0<=-4-m0+a+b\/0<=m0-a-b
abbrev kiw(m0:ℤ):Prop:=0<=(-7)-(m0)\/0<=(m0)-(-6)
abbrev kix(m0:ℤ):Prop:=(0<=37+-1*m0\/0<=-38+m0)
abbrev gMv(m0:ℤ):Prop:=(0<=33+-1*m0\/0<=-34+m0)
abbrev aEq(m0 a b:ℤ):Prop:=0<=2-m0-a+2*b
abbrev c5m(m0 a b c:ℤ):Prop:=0<=-m0-2*a+2*b-2*c\/0<=-4+m0+2*a-2*b+2*c
abbrev c5n(m0 a b c d e f:ℤ):Prop:=0<=-8+-2*m0+a+-1*b+-2*c+-1*d+-2*e+-1*f
abbrev kiy(m0 a:ℤ):Prop:=(0<=1+-2*m0+3*a\/0<=-2+2*m0+-3*a)
abbrev kiz(m0 a:ℤ):Prop:=(0<=-2+2*m0+-3*a\/0<=1+-2*m0+3*a)
abbrev gMw(m0 a b:ℤ):Prop:=(0<=4+-1*m0+a+8*b\/0<=-5+m0+-1*a+-8*b)
abbrev b6U(m0 a b c:ℤ):Prop:=0<=-2-m0+a+b+c\/0<=m0-a-b-c
abbrev bv7(m0 a b c d e:ℤ):Prop:=0<=2*m0+a+b\/0<=2*m0+c-d+e
abbrev c5k(m0 a b c:ℤ):Prop:=0<=m0-2*a-b-2*c\/0<=-4-m0+2*a+b+2*c
abbrev bv8(m0 a b:ℤ):Prop:=0<=(-2*m0+2*a+8*b)-(8)
abbrev cDZ(m0 a b:ℤ):Prop:=0<=-m0+2*a-2*b\/0<=-4+m0-2*a+2*b
abbrev dSv(m0 a b c:ℤ):Prop:=0<=(0)-(-1*m0+a-1*b+c)\/0<=(-1*m0+a-1*b+c)-(2)
abbrev bT5(m0 a b:ℤ):Prop:=0<=-2-m0-a+b\/0<=m0+a-b
abbrev b6V(m0 a b c:ℤ):Prop:=0<=m0+a+-2*b+c
abbrev kim(m0 b a c d:ℤ):Prop:=(0<=(-1)*m0+-2*b+-1*a+-8*c\/0<=-2+-1*m0+-4*d+-1*a)
abbrev gMt(m0 a b:ℤ):Prop:=(0<=(-1)*m0+a+2*b\/0<=-1+m0+-1*a+-2*b)
abbrev cj5(m0 a b:ℤ):Prop:=0<=-4-4*m0-a+b\/0<=4*m0+a-b
abbrev c5q(m0 a:ℤ):Prop:=0 <=-m0\/0<=m0-2\/0<=a-1
abbrev c5r(m0 a:ℤ):Prop:=0<=1-m0\/0<=m0-3\/0 <=-a
abbrev c5s(m0 a b c d e:ℤ):Prop:=0<=-m0\/0<=-4*m0+a-4*b\/0<=-4*m0+2*c-d-4*e
abbrev kiB(m0 a b c d:ℤ):Prop:=(0<=m0+-1*a\/0<=m0+-2*b+-1*c+-2*d)
abbrev bLz(m0 a b:ℤ):Prop:=0<=m0-a\/0<=m0-b
abbrev cD8(m0 a b:ℤ):Prop:=0<=-m0+2*a+2*b\/0<=-4+m0-2*a-2*b
abbrev kiC(m0 a b:ℤ):Prop:=(0<=2+-1*m0+a+b\/0<=-3+m0+-1*a+-1*b)
abbrev gMA(m0 a b:ℤ):Prop:=(0<=(-1)*m0+a+16*b\/0<=-1+m0+-1*a+-16*b)
abbrev dSA(m0 a b:ℤ):Prop:=0<=(0)-(-1*m0-1*a+b)\/0<=(-1*m0-1*a+b)-(2)
abbrev b6Z(m0 a:ℤ):Prop:=0<=-m0-3*a\/0<=-4+m0+3*a
abbrev cj6(m0 a b c:ℤ):Prop:=0<=m0-a-b+c\/0<=-4-m0+a+b-c
abbrev gMB(m0 a b:ℤ):Prop:=0<=7+-1*m0+a+8*b
abbrev kiD(m0 a b c d e f g h:ℤ):Prop:=0<=76*m0+-42*a+3*b+-43*c+34*d+76*e+-31*f+-248*g+32*h
abbrev cD9(m0 a b:ℤ):Prop:=0<=-4-m0+2*a-2*b\/0<=m0-2*a+2*b
abbrev cEa(m0 a:ℤ):Prop:=0 <=-m0-2*a\/0 <=-2+m0+2*a
abbrev c5t(m0 a:ℤ):Prop:=0 <=-(m0-a)+(2)\/0<=(m0-a)-(4)
abbrev bLA(m0 a:ℤ):Prop:=((2*m0)>=((2*(a+0))-2))
abbrev bLB(m0 a:ℤ):Prop:=((2*m0)>=((2*(a+1))-2))
abbrev eU2(m0 a b c d:ℤ):Prop:=0<=-4-m0+2*a-2*b+2*c+2*d\/0<=m0-2*a+2*b-2*c-2*d
abbrev eU3(m0 a b c:ℤ):Prop:=0<=-(m0-a+-2*(b-c))+(-4)\/0<=(m0-a+-2*(b-c))-(0)
abbrev kiE(m0 a b:ℤ):Prop:=(0<=-1+m0+a+-1*b\/0<=(-1)*m0+-1*a+b)
abbrev kiF(m0 a b c d e:ℤ):Prop:=0<=11+6*m0+-4*a+-4*b+-1*c+d+3*e
abbrev c5u(m0 a:ℤ):Prop:=0<=0-(m0)\/0<=m0-(2)\/0<=1-(a)
abbrev cEb(m0 a b c d:ℤ):Prop:=(0<=m0+a+-1*b+-1*c\/0<=m0+a+-1*d)
abbrev ba9(m0 a b c d e f:ℤ):Prop:=0<=2*m0-a+b-c+d+6*e+2*f
abbrev bT8(m0 a:ℤ):Prop:=0<=-2+m0-a\/0<=-m0+a
abbrev cj7(m0 a b c:ℤ):Prop:=0<=1+-1*m0+-1*a+-1*b+2*c
abbrev kiG(m0 a b c:ℤ):Prop:=(0<=(-1)*m0+-1*a+-1*b+2*c\/0<=-1+m0+a+b+-2*c)
abbrev kiH(m0 a b c:ℤ):Prop:=(0<=(-1)*m0\/0<=(-1)*m0+-1*a+-2*b+-2*c)
abbrev kiI(m0 a b c d e:ℤ):Prop:=(0<=m0+-1*a+-1*b+-8*c\/0<=-8+m0+-1*a+-16*d+-1*e)
abbrev eU4(m0 a b:ℤ):Prop:=0<=(-4)-(4*m0-1*a+b)\/0<=(4*m0-1*a+b)-(0)
abbrev kiJ(m0 a b:ℤ):Prop:=(0<=(-1)*m0+a+-1*b\/0<=-1+m0+-1*a+b)
abbrev c5v(m0 a b:ℤ):Prop:=0<=2*m0-2*a-2*b\/0<=-4-2*m0+2*a+2*b
abbrev aqY(m0 a b c d e:ℤ):Prop:=(m0=((((a+b)+c)-d)-e))
abbrev eU5(m0 a b c d:ℤ):Prop:=0<=-(m0-a+-1*(b-c-d))+(0)\/0<=(m0-a+-1*(b-c-d))-(8)
abbrev gMD(m0 b c d e a f:ℤ):Prop:=(0<=3*m0+-2*b+-4*c+-1*d+-1*e+4*a\/0<=m0+-2*f+4*a)
abbrev kiK(m0:ℤ):Prop:=(0<=39+-1*m0\/0<=-40+m0)
abbrev kiL(m0 a b c:ℤ):Prop:=(0<=m0+-1*a+b+-1*c\/0<=-1+-1*m0+a+-1*b+c)
abbrev gME(m0:ℤ):Prop:=(0<=43+-1*m0\/0<=-44+m0)
abbrev c5w(m0:ℤ):Prop:=0<=(4)-(m0)\/0<=(m0)-(6)
abbrev eU6(m0 b c a d e f g:ℤ):Prop:=(0<=m0+-2*b+c+a\/0<=(-1)*d+m0+e+-1*f+-2*g+a)
abbrev gMF(m0 a b c d e:ℤ):Prop:=0<=15+-1*m0+-1*a+2*b+c+d+32*e
abbrev c5x(m0 a b c d e f g:ℤ):Prop:=0<=19+5*m0+-3*a+-6*b+3*c+8*d+6*e+-4*f+4*g
abbrev bC8(m0 a b c d e:ℤ):Prop:=0<=(-1)*m0+a+b+c+-2*d+e
abbrev cj4(m0 a b:ℤ):Prop:=0<=-4-m0-a+b\/0<=m0+a-b
abbrev cD7(m0 a:ℤ):Prop:=0 <=-2-m0+a\/0<=m0-a
abbrev gMy(m0 a b:ℤ):Prop:=0<=(-2)*m0+-1*a+32*b
abbrev gMz(m0 a b c d:ℤ):Prop:=0<=1+m0+-1*a+-1*b+c+d
abbrev c5o(m0 a:ℤ):Prop:=0<=-(m0-a)+(0)\/0<=(m0-a)-(4)
abbrev c5p(m0 a:ℤ):Prop:=0<=(-1)-(m0-a)\/0<=(m0-a)-(0)
abbrev cEd(m0 a b:ℤ):Prop:=0<=-m0+a-2*b\/0<=-2+m0-a+2*b
abbrev c5z(m0 a b c d e f g:ℤ):Prop:=0<=2+5*m0+-3*a+-6*b+3*c+8*d+6*e+-4*f+4*g
abbrev gMI(m0 a b c d e f:ℤ):Prop:=0<=22+6*m0+-4*a+-2*b+11*c+-4*d+2*e+3*f
abbrev kiO(m0 a b c:ℤ):Prop:=(0<=m0+-1*a\/0<=m0+-1*b+-1*c)
abbrev gMJ(m0 a b:ℤ):Prop:=0<=3+-1*m0+a+4*b
abbrev gMK(m0 b c a d:ℤ):Prop:=(0<=1+-1*m0+-1*b+2*c+4*a\/0<=(-1)*d+a)
abbrev kiP(m0 a b c d e:ℤ):Prop:=0<=-1+-1*m0+2*a+b+2*c+64*d+2*e
abbrev aVS(m0 a:ℤ):Prop:=0<=(0)-(m0+a)
abbrev av8(m0 a b c d:ℤ):Prop:=0<=-m0-a-b-4*c-d
abbrev bUa(m0 a b c d:ℤ):Prop:=0<=-(m0-a+-1*(b-c-d))+(0)
abbrev a3I(m0 a b:ℤ):Prop:=0<=-4+m0+2*a+2*b
abbrev cj8(m0:ℤ):Prop:=0<=(m0)+1\/0<=-2-(m0)
abbrev cj9(m0 a:ℤ):Prop:=0<=-4-m0-3*a\/0<=m0+3*a
abbrev cka(m0 a b c:ℤ):Prop:=0<=1+m0+-1*a+b+c
abbrev kiQ(m0 a b c d e f:ℤ):Prop:=(0<=m0+-8*a+-1*b\/0<=c+d+m0+e+f)
abbrev aRX(m0 a:ℤ):Prop:=(m0=((16*a)+8))
abbrev kiR(m0 a b c d:ℤ):Prop:=0<=-1+2*m0+2*a+-1*b+-2*c+-2*d
abbrev kiS(m0 a b c d:ℤ):Prop:=0<=-2+-2*m0+2*a+-1*b+2*c+-2*d
abbrev kiT(m0 a b:ℤ):Prop:=(0<=-3+-2*m0+-1*a+32*b\/0<=1+2*m0+a+-32*b)
abbrev ckb(m0 a b:ℤ):Prop:=0<=m0+-4*a+-2*b
abbrev c5A(m0 a:ℤ):Prop:=0<=-(m0-a)+(8)\/0<=(m0-a)-(16)
abbrev kiU(m0 a b c:ℤ):Prop:=(0<=3+-1*m0+2*a+b\/0<=(-1)*m0+c)
abbrev c5B(m0 a b c:ℤ):Prop:=(0<=(-2)*m0+a+b\/0<=(-2)*c+a+b)
abbrev dSC(m0 a b c d e:ℤ):Prop:=0<=-8+m0-a+b-c+2*d+e\/0<=4-m0+a-b+c-2*d-e
abbrev eU7(m0 a b:ℤ):Prop:=0<=(-16)-(m0-a-b)\/0<=(m0-a-b)-(0)
abbrev dSD(m0 a b c d:ℤ):Prop:=0 <=-m0\/0 <=-m0-a-b\/0 <=-m0-c-d
abbrev kiV(m0 a b c d e f:ℤ):Prop:=(0<=(-1)*m0\/0<=1+-2*a+-1*b+2*c+d+2*e+64*f)
abbrev kiW(m0 b a c d:ℤ):Prop:=(0<=m0+-8*b+-1*a+-32*c\/0<=m0+-16*d+-1*a)
abbrev kiX(m0 a:ℤ):Prop:=(0<=-4+m0+-8*a\/0<=3+-1*m0+8*a)
abbrev kiY(m0 a b:ℤ):Prop:=(0<=3+-1*m0+a+8*b\/0<=-4+m0+-1*a+-8*b)
abbrev a3J(m0 a b c:ℤ):Prop:=((m0+(2*(min a b)))<=c)
abbrev kiZ(m0 a b:ℤ):Prop:=0<=1+-1*m0+-1*a+b
abbrev ki0(m0 a b:ℤ):Prop:=0<=2+-2*m0+-1*a+b
abbrev b7a(m0 a b c d e f:ℤ):Prop:=0<=6*m0+4*a+2*b-4*c+22*d-2*e+4*f
abbrev dSE(m0 a b:ℤ):Prop:=0<=-m0+4*a-b\/0<=-2+m0-4*a+b
abbrev cEe(m0 a b:ℤ):Prop:=0<=-m0-a+b\/0<=-4+m0+a-b
abbrev ki1(m0 a b c d:ℤ):Prop:=0<=1+-2*m0+2*a+-1*b+2*c+-2*d
abbrev ki2(m0 a b c d:ℤ):Prop:=0<=1+-2*m0+-2*a+b+2*c+2*d
abbrev ki3(m0 a b c d:ℤ):Prop:=0<=2+2*m0+2*a+-1*b+-2*c+-2*d
abbrev gML(m0 a b:ℤ):Prop:=(0<=1+-1*m0+a+8*b\/0<=-2+m0+-1*a+-8*b)
abbrev eU8(m0 a b:ℤ):Prop:=0<=2*m0+a+-32*b
abbrev ki4(m0 a:ℤ):Prop:=(0<=-3+-1*m0+a\/0<=2+m0+-1*a)
abbrev ki5(m0 a b:ℤ):Prop:=(0<=-5+m0+-1*a+-8*b\/0<=4+-1*m0+a+8*b)
abbrev aDg(m0 a b c:ℤ):Prop:=m0+2*min a b<=c
abbrev bUb(m0 a b c d e:ℤ):Prop:=0<=3*m0-4*a+2*b+2*c-4*d+12*e
abbrev dSF(m0 a:ℤ):Prop:=0<=(1)-(4*m0+a)\/0<=(4*m0+a)-(2)
abbrev dSG(m0 a b:ℤ):Prop:=0 <=-m0+a+5*b\/0 <=-2+m0-a-5*b
abbrev c5C(m0 a b c d:ℤ):Prop:=0<=-4-m0+a-b+c-d\/0<=m0-a+b-c+d
abbrev ki6(m0:ℤ):Prop:=(0<=27+-1*m0\/0<=-28+m0)
abbrev ki7(m0:ℤ):Prop:=(0<=69+-1*m0\/0<=-70+m0)
abbrev ki8(m0 a b c d e f:ℤ):Prop:=0<=10*m0+-4*a+-1*b+-4*c+2*d+4*e+2*f
abbrev dSB(m0:ℤ):Prop:=0<=(0)-(m0)\/0<=(m0)-(2)
abbrev cEc(m0 a b:ℤ):Prop:=0<=-m0+a+b\/0<=-2+m0-a-b
abbrev bT9(m0 a b c d e:ℤ):Prop:=0<=50+15*m0+-20*a+2*b+6*c+2*d+2*e
abbrev c5y(m0 a b c d e:ℤ):Prop:=0<=48+15*m0+-20*a+2*b+6*c+2*d+2*e
abbrev gMG(m0:ℤ):Prop:=(0<=46+-1*m0\/0<=-47+m0)
abbrev gMH(m0:ℤ):Prop:=(0<=49+-1*m0\/0<=-50+m0)
abbrev kiM(m0:ℤ):Prop:=(0<=64+-1*m0\/0<=-65+m0)
abbrev kiN(m0:ℤ):Prop:=(0<=40+-1*m0\/0<=-41+m0)
abbrev kja(m0:ℤ):Prop:=(0<=-11+-1*m0\/0<=10+m0)
abbrev eU9(m0 a b:ℤ):Prop:=0<=-m0\/0<=-a-b+2*m0/\0<=a+b-2*m0
abbrev ckc(m0 a:ℤ):Prop:=0<=m0-a\/0<=m0
abbrev dSJ(m0 a b:ℤ):Prop:=0 <=-m0\/0 <=-a\/0<=b-1
abbrev kjb(m0:ℤ):Prop:=(0<=-15+-1*m0\/0<=14+m0)
abbrev kjc(m0 a:ℤ):Prop:=0<=-9+m0+-16*a
abbrev eVa(m0 a:ℤ):Prop:=0<=1+2*m0+-1*a
abbrev gMO(m0 a b:ℤ):Prop:=(0<=(-1)*m0+-1*a+2*b\/0<=-1+m0+a+-2*b)
abbrev gMP(m0 a:ℤ):Prop:=0<=56-m0+2*a\/0<=-60+m0-2*a
abbrev gMQ(m0 a b:ℤ):Prop:=0<=m0+-1*a+-32*b
abbrev kjd(m0 a b:ℤ):Prop:=0<=m0+-1*a+-64*b
abbrev cEf(m0 a:ℤ):Prop:=0<=-4-3*m0-a\/0<=3*m0+a
abbrev eVb(m0 a b c:ℤ):Prop:=0<=-4+m0-2*a-b-2*c\/0<=-m0+2*a+b+2*c
abbrev a3K(m0 a:ℤ):Prop:=0<=(0)-(m0-a)
abbrev bUc(m0 a b:ℤ):Prop:=0<=m0-a\/0<=m0-b
abbrev dSK(m0 a:ℤ):Prop:=0<=0-(m0-a)\/0<=(m0-a)-(2)
abbrev dSL(m0 a:ℤ):Prop:=0<=(0)-(m0+a)\/0<=(m0+a)-(1)
abbrev eVc(m0 a b:ℤ):Prop:=0<=(0)-(m0-a-2*b)\/0<=(m0-a-2*b)-(2)
abbrev gMR(m0 a b:ℤ):Prop:=0<=-(m0-a+b)+(0)\/0<=(m0-a+b)-(8)
abbrev c5D(m0 a:ℤ):Prop:=0<=8-m0+2*a\/0<=-12+m0-2*a
abbrev kje(m0 a b c d e:ℤ):Prop:=0<=1+-1*m0+2*a+b+2*c+16*d+2*e
abbrev eVd(m0 a b c:ℤ):Prop:=(0<=m0+-4*a\/0<=b+m0+-2*c)
abbrev dSM(m0 a:ℤ):Prop:=0<=(-2)-(m0-a)\/0<=(m0-a)-(0)
abbrev dSN(m0 a b c:ℤ):Prop:=0<=-4+m0-a-2*b+c\/0<=-m0+a+2*b-c
abbrev b7b(m0 a b c:ℤ):Prop:=0<=(-1)*m0+a+b+c
abbrev gMS(m0 a b c:ℤ):Prop:=(0<=(-1)*m0\/0<=-1+-1*m0+2*a+b+c)
abbrev kjf(m0 a:ℤ):Prop:=0<=-8+m0+-16*a
abbrev c5E(m0 a:ℤ):Prop:=0<=-1+2*m0-a\/0<=-2*m0+a
abbrev dSO(m0 a:ℤ):Prop:=0<=4-m0-2*a\/0<=-8+m0+2*a
abbrev c5F(m0 a:ℤ):Prop:=0<=4-m0+2*a\/0<=-8+m0-2*a
abbrev gMT(m0 a:ℤ):Prop:=0<=(-4)*m0+a
abbrev kjg(m0 a b c d:ℤ):Prop:=0<=1+2*m0+2*a+-1*b+-2*c+-2*d
abbrev amS(m0 a b:ℤ):Prop:=(m0=((2*a)+b))
abbrev gMU(m0:ℤ):Prop:=(0<=102+-1*m0\/0<=-103+m0)
abbrev gMV(m0 a b:ℤ):Prop:=0<=1+m0+-1*a+-2*b
abbrev gMW(m0 a:ℤ):Prop:=(0<=(-1)*m0\/(0<=-2+m0\/0<=1+-1*a))
abbrev c5G(m0 a:ℤ):Prop:=0<=-m0-2*a\/0<=-1+m0+2*a
abbrev kjh(m0 a:ℤ):Prop:=0<=-1+m0+-1*a
abbrev c5H(m0 a:ℤ):Prop:=0<=-m0+2*a\/0<=-1+m0-2*a
abbrev eVe(m0 a b:ℤ):Prop:=0<=-12-m0+a+2*b\/0<=8+m0-a-2*b
abbrev bba(m0 a b c:ℤ):Prop:=0<=m0-2*a-2*b-2*c
abbrev cEg(m0 a:ℤ):Prop:=0<=m0-a\/0<=m0
abbrev cEh(m0 a b:ℤ):Prop:=0<=m0-a\/0<=m0-b
abbrev cEi(m0 a:ℤ):Prop:=0<=-2-m0-a\/0<=m0+a
abbrev gMX(m0 a b c:ℤ):Prop:=0<=1+m0+-2*a+-1*b+-1*c
abbrev kji(m0 a:ℤ):Prop:=(0<=1+3*m0+-2*a\/0<=-2+-3*m0+2*a)
abbrev kjj(m0 a b c d:ℤ):Prop:=0<=-1+-2*m0+-2*a+b+2*c+2*d
abbrev c5I(m0 a:ℤ):Prop:=0<=-3*m0-a\/0<=-4+3*m0+a
abbrev c5J(m0 a b:ℤ):Prop:=0<=-m0+a-b\/0<=-4+m0-a+b
abbrev am4(m0 a:ℤ):Prop:=(m0<=(2*a))
abbrev dSH(m0 a b:ℤ):Prop:=0<=-4+4*m0-a+b\/0<=-4*m0+a-b
abbrev dSI(m0 a:ℤ):Prop:=0<=-6*m0+2*a\/0<=-4+6*m0-2*a
abbrev ki9(m0:ℤ):Prop:=(0<=62+-1*m0\/0<=-63+m0)
abbrev gMM(m0:ℤ):Prop:=(0<=51+-1*m0\/0<=-52+m0)
abbrev gMN(m0:ℤ):Prop:=(0<=-27+-1*m0\/0<=26+m0)
abbrev gMY(m0:ℤ):Prop:=(0<=86+-1*m0\/0<=-87+m0)
abbrev kjk(m0:ℤ):Prop:=(0<=42+-1*m0\/0<=-43+m0)
abbrev kjl(m0:ℤ):Prop:=(0<=-18+-1*m0\/0<=17+m0)
abbrev kjm(m0:ℤ):Prop:=(0<=36+-1*m0\/0<=-37+m0)
abbrev eVf(m0:ℤ):Prop:=(0<=63+-1*m0\/0<=-64+m0)
abbrev c5K(m0 a:ℤ):Prop:=0 <=-m0\/0<=a+1-4*m0
abbrev cEj(m0 a:ℤ):Prop:=0 <=-m0\/0 <=-a
abbrev auy(m0 a b c d e:ℤ):Prop:=0<=m0-a+b-c+5*d+e
abbrev c5L(m0 a:ℤ):Prop:=0<=-4-5*m0+a\/0<=5*m0-a
abbrev gMZ(m0:ℤ):Prop:=(0<=48+-1*m0\/0<=-49+m0)
abbrev gM0(m0:ℤ):Prop:=(0<=58+-1*m0\/0<=-59+m0)
abbrev gM1(m0:ℤ):Prop:=(0<=92+-1*m0\/0<=-93+m0)
abbrev gM2(m0:ℤ):Prop:=(0<=44+-1*m0\/0<=-45+m0)
abbrev bC9(m0:ℤ):Prop:=(((2*m0)+0)<=0)
abbrev gM3(m0 a b:ℤ):Prop:=0<=-2+-2*m0+-1*a+32*b
abbrev c5M(m0 a b:ℤ):Prop:=0<=-4-m0+a-b\/0<=m0-a+b
abbrev bDa(m0:ℤ):Prop:=0<=-(m0)+(-1)
abbrev gM4(m0 a b:ℤ):Prop:=0<=(-2)*m0+-1*a+2*b
abbrev dSP(m0 a:ℤ):Prop:=0<=-2*m0-a\/0<=-1+2*m0+a
abbrev dSQ(m0 a:ℤ):Prop:=(0<=-1+m0\/0<=a)
abbrev c5N(m0 a:ℤ):Prop:=0 <=-m0\/0 <=-a
abbrev bUd(m0:ℤ):Prop:=0<=(m0)-(-4)
abbrev bLC(m0 a b:ℤ):Prop:=0<=3*m0+4*a-2*b
abbrev alD(m0 a b c:ℤ):Prop:=0<=-m0-a+b+c
abbrev ckd(m0 a:ℤ):Prop:=0<=-3+-1*m0+2*a
lemma Qh{a:ℤ}:acj a (((a)/2)):=by omega
lemma Qp{a b c:ℤ}(h:adJ a b c):acZ a b c:=by omega
lemma Vu{a:ℤ}:afv a (((a)/2)):=by omega
lemma om3{a:ℤ}(h:(a<=1)):axa a:=by omega
lemma om4{a b c:ℤ}(h:adJ a b c):ahR a b c:=by omega
lemma om5{a:ℤ}:aaJ a (((1+a)/2)):=by omega
lemma om6{a:ℤ}:bZV (((a)/2)):=by omega
lemma om7{a b c d:ℤ}(h:amR a b c d):arn a b c d:=by omega
lemma om8{a:ℤ}:bZV a:=by omega
lemma om9{a b c:ℤ}(h:amS a b c):alP a b c:=by omega
lemma adl{a b:ℤ}(h:am4 a b):aaJ a b:=by omega
lemma adQ{a b:ℤ}(h:(a=b)):acR a b:=by omega
lemma adX{a b:ℤ}(h:ao5 a b):avt a b:=by omega
lemma aet{a b:ℤ}(h:(a=b)):XW a b:=by omega
lemma aeu{a:ℤ}(h:(a<=1)):0<=1+-1*a:=by omega
lemma aeB{a b c:ℤ}:bZx ((max (0) (a-(((1+b)/2))-c))) a (((1+b)/2)) c:=by omega
lemma aeC{a b c:ℤ}:ahz ((max (0) (a-(((1+b)/2))-c))) (((1+((max (0) (a-(((1+b)/2))-c))))/2)):=by omega
lemma aeD{b c a d e f g:ℤ}(h:ao6 b c a d e f g):aoQ b c a d (((1+((max (0) (e-(((1+f)/2))-a))))/2)) g:=by omega
lemma aeI{a:ℤ}:bZa a:=by omega
lemma aeY{a b c d e f:ℤ}(h:aqY a b c d e f):awy a b c d e f:=by omega
lemma afi{a b c:ℤ}(h:amS a b c):bZEv a b c:=by omega
lemma afj{a b c d e f:ℤ}(h:ao8 a b c d e f):azA a b c d e f:=by omega
lemma af9{a b:ℤ}:ayG ((max (0) (2*a-b))) a b:=by omega
lemma aga{a b c d e f:ℤ}(h:ao8 a b c d e f):aPW a b c d e f:=by omega
lemma agt{a b:ℤ}:aKo a b (((a-b)/2)):=by omega
lemma agE{a b c d e f:ℤ}(h:asF a b c d e f):aHO a b c d e f:=by omega
lemma ahN{a b c d e f:ℤ}(h:asF a b c d e f):aw9 a b c d e f:=by omega
lemma aii{a:ℤ}(h:(a>=(-0))):0<=a:=by omega
lemma air{a b c:ℤ}:aMh ((max (0) (a-(((1+b)/2))-c))) a (((1+b)/2)) c:=by omega
lemma aiD{a b c:ℤ}(h:apY a b c):am1 c a b:=by omega
lemma aiL{a:ℤ}:ahz a (((1+a)/2)):=by omega
lemma aiX{a:ℤ}:aEp a (((a)/4)):=by omega
lemma aiY{a b c d:ℤ}(h:amR a b c d):aKu a b c d:=by omega
lemma aja{a b c:ℤ}:0<=((max (0) (a-(((1+b)/2))-c))):=by omega
lemma ajl{a b:ℤ}(h:anX a 0 b):ajH (((1+a)/2)) b:=by omega
lemma ajK{a b c d:ℤ}:aTI ((max (-a-b) (-c-d))) a b c d:=by omega
lemma ajL{a b d e c f g:ℤ}(h:((a>0)->((a<=(max ((-b)-d) ((-e)-c)))/\((4*a)<=(max (f-(4*b)) ((-g)-(4*c))))))):aMd a ((max (-b-d) (-e-c))):=by omega
lemma ajW{a:ℤ}(h:((a%4)=0)):aKy a (((a)/4)):=by omega
lemma akq{a b:ℤ}(h:anV a b):awx a b:=by omega
lemma akr{a b:ℤ}:aKx a b (((a-b)/8)):=by omega
lemma akB{a b:ℤ}(h:bCT a b):0<=2*a+b:=by omega
lemma akP{a b:ℤ}:0<=((max (0) (2*a-b))):=by omega
lemma alr{a:ℤ}:bvU a ((if 0<a then 1 else 0)):=by omega
lemma alH{a b:ℤ}:aP3 ((max (0) (2*a-b))) a b:=by omega
lemma alX{a b:ℤ}:aVM ((min ((((1+a)/2))) (b-a))) (((1+a)/2)) b a:=by omega
lemma amg{a:ℤ}:bjC a ((if 0<a then 1 else 0)):=by omega
lemma amu{a b c:ℤ}(h:apY a b c):am1 a b c:=by omega
lemma amU{a b:ℤ}(h:apO a b):awx a b:=by omega
lemma amV{a b:ℤ}(h:(((a-b)%8)=0)):aP0 a b (((a-b)/8)):=by omega
lemma ano{a b c:ℤ}(h:aqz a b c 0):XW a ((max (0) (2*b-c))):=by omega
lemma anG{a:ℤ}(h:(a>=(-1))):0<=1+a:=by omega
lemma aoI{a b:ℤ}:bft ((min ((((1+a)/2))) (b-a))) b a:=by omega
lemma aoJ{a b c:ℤ}(h:(((a-b)-((a-b)%2))<=c)):ajH (((a-b)/2)) c:=by omega
lemma apg{a b:ℤ}(h:apO a b):aEm a b:=by omega
lemma apC{a b:ℤ}:XW ((min ((((1+a)/2))) (b-a))) (((1+a)/2)):=by omega
lemma apS{a b:ℤ}(h:apO a b):aEm b a:=by omega
lemma ap6{a:ℤ}(h:0<=a/\a<=1):0<=1+-1*a:=by omega
lemma aqq{a:ℤ}(h:((a%2)=0)):aaJ a (((a)/2)):=by omega
lemma aqC{b a c d:ℤ}(h:(((b-a)<((a+1)/2))->((((b-a)-0)-c)=(2*d)))):baT b a (((1+a)/2)) c d:=by omega
lemma aqD{a b:ℤ}(h:anX a 1 b):aTP (((1+a)/2)) b:=by omega
lemma aq3{a b:ℤ}:ahR a b (((a-b)/2)):=by omega
lemma aru{a b:ℤ}(h:av7 a b 0):0<=a+b:=by omega
lemma arv{a b c:ℤ}:baU ((max (4*a+4*1-1) (2*a+b+2*1-c))) a b c:=by omega
lemma arw{a b c:ℤ}:baX ((max (a+3*1) (((max (4*b+4*1-1) (2*b+a+2*1-c)))))) a ((max (4*b+4*1-1) (2*b+a+2*1-c))):=by omega
lemma arY{a b:ℤ}(h:aDf a 1 b):0<=a+4*b:=by omega
lemma arZ{c a b d:ℤ}(h:anT c a 1 b 1 d):XW c ((max (a+3*1) (((max (4*b+4*1-1) (2*b+a+2*1-d)))))):=by omega
lemma asp{a b:ℤ}:a6U a b (((a-b)/4)):=by omega
lemma atf{c d a b:ℤ}:0<=((max (-c-d) (-a-b)))+a+b:=by omega
lemma ath{a b c d e f:ℤ}(h:aqY a b c d e f):ba1 a b c d e f:=by omega
lemma ati{a:ℤ}:aX6 a (((a)/2)):=by omega
lemma om70{a b c:ℤ}:bTR ((max (4*a+4*1-1) (2*a+b+2*1-c))) a:=by omega
lemma atk{a b c d e:ℤ}(h:cDF a b c d e):kg0 a b c d e:=by omega
lemma atl{a b:ℤ}(h:cDG a b):0<=a:=by omega
lemma at8{a b c d:ℤ}:b6E ((max (a-4*b) (-c-4*d))) a b c d:=by omega
lemma at9{a:ℤ}:bZa (((a)/2)):=by omega
lemma aua{a b c:ℤ}:bvR ((max (4*a+4*0-1) (2*a+b+2*0-c))) a b c:=by omega
lemma aub{a b c:ℤ}:aX8 ((max (a+3*0) (((max (4*b+4*0-1) (2*b+a+2*0-c)))))) a ((max (4*b+4*0-1) (2*b+a+2*0-c))):=by omega
lemma auc{c d a b:ℤ}(h:(((1:ℤ)=1)->((c=(if (d>0) then 1 else 0))/\(a=(if (b>0) then 1 else 0))))):acR a ((if 0<b then 1 else 0)):=by omega
lemma auF{c a b d:ℤ}(h:anT c a 0 b 1 d):XW c ((max (a+3*0) (((max (4*b+4*0-1) (2*b+a+2*0-d)))))):=by omega
lemma ava{a b:ℤ}:bCU a b (((a+b)/2)):=by omega
lemma avE{a b c:ℤ}:cDL ((max (4*a+4*1-1) (2*a+b+2*1-c))) a b c:=by omega
lemma awf{a b c:ℤ}:aaJ ((max (0) (a-(((1+b)/2))-c))) (((1+((max (0) (a-(((1+b)/2))-c))))/2)):=by omega
lemma awg{a b:ℤ}(h:(((a-b)%2)=0)):acZ a b (((a-b)/2)):=by omega
lemma awL{a b f g c d e:ℤ}(h:((a>0)->((a<=(max ((-b)-f) ((-g)-c)))/\((4*a)<=(max (d-(4*b)) ((-e)-(4*c))))))):bLg a ((max (d-4*b) (-e-4*c))):=by omega
lemma awM{a b:ℤ}(h:(((a-b)%4)=0)):bpn a b (((a-b)/4)):=by omega
lemma awN{a b c:ℤ}:bLq ((max (4*a+4*0-1) (2*a+b+2*0-c))) a:=by omega
lemma axn{a b c d:ℤ}(h:am3 a b c d):ahR a b ((min (c) (8+16*d))):=by omega
lemma ax3{a b c:ℤ}(h:((-((a+b)%2))<=c)):b6V a b (((a+b)/2)) c:=by omega
lemma ayV{a b c:ℤ}:bfv ((max (4*a+4*0-1) (2*a+b+2*0-c))) a b c:=by omega
lemma ayW{b a c:ℤ}:acR ((max (b+3*1) (((max (4*a+4*1-1) (2*a+b+2*1-c)))))) ((max (4*a+4*1-1) (2*a+b+2*1-c))):=by omega
lemma ayX{a b c:ℤ}(h:aqz a b c 1):aP5 a ((max (0) (2*b-c))):=by omega
lemma azN{a b c d:ℤ}(h:atM a b 0 c d):acZ ((min ((((1+a)/2))) (b-a))) c d:=by omega
lemma azO{a b c:ℤ}(h:(a<=((2*b)-c))):aYd a b c:=by omega
lemma azP{a b c:ℤ}:aMc (((1+((max (0) (a-(((1+b)/2))-c))))/2)):=by omega
lemma azQ{a b:ℤ}(h:((a+b)>=0)):0<=a+b:=by omega
lemma azR{a b c d e g j f:ℤ}(h:bZp a b c d e g j f):kg1 a b c d e f:=by omega
lemma azS{a b:ℤ}:kgX ((min (a) (8+16*b))) a b:=by omega
lemma aAF{a b c:ℤ}:cjR ((max (a+3*1) (((max (4*b+4*1-1) (2*b+a+2*1-c)))))) a:=by omega
lemma aAG{a:ℤ}:auV a:=by omega
lemma aAH{a b c d e:ℤ}(h:dR3 a b c d e):khh a b c d e:=by omega
lemma aBa{b a c:ℤ}:acR ((max (b+3*0) (((max (4*a+4*0-1) (2*a+b+2*0-c)))))) ((max (4*a+4*0-1) (2*a+b+2*0-c))):=by omega
lemma aBb{b a c d:ℤ}(h:(((b-a)<((a+1)/2))->((((b-a)-1)-c)=(2*d)))):bpf b a (((1+a)/2)) c d:=by omega
lemma aBc{c d a b:ℤ}(h:(((1:ℤ)=1)->((c=(if (d>0) then 1 else 0))/\(a=(if (b>0) then 1 else 0))))):XW a ((if 0<b then 1 else 0)):=by omega
lemma aB0{a b c:ℤ}:acR ((max (a+3*0) (((max (4*b+4*0-1) (2*b+a+2*0-c)))))) a:=by omega
lemma aB1{a b c d:ℤ}(h:(((1:ℤ)=1)->((a=(if (b>0) then 1 else 0))/\(c=(if (d>0) then 1 else 0))))):XW a ((if 0<b then 1 else 0)):=by omega
lemma aB2{a b:ℤ}(h:(a<=b)):XW a b:=by omega
lemma aB3{a b c d e f:ℤ}(h:aOf a b c d e f):aVL a b c d e f:=by omega
lemma aCW{a b c d:ℤ}:0<=((max (-a-b) (-c-d)))+a+b:=by omega
lemma aCX{a:ℤ}:bZa (((a)/4)):=by omega
lemma aCY{a b:ℤ}:bZa (((a-b)/8)):=by omega
lemma aCZ{a b:ℤ}(h:cDH a b):XW a b:=by omega
lemma aD3{a:ℤ}:khP a (((a)/4)):=by omega
lemma aD4{a b:ℤ}(h:av7 a b 1):0<=3+a+b:=by omega
lemma aFi{a b:ℤ}:am1 ((min (a) (b))) a b:=by omega
lemma aFj{a b c f d e:ℤ}(h:((((-(a%2))-b)<=c)\/(((f-b)-((d-e)%2))<=c))):dR5 a (((a)/2)) b c f d e (((d-e)/2)):=by omega
lemma aGv{a b c d:ℤ}:cD4 ((max (a-4*b) (-c-4*d))) a b:=by omega
lemma aGw{c d a b:ℤ}:0<=((max (c-4*d) (-a-4*b)))+a+4*b:=by omega
lemma aGx{a:ℤ}:bZa (((1+a)/2)):=by omega
lemma aGy{a b c d:ℤ}(h:(((1:ℤ)=1)->((a=(if (b>0) then 1 else 0))/\(c=(if (d>0) then 1 else 0))))):acR a ((if 0<b then 1 else 0)):=by omega
lemma aGz{a:ℤ}:aOe a:=by omega
lemma aGA{a b c d:ℤ}(h:a3J a b c d):bLn a ((min (b) (c))) d:=by omega
lemma aGB{a b c d:ℤ}(h:atM a b 1 c d):aKo ((min ((((1+a)/2))) (b-a))) c d:=by omega
lemma aGC{a b:ℤ}(h:kgW a b):bjJ a b:=by omega
lemma aHB{a b:ℤ}:XW ((min (a) (b))) a:=by omega
lemma aHC{a b c d e:ℤ}:kgV ((max (0) (4*a+2*b-2*c-d-2*e))) a b c d e:=by omega
lemma aIR{a b c d e:ℤ}:kho a b c d e (((a+2*0-2*b-c-2*d-64*e)/2)):=by omega
lemma aIS{g e j k a b c d f l:ℤ}(h:((((g-e)-((((((2*j)+k)+g)+e)-((2*a)+b))-(c+(32*d))))-((((f+(2*(0:ℤ)))-((2*a)+b))-(2*(c+(32*d))))%2))<=l)):kgY e j k a b c d f (((f+2*0-2*a-b-2*c-64*d)/2)) l:=by omega
lemma aIT{a:ℤ}(h:((8*a)>=0)):0<=a:=by omega
lemma aKc{a:ℤ}:bvT a (((1+a)/2)):=by omega
lemma aKd{a b c d:ℤ}(h:((a>0)->(((b+1)-1)<=(c+(2*d))))):a3z a b c d:=by omega
lemma aLY{a b c:ℤ}:bZa (((1+((max (0) (a-(((1+b)/2))-c))))/2)):=by omega
lemma aLZ{a b c:ℤ}:bZx ((max (0) (a-(((1+b)/2))-c-0))) a (((1+b)/2)) c:=by omega
lemma aL0{a b c:ℤ}:ahz ((max (0) (a-(((1+b)/2))-c-0))) (((1+((max (0) (a-(((1+b)/2))-c-0))))/2)):=by omega
lemma aL1{a b c d e f:ℤ}(h:aRW a 0 b c d e f):b7b a b (((1+((max (0) (c-(((1+d)/2))-e-0))))/2)) f:=by omega
lemma aNO{a:ℤ}:baV a:=by omega
lemma aNP{a b c:ℤ}:a6R ((max (0) (a-(((1+b)/2))-c))) (((1+((max (0) (a-(((1+b)/2))-c))))/2)):=by omega
lemma aNQ{a:ℤ}(h:khe a):0<=a:=by omega
lemma aPr{a b c:ℤ}:aEp ((max (4*a+4*0-0) (2*a+b+2*0-c))) a:=by omega
lemma aPs{a b c:ℤ}:b6H ((max (4*a+4*0-0) (2*a+b+2*0-c))) a b c:=by omega
lemma aPt{a b c:ℤ}:aX8 ((max (a+3*0) (((max (4*b+4*0-0) (2*b+a+2*0-c)))))) a ((max (4*b+4*0-0) (2*b+a+2*0-c))):=by omega
lemma aPu{a:ℤ}:acj (((a)/4)) ((((((a)/4)))/2)):=by omega
lemma aPv{c a b d:ℤ}(h:anT c a 0 b 0 d):XW c ((max (a+3*0) (((max (4*b+4*0-0) (2*b+a+2*0-d)))))):=by omega
lemma aPw{b a:ℤ}:XW ((min (b) (a))) a:=by omega
lemma aPx{a:ℤ}:acj (((a)/2)) ((((((a)/2)))/2)):=by omega
lemma aRy{a b c:ℤ}:aMh ((max (0) (a-(((1+b)/2))-c-0))) a (((1+b)/2)) c:=by omega
lemma aRz{a b c d:ℤ}(h:((a>0)->(((b+0)-1)<=(c+(2*d))))):b6M a b c d:=by omega
lemma aTo{a:ℤ}:bZV (((a)/4)):=by omega
lemma aTp{a b:ℤ}:bT0 a b (((a-b)/16)):=by omega
lemma aVu{a:ℤ}:auV (((a)/2)):=by omega
lemma aXu{a b c:ℤ}(h:((a>0)->(b=((2*a)-c)))):bTS a b c:=by omega
lemma aXv{b c a d e:ℤ}(h:(((((((((15*b)-(20*c))+(3*a))+(6*d))+(2*e))-(a%2))+(50*0))-(2*0))>=0)):b6P b c a d e (((a)/2)):=by omega
lemma aXw{a b c:ℤ}:0<=((max (0) (a-(((1+b)/2))-c-0))):=by omega
lemma aXx{a b:ℤ}(h:((a-(a%4))<=b)):gMT (((a)/4)) b:=by omega
lemma aXy{a b:ℤ}(h:((a%2)=b)):bZEv a (((a)/2)) b:=by omega
lemma aXz{a b:ℤ}:bCS a b:=by omega
lemma aXA{a b:ℤ}(h:((a-(a%2))<=b)):ajH (((a)/2)) b:=by omega
lemma aXB{a b:ℤ}:bv6 a b (((a-b)/16)):=by omega
lemma aXC{a b c:ℤ}(h:(((a-b)-((a-b)%16))<=c)):bjJ (((a-b)/16)) c:=by omega
lemma aXD{a b c:ℤ}(h:dR4 a b c):eUK a b c:=by omega
lemma aXE{a b:ℤ}(h:((32*a)>((16*b)+8))):aTO a b:=by omega
lemma a0b{a b c:ℤ}:bfv ((max (4*a+4*0-0) (2*a+b+2*0-c))) a b c:=by omega
lemma a0c{a b c:ℤ}:bvV ((max (0) (a-(((1+b)/2))-c-1+0))) a (((1+b)/2)) c:=by omega
lemma a0d{a b c:ℤ}:ahz ((max (0) (a-(((1+b)/2))-c-1+0))) (((1+((max (0) (a-(((1+b)/2))-c-1+0))))/2)):=by omega
lemma a0e{b c a d e f g:ℤ}(h:aCb b c a d e f 1 0 g):aoQ b c a d (((1+((max (0) (e-(((1+f)/2))-a-1+0))))/2)) g:=by omega
lemma a0f{a b:ℤ}:gMB a b (((a-b)/8)):=by omega
lemma a0g{a b:ℤ}(h:dR6 a b):0<=a+2*b:=by omega
lemma a0h{a b c d e f g:ℤ}:eUA ((max (0) (2*a+b+2*c-d-e-2*f-g))) a b c d e f g:=by omega
lemma a0i{a b c d e f g:ℤ}:ahz ((max (0) (2*a+b+2*c-d-e-2*f-g))) (((1+((max (0) (2*a+b+2*c-d-e-2*f-g))))/2)):=by omega
lemma a0j{a b:ℤ}(h:aRX a b):gMg a b:=by omega
lemma a2Q{b a c:ℤ}:acR ((max (b+3*0) (((max (4*a+4*0-0) (2*a+b+2*0-c)))))) ((max (4*a+4*0-0) (2*a+b+2*0-c))):=by omega
lemma a2R{a b c:ℤ}(h:apY a b c):am1 b a c:=by omega
lemma a2S{a b c:ℤ}:0<=((max (0) (a-(((1+b)/2))-c-1+0))):=by omega
lemma a2T{a b:ℤ}:auV (((a-b)/8)):=by omega
lemma a2V{a:ℤ}:bfr a:=by omega
lemma a2W{a:ℤ}:b6I a:=by omega
lemma a2X{a b:ℤ}(h:((a%2)=b)):alP a (((a)/2)) b:=by omega
lemma a2Y{a b:ℤ}(h:(a=(max 0 (-b)))):XW a ((max (0) (-b))):=by omega
lemma a2Z{a b c d e f:ℤ}(h:aOf a b c d e f):cjL c d a b e f:=by omega
lemma a24{b a c d e f:ℤ}(h:dRX b a c d e f):kiu b a ((max (0) (4*c+2*d-2*e-a-2*f))):=by omega
lemma a25{a b:ℤ}(h:(a<((16*b)+8))):kiv a b:=by omega
lemma a6s{a b:ℤ}:bZa (((a-b)/2)):=by omega
lemma a6t{a:ℤ}:bjF ((max (0) (-a))) a:=by omega
lemma a6u{a b c d e:ℤ}:kh2 ((max (0) (4*a+2*b-2*c-d-2*e))) a b c d e:=by omega
lemma a6v{a b c d e:ℤ}(h:kg3 a b c d e):khQ a b c d e:=by omega
lemma bai{a b:ℤ}:gMJ a b (((a-b)/4)):=by omega
lemma baj{a b:ℤ}:auV (((a-b)/2)):=by omega
lemma bak{b c d a e f g:ℤ}(h:(((((((((((6*b)-(4*c))-(2*d))+a)+(11*e))-(4*f))-(a%2))+(28*0))-(6*0))+(3*g))>=0)):bTT b c d e f (((a)/2)) g:=by omega
lemma bam{a b c:ℤ}:kg8 ((max (0) (-a-8*b-8*c))) a b c:=by omega
lemma bao{a b c d:ℤ}(h:eUy a b c d):XW a ((max (0) (-b-8*c-8*d))):=by omega
lemma bev{a b c d:ℤ}(h:((a>0)->(((b+0)-0)<=(c+(2*d))))):a3z a b c d:=by omega
lemma bew{a b:ℤ}(h:anV a b):kin a b:=by omega
lemma om192{a b c d e:ℤ}(h:aTJ a b c d e):bTP e a b c d:=by omega
lemma bey{a b:ℤ}:bZV (((a-b)/2)):=by omega
lemma beA{a b c d e f g h:ℤ}:khf a b c d e f g h (((a+2*0-4*b-2*c-3*d-32*e+2*f+g+2*h)/2)):=by omega
lemma beB{e b c a d f g j k:ℤ}(h:((-(((((e+(2*(0:ℤ)))-((2*b)+c))-(2*(a+(8*d))))+((((((2*f)+g)+(2*j))+a)-((2*b)+c))-(2*(a+(8*d)))))%2))<=k)):kg9 e b c a d f g j (((e+2*0-4*b-2*c-3*a-32*d+2*f+g+2*j)/2)) k:=by omega
lemma beC{a b c:ℤ}(h:(((a-b)-((a-b)%8))<=c)):0<=(-8)*(((a-b)/8))+c:=by omega
lemma beD{c d e f g n j k l m a b:ℤ}(h:kgD c d e f g n j k l m a b):khg c d e f g j k l m a b:=by omega
lemma beE{a:ℤ}:afv (((a)/2)) ((((((a)/2)))/2)):=by omega
lemma biZ{a:ℤ}:afv (((a)/4)) ((((((a)/4)))/2)):=by omega
lemma bi0{a b c:ℤ}:aaJ ((max (0) (a-(((1+b)/2))-c-0))) (((1+((max (0) (a-(((1+b)/2))-c-0))))/2)):=by omega
lemma bi1{b c d e f m g j k l a:ℤ}(h:bZ5 b c d e f m g j k l a):kg6 b c d e f g j k l a:=by omega
lemma bi2{a b:ℤ}(h:(a>((16*b)+8))):kjc a b:=by omega
lemma bi3{a b:ℤ}(h:aHS a b):kjh a b:=by omega
lemma bn8{a b c:ℤ}:acR ((max (a+3*0) (((max (4*b+4*0-0) (2*b+a+2*0-c)))))) a:=by omega
lemma bn9{c a b d:ℤ}(h:anT c a 0 b 0 d):acR c ((max (a+3*0) (((max (4*b+4*0-0) (2*b+a+2*0-d)))))):=by omega
lemma boa{a b:ℤ}:bZa (((a-b)/4)):=by omega
lemma bob{a:ℤ}:auV (((a)/4)):=by omega
lemma boc{a b c:ℤ}:cka ((max (0) (a-(((1+b)/2))-c-1+0))) a (((1+b)/2)) c:=by omega
lemma bod{a b:ℤ}:bZV (((a-b)/8)):=by omega
lemma boe{b c d a e f g:ℤ}(h:(((((((((((5*b)-(2*c))-(4*d))+a)+e)-(a%2))+(18*0))-(4*0))+(2*f))+(2*g))>=0)):dSm b c d e (((a)/2)) f g:=by omega
lemma bof{a b:ℤ}(h:(a=(max 0 (-b)))):acR a ((max (0) (-b))):=by omega
lemma bog{a:ℤ}(h:((2*a)>=0)):0<=a:=by omega
lemma boh{a:ℤ}(h:kg7 a):0<=a:=by omega
lemma boi{a b:ℤ}(h:kgZ a b):bjJ a b:=by omega
lemma boj{a b:ℤ}(h:a0D a b):acR a b:=by omega
lemma bok{a b:ℤ}(h:aRX a b):kjf a b:=by omega
lemma bom{b a:ℤ}:gMg ((min (b) (8+16*a))) a:=by omega
lemma boo{a:ℤ}:bZV ((((((a)/2)))/2)):=by omega
lemma buF{a b:ℤ}(h:aDf a 0 b):avt a b:=by omega
lemma buG{b c d a e f g j k:ℤ}(h:(((((((((((((12*b)-(4*c))-(10*d))+a)+(4*e))-(a%2))+(49*0))-(8*0))+(4*f))-(2*g))+j)+(2*k))>=0)):c47 b c d e (((a)/2)) f g j k:=by omega
lemma buH{a b:ℤ}:bZa (((a-b)/64)):=by omega
lemma buI{b a c d:ℤ}:kg5 ((max (-8*b-a-32*c) (-8*0-16*d-a))) b a c d:=by omega
lemma buJ{b c a d e f g:ℤ}(h:((b>0)->((b<=(max ((-(8*c))-(a+(32*d))) ((-((8*(0:ℤ))+(16*e)))-a)))/\((4*b)<=(max (f-(4*(8*c))) ((-g)-(4*a))))))):aMd b ((max (-8*c-a-32*d) (-8*0-16*e-a))):=by omega
lemma buK{a b:ℤ}(h:kg2 a b):0<=a+16*b:=by omega
lemma buL{a b:ℤ}:XW ((min (a) (8+16*b))) a:=by omega
lemma buM{a b c d e:ℤ}(h:aVO a b c d e):dR7 a b c d e:=by omega
lemma buN{a b c d:ℤ}:kh5 a b c d (((2*a+2*b-c-2*d)/2)):=by omega
lemma buO{a b:ℤ}:acj (((a-b)/2)) ((((((a-b)/2)))/2)):=by omega
lemma bBA{a b:ℤ}:bZV (((a-b)/4)):=by omega
lemma bBB{c a b d:ℤ}(h:anT c a 0 b 1 d):acR c ((max (a+3*0) (((max (4*b+4*0-1) (2*b+a+2*0-d)))))):=by omega
lemma bBC{a:ℤ}:baW a:=by omega
lemma bBD{a:ℤ}:aOe (((a)/4)):=by omega
lemma bBE{a:ℤ}:b6L a:=by omega
lemma bBF{a:ℤ}:bLk a:=by omega
lemma bBG{a:ℤ}:aOe (((1+a)/2)):=by omega
lemma bBH{a b:ℤ}:kjd a b (((a-b)/64)):=by omega
lemma bBI{a:ℤ}:0<=((max (0) (-a)))+a:=by omega
lemma bBJ{a b c d e f:ℤ}(h:aOf a b c d e f):cjL e f a b c d:=by omega
lemma bBK{a b:ℤ}:bZV (((a-b)/16)):=by omega
lemma bBL{a b c d e f g:ℤ}:kh3 a b c d e f g (((a+b-c-2*d-e-2*f-64*g)/2)):=by omega
lemma bBM{a b c:ℤ}(h:khc a b c):kiZ a b c:=by omega
lemma bBN{b a c d e f:ℤ}(h:kgT b a c d e f):ki0 b a ((max (0) (4*c+2*d-2*e-a-2*f))):=by omega
lemma bBO{a b c d:ℤ}:cjM ((max ((((2*a+2*b-c-2*d)/2))) (0))) (((2*a+2*b-c-2*d)/2)):=by omega
lemma bBP{a:ℤ}:aX6 (((a)/2)) ((((((a)/2)))/2)):=by omega
lemma bI6{a:ℤ}:bZV ((((((a)/4)))/2)):=by omega
lemma bI7{a:ℤ}:baY a:=by omega
lemma bI8{a b c:ℤ}:aMc (((1+((max (0) (a-(((1+b)/2))-c-1+0))))/2)):=by omega
lemma bI9{a b:ℤ}:ahR a b (((a+1-1-b)/2)):=by omega
lemma bJa{a:ℤ}:bfr (((1+a)/2)):=by omega
lemma bJb{a:ℤ}:aOe (((a)/2)):=by omega
lemma bJc{a:ℤ}:khA a (((a)/4)):=by omega
lemma bJd{c a b:ℤ}(h:((((1:ℤ)=1)/\((c=0)\/(a>0)))->((a+1)<=(b+(2*1))))):bC3 a b:=by omega
lemma bJe{a b:ℤ}:gMQ a b (((a-b)/32)):=by omega
lemma bJf{a b:ℤ}(h:(((a-b)%32)=0)):0<=(-1)*a+b+32*(((a-b)/32)):=by omega
lemma bJg{a b:ℤ}:baW (((a-b)/2)):=by omega
lemma bJh{a b:ℤ}:baV (((a-b)/2)):=by omega
lemma bJi{a:ℤ}:auV (((1+a)/2)):=by omega
lemma bJj{a b c:ℤ}:ahz ((max (0) (a-(((1+b)/2))-c-1))) (((1+((max (0) (a-(((1+b)/2))-c-1))))/2)):=by omega
lemma bJk{a:ℤ}:c4Y a:=by omega
lemma bJl{a b:ℤ}(h:(((a-b)%16)=0)):0<=(-1)*a+b+16*(((a-b)/16)):=by omega
lemma bJm{b c d a e f g j:ℤ}(h:((((((((((((7*b)-(3*c))-(6*d))+(1*a))+(3*e))-(1*(a%2)))+(25*0))-(1*0))+(3*f))-(2*g))+(2*j))>=0)):gMn b c d e (((a)/2)) f g j:=by omega
lemma bJn{a b:ℤ}:bZa (((a-b)/16)):=by omega
lemma bJo{a b:ℤ}:bCS a (((b-a)/2)):=by omega
lemma bJp{a b:ℤ}(h:(((a-b)%64)=0)):0<=(-1)*a+b+64*(((a-b)/64)):=by omega
lemma bJq{a:ℤ}:bfu a:=by omega
lemma bJr{a b:ℤ}:b6G (((a-b)/8)) (((a-b)/16)):=by omega
lemma bJs{a:ℤ}(h:dSq a):0<=a:=by omega
lemma bJt{e j g l a b c d k m f:ℤ}(h:((((((e-j)-((((((2*g)+l)+e)+j)-((2*a)+b))-(c+(32*d))))+((((g+e)-k)-((2*a)+b))-(2*(c+(32*d)))))-(((m+(2*(0:ℤ)))-((2*a)+b))-(2*(c+(32*d)))))-(((((g+e)-k)-((2*a)+b))-(2*(c+(32*d))))%2))<=f)):khH j g l c d m a b (((g+e-k-2*a-b-2*c-64*d)/2)) f:=by omega
lemma bJu{a b c d e f g j k l:ℤ}(h:kgE a b c d e f g j k l):dSd a b c d e f g (((1+((max (0) (2*a+b+2*c-j-k-2*d-e))))/2)) l:=by omega
lemma bJv{b c d a e:ℤ}(h:((((b-c)-d)-(a%2))<=e)):bC8 b c d a (((a)/2)) e:=by omega
lemma bR3{a b:ℤ}:aKo a b (((a+1-1-b)/2)):=by omega
lemma bR4{b a c d:ℤ}(h:(((b-a)<((a+1)/2))->((((b-a)-0)-c)=(2*d)))):c45 b a (((1+a)/2)) c d:=by omega
lemma bR5{a b:ℤ}:gMV a b (((a+1-0-b)/2)):=by omega
lemma bR6{a:ℤ}:cDJ a:=by omega
lemma bR7{a:ℤ}:b6J a:=by omega
lemma bR8{a:ℤ}:b6K a:=by omega
lemma bR9{a b c:ℤ}:bvV ((max (0) (a-(((1+b)/2))-c-1))) a (((1+b)/2)) c:=by omega
lemma bSa{a b c d e f:ℤ}(h:aRW a 1 b c d e f):0<=1+-1*a+b+(((1+((max (0) (c-(((1+d)/2))-e-1))))/2))+f:=by omega
lemma bSb{a:ℤ}:0<=((max (0) (-a))):=by omega
lemma bSc{a b:ℤ}:0<=a+b+-2*(((a+b)/2)):=by omega
lemma bSd{a b c:ℤ}:aMc (((1+((max (0) (a-(((1+b)/2))-c-0))))/2)):=by omega
lemma bSe{a b c:ℤ}:a6R ((max (0) (a-(((1+b)/2))-c-0))) (((1+((max (0) (a-(((1+b)/2))-c-0))))/2)):=by omega
lemma bSf{a b:ℤ}(h:((a+(2*b))>=(-0))):0<=a+2*b:=by omega
lemma bSg{a b c:ℤ}:ahz ((max (0) (a-(((1+b)/2))-c-1+1))) (((1+((max (0) (a-(((1+b)/2))-c-1+1))))/2)):=by omega
lemma bSh{a:ℤ}:0<=a+-8*(((a)/8)):=by omega
lemma bSi{a:ℤ}(h:((a%8)=0)):0<=(-1)*a+8*(((a)/8)):=by omega
lemma bSj{a b:ℤ}:0<=(-2)*a+b+2*(((8*1+16*a-8*b)/16)):=by omega
lemma bSk{b a c d:ℤ}:eU1 ((max (16*(((8*1+16*b-8*a)/16))+16*a) (16*(((-c-d-8*a)/16))+16*a))) (((8*1+16*b-8*a)/16)) a:=by omega
lemma bSl{e b a c d:ℤ}(h:(e>=(max (((((8*(1:ℤ))+(16*b))-(8*a))-((((8*(1:ℤ))+(16*b))-(8*a))%16))+(2*(8*a))) (((((-c)-d)-(8*a))-((((-c)-d)-(8*a))%16))+(2*(8*a)))))):acR e ((max (16*(((8*1+16*b-8*a)/16))+16*a) (16*(((-c-d-8*a)/16))+16*a))):=by omega
lemma bSm{a b c d e:ℤ}(h:bCV a b c d e):dR7 a b c d e:=by omega
lemma bSn{a b:ℤ}:khL a b:=by omega
lemma bSo{a b c d e:ℤ}(h:bCW a b c d e):gMe a b c d e:=by omega
lemma bSp{a b c:ℤ}(h:((((((2*a)+1)+0)+b)-(32*c))≠0)):gL7 a b c:=by omega
lemma bSq{a:ℤ}(h:bC9 a):0<=(-1)*a:=by omega
lemma bSr{a b c d e:ℤ}:kir a b c d e (((1+a-2*b+2*c+d-32*e)/2)):=by omega
lemma bSs{a b c d e:ℤ}(h:bCX a b c d e):dR7 a b c d e:=by omega
lemma bSt{a b c d e:ℤ}(h:bCY a b c d e):dR7 a b c d e:=by omega
lemma bSu{a b c d e:ℤ}(h:bCZ a b c d e):gMe a b c d e:=by omega
lemma b4q{a:ℤ}:aX6 (((a)/4)) ((((((a)/4)))/2)):=by omega
lemma b4r{a:ℤ}:cDK a:=by omega
lemma b4s{a b:ℤ}:bLa (((a)/2)) b:=by omega
lemma b4t{a b:ℤ}:bZa (((a-b)/32)):=by omega
lemma b4u{a:ℤ}:0<=4+a+-2*(((1+a+3*1-3*0)/2)):=by omega
lemma b4v{a:ℤ}:ckd a (((1+a+3*1-3*0)/2)):=by omega
lemma b4w{a b:ℤ}:XW ((min ((((1+a+3*1-3*0)/2))) ((((1+b)/2))+2*1-0))) (((1+a+3*1-3*0)/2)):=by omega
lemma b4x{a b:ℤ}:cjY ((min ((((1+a+3*1-3*0)/2))) ((((1+b)/2))+2*1-0))) (((1+a+3*1-3*0)/2)) (((1+b)/2)):=by omega
lemma b4y{a b:ℤ}:bC4 ((max (0) (-1+a+((min ((((1+a+3*1-3*0)/2))) ((((1+b)/2))+2*1-0)))))) a ((min ((((1+a+3*1-3*0)/2))) ((((1+b)/2))+2*1-0))):=by omega
lemma b4z{a d b c:ℤ}:aKo ((min (((max (0) (-1+a+((min ((((1+a+3*1-3*0)/2))) ((((1+d)/2))+2*1-0))))))) (1+b+2*c))) b c:=by omega
lemma b4A{a b c d:ℤ}:bTQ ((min (((max (0) (-1+a+((min ((((1+a+3*1-3*0)/2))) ((((1+b)/2))+2*1-0))))))) (1+c+2*d))) ((max (0) (-1+a+((min ((((1+a+3*1-3*0)/2))) ((((1+b)/2))+2*1-0)))))) c d:=by omega
lemma b4B{a b c:ℤ}:bZx ((max (0) (a-(((1+b)/2))-c-1+1))) a (((1+b)/2)) c:=by omega
lemma b4C{a:ℤ}:ahz a (((1+a+3*1-3*1)/2)):=by omega
lemma b4D{a:ℤ}:aaJ a (((1+a+3*1-3*1)/2)):=by omega
lemma b4E{a b:ℤ}:XW ((min ((((1+a+3*1-3*1)/2))) ((((1+b)/2))+2*1-1))) (((1+a+3*1-3*1)/2)):=by omega
lemma b4F{a b:ℤ}:dSi ((min ((((1+a+3*1-3*1)/2))) ((((1+b)/2))+2*1-1))) (((1+a+3*1-3*1)/2)) (((1+b)/2)):=by omega
lemma b4G{a b:ℤ}:0<=((max (0) (-1+a+((min ((((1+a+3*1-3*1)/2))) ((((1+b)/2))+2*1-1)))))):=by omega
lemma b4H{a b:ℤ}:bC4 ((max (0) (-1+a+((min ((((1+a+3*1-3*1)/2))) ((((1+b)/2))+2*1-1)))))) a ((min ((((1+a+3*1-3*1)/2))) ((((1+b)/2))+2*1-1))):=by omega
lemma b4I{a b c d:ℤ}:bTQ ((min (((max (0) (-1+a+((min ((((1+a+3*1-3*1)/2))) ((((1+b)/2))+2*1-1))))))) (1+c+2*d))) ((max (0) (-1+a+((min ((((1+a+3*1-3*1)/2))) ((((1+b)/2))+2*1-1)))))) c d:=by omega
lemma b4J{b c a d e f g:ℤ}(h:aCb b c a d e f 1 1 g):aoQ b c a d (((1+((max (0) (e-(((1+f)/2))-a-1+1))))/2)) g:=by omega
lemma b4K{a:ℤ}:dSQ a ((if 0<a then 1 else 0)):=by omega
lemma b4L{a b c d e:ℤ}:kiP a b c d e (((a+2*1-2*b-c-2*d-64*e)/2)):=by omega
lemma b4M{g e j k a b c d f l:ℤ}(h:((((g-e)-((((((2*j)+k)+g)+e)-((2*a)+b))-(c+(32*d))))-((((f+(2*(1:ℤ)))-((2*a)+b))-(2*(c+(32*d))))%2))<=l)):khV e j k a b c d f (((f+2*1-2*a-b-2*c-64*d)/2)) l:=by omega
lemma b4N{a b:ℤ}(h:khj a b):0<=3+a+2*b:=by omega
lemma b4O{b a c d:ℤ}:kha ((max (-8*b-a-32*c) (-8*1-16*d-a))) b a c d:=by omega
lemma b4P{b c a d e f g:ℤ}(h:((b>0)->((b<=(max ((-(8*c))-(a+(32*d))) ((-((8*(1:ℤ))+(16*e)))-a)))/\((4*b)<=(max (f-(4*(8*c))) ((-g)-(4*a))))))):aMd b ((max (-8*c-a-32*d) (-8*1-16*e-a))):=by omega
lemma b4Q{a b c d j k e f g:ℤ}(h:bZA a b c d j k e f g):kip c e f a b d g:=by omega
lemma b4R{a b c d e f g j:ℤ}(h:bZF a b c d e f g j):khn f g j a b c d e:=by omega
lemma b4S{a b c d:ℤ}:ki2 a b c d (((2*a+2*b-c-2*d)/2)):=by omega
lemma chj{a b c:ℤ}:aaJ ((max (0) (a-(((1+b)/2))-c-1+0))) (((1+((max (0) (a-(((1+b)/2))-c-1+0))))/2)):=by omega
lemma chl{a b c:ℤ}:bZx ((max (0) (a-(((1+b)/2))-c-0+0))) a (((1+b)/2)) c:=by omega
lemma chm{a b c:ℤ}:ahz ((max (0) (a-(((1+b)/2))-c-0+0))) (((1+((max (0) (a-(((1+b)/2))-c-0+0))))/2)):=by omega
lemma chn{a:ℤ}:dSa a:=by omega
lemma cho{a:ℤ}:bLa a (((a)/2)):=by omega
lemma chp{a b c:ℤ}:bZa (((1+((max (0) (a-(((1+b)/2))-c-0))))/2)):=by omega
lemma chq{a b:ℤ}:auV (((a-b)/32)):=by omega
lemma chr{a b:ℤ}:aOe (((a-b)/2)):=by omega
lemma chs{a:ℤ}:baW (((a)/2)):=by omega
lemma cht{a:ℤ}:c43 a:=by omega
lemma chu{a b c d e:ℤ}(h:asE 0 a b c d e):bTZ a b c d e:=by omega
lemma chv{a b:ℤ}:bTL a b (((a-b)/2)):=by omega
lemma chw{a b c d:ℤ}(h:((((1:ℤ)=1)/\((0:ℤ)=0)/\((a%2)=0))->((b<=c)\/((2*b)<=d)))):dR8 a (((a)/2)) b c d:=by omega
lemma chx{a b c k d l e f g j:ℤ}(h:aVK a b c k d l e f g j):c4X a b c e f g d j:=by omega
lemma chy{b d e f c a g:ℤ}(h:((b>0)->(((((((2*(d+(2*((e-f)+f))))+(2*c))+a)+1)-0)-b)>=(min (max 0 ((a+(min (((a+(3*(1-0)))+1)/2) (((((b+1)/2)+1)-0)+1)))-1)) ((1+g)+(2*c)))))):b6Q b d e c a ((min (((max (0) (-1+a+((min ((((1+a+3*1-3*0)/2))) ((((1+b)/2))+2*1-0))))))) (1+g+2*c))):=by omega
lemma chz{a:ℤ}:auV (((1+a+3*1-3*0)/2)):=by omega
lemma chA{a d b c:ℤ}:aKo ((min (((max (0) (-1+a+((min ((((1+a+3*1-3*1)/2))) ((((1+d)/2))+2*1-1))))))) (1+b+2*c))) b c:=by omega
lemma chB{b d e f c a g:ℤ}(h:((b>0)->(((((((2*(d+(2*((e-f)+f))))+(2*c))+a)+1)-1)-b)>=(min (max 0 ((a+(min (((a+(3*(1-1)))+1)/2) (((((b+1)/2)+1)-1)+1)))-1)) ((1+g)+(2*c)))))):c42 b d e c a ((min (((max (0) (-1+a+((min ((((1+a+3*1-3*1)/2))) ((((1+b)/2))+2*1-1))))))) (1+g+2*c))):=by omega
lemma chC{a b c d e:ℤ}:kje a b c d e (((a+2*0-2*b-c-2*d-16*e)/2)):=by omega
lemma chD{a b:ℤ}:gM4 a b (((1+2*a+b+3*0-3*0)/2)):=by omega
lemma chE{j b c d e g f k l m a:ℤ}(h:((((-((((j+(2*(0:ℤ)))-((2*b)+c))-(2*(d+(8*e))))%2))-((((g+f)-k)-((2*b)+c))-(2*(d+(8*e)))))<=l)\/(((((((((2*g)+m)+f)+a)-((2*b)+c))-(d+(8*e)))-((((g+f)-k)-((2*b)+c))-(2*(d+(8*e)))))-((f-a)%2))<=l))):kg4 j b c d e (((j+2*0-2*b-c-2*d-16*e)/2)) g f k l m a (((f-a)/2)):=by omega
lemma chF{a b c d k e f g j:ℤ}(h:dR0 a b c d k e f g j):kh0 a b c d e f g j:=by omega
lemma chG{a b c d e:ℤ}:khC ((min (a+b) (2*c+d+2*e-2*a-b))) a b c d e:=by omega
lemma chH{a b c d e f g:ℤ}:0<=((max (0) (2*a+b+2*c-d-e-2*f-g))):=by omega
lemma chI{a b:ℤ}:bfu (((a-b)/16)):=by omega
lemma chJ{a b:ℤ}:bCS (((a)/2)) b:=by omega
lemma chK{c a b d:ℤ}(h:anT c a 1 b 1 d):acR c ((max (a+3*1) (((max (4*b+4*1-1) (2*b+a+2*1-d)))))):=by omega
lemma chL{a b c d e g j f:ℤ}(h:kgL a b c d e g j f):kiF a b c d e f:=by omega
lemma chM{c d e f g n j k l m a b:ℤ}(h:kgJ c d e f g n j k l m a b):khJ c d e f g j k l m a b:=by omega
lemma chN{c d e f g n j k l m a b:ℤ}(h:bZv c d e f g n j k l m a b):khE c d e f g j k l m a b:=by omega
lemma chO{b c d e f g m j k l a:ℤ}(h:bZD b c d e f g m j k l a):khx j f a b c d e g k l:=by omega
lemma chP{e f b a c g d j k:ℤ}(h:(((((((((((((2*(2*e))-(((2*((2*f)+0))+0)-(((2*b)+0)+(2*a))))-(3*((-(c-(32*g)))-((16*d)+8))))+(2*j))+(3*b))+((2*b)+0))+0)+k)-c)+(2*(a-(a%2))))+(2*(((16*d)+8)-8)))+0)<0)):gL5 e f b a c g d j k (((a)/2)):=by omega
lemma chQ{a b:ℤ}(h:bLu a b):aTO a b:=by omega
lemma chR{e f b a c g d j k:ℤ}(h:(((((((((((((2*(2*e))-(((2*((2*f)+1))+0)-(((2*b)+0)+(2*a))))-(3*((-(c-(32*g)))-((16*d)+8))))+(2*j))+(3*b))+((2*b)+0))+0)+k)-c)+(2*(a-(a%2))))+(2*(((16*d)+8)-8)))+0)<0)):khl e f b a c g d j k (((a)/2)):=by omega
lemma chS{e f b a c g d j k:ℤ}(h:(((((((((((((2*(2*e))-(((2*((2*f)+0))+0)-(((2*b)+1)+(2*a))))-(3*((-(c-(32*g)))-((16*d)+8))))+(2*j))+(3*b))+((2*b)+1))+0)+k)-c)+(2*(a-(a%2))))+(2*(((16*d)+8)-8)))+2)<0)):khm e f b a c g d j k (((a)/2)):=by omega
lemma chT{e f b a c g d j k:ℤ}(h:(((((((((((((2*(2*e))-(((2*((2*f)+0))+2)-(((2*b)+1)+(2*a))))-(3*((-(c-(32*g)))-((16*d)+8))))+(2*j))+(3*b))+((2*b)+1))+8)+k)-c)+(2*(a-(a%2))))+(2*(((16*d)+8)-8)))+0)<0)):khu e f b a c g d j k (((a)/2)):=by omega
lemma chU{a b:ℤ}(h:bLB a b):acR a b:=by omega
lemma chV{e f b a c g d j k:ℤ}(h:(((((((((((((2*(2*e))-(((2*((2*f)+1))+2)-(((2*b)+1)+(2*a))))-(3*((-(c-(32*g)))-((16*d)+8))))+(2*j))+(3*b))+((2*b)+1))+8)+k)-c)+(2*(a-(a%2))))+(2*(((16*d)+8)-8)))+0)<0)):khv e f b a c g d j k (((a)/2)):=by omega
lemma cAr{b c a d e:ℤ}(h:(((((((((15*b)-(20*c))+(3*a))+(6*d))+(2*e))-(a%2))+(50*1))-(2*0))>=0)):bT9 b c a d e (((a)/2)):=by omega
lemma cAs{b c a d e:ℤ}(h:(((((((((15*b)-(20*c))+(3*a))+(6*d))+(2*e))-(a%2))+(50*1))-(2*1))>=0)):c5y b c a d e (((a)/2)):=by omega
lemma cAu{b c a d e f g:ℤ}(h:aCb b c a d e f 0 0 g):aoQ b c a d (((1+((max (0) (e-(((1+f)/2))-a-0+0))))/2)) g:=by omega
lemma cAv{a:ℤ}:eUT a:=by omega
lemma cAw{a b:ℤ}:acZ a b (((a+1-0-b)/2)):=by omega
lemma cAx{a b:ℤ}(h:(((a>0)/\(((b+1)-0)<a))->(((((b+1)-0)-a)%2)=0))):gMd a b (((b+1-0-a)/2)):=by omega
lemma cAy{a b:ℤ}:khD a b (((a-b)/8)) (((a-b)/4)):=by omega
lemma cAz{a b:ℤ}:b6F a b:=by omega
lemma cAA{a b c:ℤ}:aX6 ((max (0) (a-(((1+b)/2))-c))) (((1+((max (0) (a-(((1+b)/2))-c))))/2)):=by omega
lemma cAB{a:ℤ}:dSb a:=by omega
lemma cAC{a:ℤ}:bLj a:=by omega
lemma cAD{a b c:ℤ}:0<=((max (0) (a-(((1+b)/2))-c-1))):=by omega
lemma cAE{a b c:ℤ}:cka ((max (0) (a-(((1+b)/2))-c-1))) a (((1+b)/2)) c:=by omega
lemma cAF{a:ℤ}:c4Z a:=by omega
lemma cAG{a b c d:ℤ}:0<=(-1)*((min (a+b) (c+d)))+a+b:=by omega
lemma cAH{c d a b:ℤ}:0<=(-1)*((min (c+d) (a+b)))+a+b:=by omega
lemma cAI{a b c d:ℤ}:bTP ((min (a+b) (c+d))) a b c d:=by omega
lemma cAJ{a b c d:ℤ}:0<=((max (0) (-((min (a+b) (c+d))))))+((min (a+b) (c+d))):=by omega
lemma cAK{a b c d:ℤ}(h:aGN 1 a b c d):eUN a b c d:=by omega
lemma cAL{a b c k d l e f g j:ℤ}(h:aVK a b c k d l e f g j):c46 j a b c d e f g:=by omega
lemma cAM{a b c:ℤ}:a6R ((max (0) (a-(((1+b)/2))-c-1+0))) (((1+((max (0) (a-(((1+b)/2))-c-1+0))))/2)):=by omega
lemma cAN{a b c:ℤ}:auV (((1+((max (0) (a-(((1+b)/2))-c))))/2)):=by omega
lemma cAO{b a:ℤ}:aP5 ((min ((((1+b+3*1-3*0)/2))) ((((1+a)/2))+2*1-0))) (((1+a)/2)):=by omega
lemma cAP{a b c:ℤ}:aMc (((1+((max (0) (a-(((1+b)/2))-c-1+1))))/2)):=by omega
lemma cAQ{a b c:ℤ}:aMh ((max (0) (a-(((1+b)/2))-c-1+1))) a (((1+b)/2)) c:=by omega
lemma cAR{a:ℤ}:eUG a:=by omega
lemma cAS{a:ℤ}:baW (((1+a)/2)):=by omega
lemma cAT{a b:ℤ}:a6R a b:=by omega
lemma cAU{a b:ℤ}:0<=1+2*a+b+-2*(((1+2*a+b+3*0-3*0)/2)):=by omega
lemma cAV{b c k d e l m f g j a:ℤ}(h:dRT b c k d e l m f g j a):kis b c d e f g j a:=by omega
lemma cAW{a b:ℤ}(h:dSc a b):0<=a+4*b:=by omega
lemma cAX{a b c d j k e f g:ℤ}(h:bZJ a b c d j k e f g):kiQ c e f a b d g:=by omega
lemma cAY{a b c d e f g:ℤ}:aMc (((1+((max (0) (2*a+b+2*c-d-e-2*f-g))))/2)):=by omega
lemma cAZ{a b:ℤ}:b6G (((a-b)/4)) (((a-b)/8)):=by omega
lemma cA0{a b c d:ℤ}(h:eUy a b c d):acR a ((max (0) (-b-8*c-8*d))):=by omega
lemma cA1{a b c:ℤ}(h:khR a b c):0<=2*a+b+2*c:=by omega
lemma cA2{a b c d e f g:ℤ}:0<=1+((max (8*a+4*b+4*0-1) (4*a+2*b+4*c+2*d+2*0-4*e-2*f-g)))+-8*a+-4*b:=by omega
lemma cA3{a b c d e f g:ℤ}:khw ((max (8*a+4*b+4*0-1) (4*a+2*b+4*c+2*d+2*0-4*e-2*f-g))) a b c d e f g:=by omega
lemma cA4{a b c d e f g:ℤ}:gMk ((max (2*a+b+3*0) (((max (8*c+4*d+4*0-1) (4*c+2*d+4*a+2*b+2*0-4*e-2*f-g)))))) a b ((max (8*c+4*d+4*0-1) (4*c+2*d+4*a+2*b+2*0-4*e-2*f-g))):=by omega
lemma cA5{e a b c d f g j:ℤ}(h:kgG e a b c d f g j):XW e ((max (2*a+b+3*0) (((max (8*c+4*d+4*0-1) (4*c+2*d+4*a+2*b+2*0-4*f-2*g-j)))))):=by omega
lemma cA6{a b c:ℤ}(h:kgS a b c):0<=a+4*b+128*c:=by omega
lemma cA7{b c d e f g m j k l a:ℤ}(h:bZE b c d e f g m j k l a):khF j f a b c d e g k l:=by omega
lemma cA8{c d e a b f g j k:ℤ}(h:((((((2*c)+d)+(2*e))-((2*a)+b))<(a+b))->(((((((2*c)+d)+(2*e))-((2*a)+b))-(1:ℤ))-((2*f)+g))=(2*(j+(32*k)))))):khk c d e a b f g j k:=by omega
lemma cA9{c d e a b f g j k:ℤ}(h:((((((2*c)+d)+(2*e))-((2*a)+b))<(a+b))->(((((((2*c)+d)+(2*e))-((2*a)+b))-(0:ℤ))-((2*f)+g))=(2*(j+(32*k)))))):khq c d e a b f g j k:=by omega
lemma cBa{a b c:ℤ}(h:((((((2*a)+0)+0)+b)-(32*c))≠0)):khO a b c:=by omega
lemma cBb{a b c d e:ℤ}(h:bCV a b c d e):dSn a b c d e:=by omega
lemma cBc{a b c d:ℤ}(h:bT6 a b c d):eU8 a b c:=by omega
lemma cBd{a b c d:ℤ}(h:bT6 a b c d):gMy a b c:=by omega
lemma cBe{b c d a:ℤ}(h:bT6 b c d a):0<=(-1)*a:=by omega
lemma cBf{a b c d:ℤ}(h:(((((((2*a)+0)+0)+b)-(32*c))=0)/\(d>0))):eU8 a b c:=by omega
lemma cBg{b c d a:ℤ}(h:(((((((2*b)+0)+0)+c)-(32*d))=0)/\(a>0))):0<=-1+a:=by omega
lemma cBh{a b c d:ℤ}:ki1 a b c d (((1-2*a+2*b-c+2*d)/2)):=by omega
lemma cBi{a b c d:ℤ}:kiR a b c d (((-1+2*a+2*b-c-2*d)/2)):=by omega
lemma cBj{a b c d e:ℤ}(h:bCW a b c d e):gMz a b c d e:=by omega
lemma cBk{a b c d:ℤ}(h:bv4 a b c d):dSz a b c:=by omega
lemma cBl{b c d a:ℤ}(h:bv4 b c d a):0<=(-1)*a:=by omega
lemma cBm{a b c d:ℤ}(h:(((((((2*a)+1)+0)+b)-(32*c))=0)/\(d>0))):dSz a b c:=by omega
lemma cBn{b c d a:ℤ}(h:(((((((2*b)+1)+0)+c)-(32*d))=0)/\(a>0))):0<=-1+a:=by omega
lemma cBo{a b:ℤ}:kia (((a)/2)) b:=by omega
lemma cBp{a b c d:ℤ}:acR ((max ((((2*a+2*b-c-2*d)/2))) (0))) (((2*a+2*b-c-2*d)/2)):=by omega
lemma cBq{a b c:ℤ}(h:aHP a b c):0<=(-1)*a+2*b+2*c:=by omega
lemma cBr{a b c d e:ℤ}(h:aVO a b c d e):dSn a b c d e:=by omega
lemma cBs{a:ℤ}(h:(((2*a)+0)>0)):0<=-1+a:=by omega
lemma cBt{a b c d:ℤ}:kiS a b c d (((-2-2*a+2*b-c+2*d)/2)):=by omega
lemma cBu{a b c d e:ℤ}(h:bCX a b c d e):dSn a b c d e:=by omega
lemma cBv{a b c d:ℤ}:ki3 a b c d (((2+2*a+2*b-c-2*d)/2)):=by omega
lemma cBw{a b c d:ℤ}:kjj a b c d (((2+2*a+2*b-c-2*d)/2)):=by omega
lemma cBx{a b c d e:ℤ}(h:bCY a b c d e):dSn a b c d e:=by omega
lemma cBy{a b c d e:ℤ}(h:bCZ a b c d e):gMz a b c d e:=by omega
lemma cBz{a b:ℤ}(h:bLp a b):eVa a b:=by omega
lemma cBA{a b:ℤ}:bCS a (((b-a)/8)):=by omega
lemma cBB{a:ℤ}:bZa ((((((a)/2)))/2)):=by omega
lemma cY9{a:ℤ}:eUU a:=by omega
lemma cZa{a:ℤ}:c41 a:=by omega
lemma cZb{a:ℤ}:eUP a:=by omega
lemma cZc{a:ℤ}:khz a:=by omega
lemma cZd{a:ℤ}:eUO a:=by omega
lemma cZe{a:ℤ}:gMq a:=by omega
lemma cZf{a b c:ℤ}(h:(((a+b)-((a+b)%2))<=c)):ajH (((a+b)/2)) c:=by omega
lemma cZg{a b c:ℤ}:eUC a (((a)/2)) b c:=by omega
lemma cZh{a b c d:ℤ}:0<=1+-1*a+b+-1*c+-2*d+2*(((a-b+c+2*d)/2)):=by omega
lemma cZi{a b c d:ℤ}(h:(((((a+(2*b))-(a%2))-c)-(2*b))<=d)):0<=(-2)*(((a)/2))+c+d:=by omega
lemma cZj{a b c d e:ℤ}(h:((-(((a-(b-c))+(2*d))%2))<=e)):0<=a+-1*b+c+2*d+-2*(((a-b+c+2*d)/2))+e:=by omega
lemma cZk{a:ℤ}:eUD a:=by omega
lemma cZl{a:ℤ}:c40 a:=by omega
lemma cZm{a:ℤ}:cDI a:=by omega
lemma cZp{a b:ℤ}:bZV (((a-b)/64)):=by omega
lemma cZr{a b c d:ℤ}:bjF ((max (0) (-((min (a+b) (c+d)))))) ((min (a+b) (c+d))):=by omega
lemma cZs{a:ℤ}(h:((a%4)=0)):aEp a (((a)/4)):=by omega
lemma cZt{a b c d e:ℤ}(h:asE 1 a b c d e):eUS a b c d e:=by omega
lemma cZu{b a c:ℤ}(h:((((1:ℤ)=1)/\((b=0)\/(a>0)))->((a+1)<=(c+(2*1))))):c5l b a c:=by omega
lemma cZv{a b:ℤ}:kii a (((a)/2)) b:=by omega
lemma cZw{a b:ℤ}:b6G (((a-b)/2)) (((a)/4)):=by omega
lemma cZx{a b:ℤ}:gMb a (((a)/4)) (((a-b)/2)):=by omega
lemma cZy{a b c:ℤ}:eUC a (((1+a)/2)) (((b)/2)) c:=by omega
lemma cZz{a b:ℤ}(h:(((a>0)/\(((b+1)-1)<a))->(((((b+1)-1)-a)%2)=0))):c44 a b (((b+1-1-a)/2)):=by omega
lemma cZA{a b c:ℤ}:b6F (((a-b)/16)) (((c)/4)):=by omega
lemma cZB{a:ℤ}:khZ a:=by omega
lemma cZC{a b:ℤ}:khi a b:=by omega
lemma cZD{a:ℤ}:eUE a:=by omega
lemma cZE{a b c d e f g:ℤ}:0<=((max (8*a+4*b+4*0-0) (4*a+2*b+4*c+2*d+2*0-4*e-2*f-g)))+-8*a+-4*b:=by omega
lemma cZF{a b c d e f g:ℤ}:khN ((max (8*a+4*b+4*0-0) (4*a+2*b+4*c+2*d+2*0-4*e-2*f-g))) a b c d e f g:=by omega
lemma cZG{a b c d e f g:ℤ}:gMk ((max (2*a+b+3*0) (((max (8*c+4*d+4*0-0) (4*c+2*d+4*a+2*b+2*0-4*e-2*f-g)))))) a b ((max (8*c+4*d+4*0-0) (4*c+2*d+4*a+2*b+2*0-4*e-2*f-g))):=by omega
lemma cZH{a b c d:ℤ}:kiO ((min ((((1+2*a+b+3*0-3*0)/2))) (c+d+2*0-0))) (((1+2*a+b+3*0-3*0)/2)) c d:=by omega
lemma cZI{a b c d:ℤ}:gMX ((max (0) (-1+2*a+b+((min ((((1+2*a+b+3*0-3*0)/2))) (c+d+2*0-0)))))) a b ((min ((((1+2*a+b+3*0-3*0)/2))) (c+d+2*0-0))):=by omega
lemma cZJ{a b c d e f g:ℤ}:kiB ((min (((max (0) (-1+2*a+b+((min ((((1+2*a+b+3*0-3*0)/2))) (c+d+2*0-0))))))) (0+2*e+f+2*g))) ((max (0) (-1+2*a+b+((min ((((1+2*a+b+3*0-3*0)/2))) (c+d+2*0-0)))))) e f g:=by omega
lemma cZK{e a b c d f g j:ℤ}(h:dRU e a b c d f g j):XW e ((max (2*a+b+3*0) (((max (8*c+4*d+4*0-0) (4*c+2*d+4*a+2*b+2*0-4*f-2*g-j)))))):=by omega
lemma cZL{a b c d e j k f g:ℤ}(h:dR1 a b c d e j k f g):ki8 a b c d e f g:=by omega
lemma cZM{a b c d e f g:ℤ}:a6R ((max (0) (2*a+b+2*c-d-e-2*f-g))) (((1+((max (0) (2*a+b+2*c-d-e-2*f-g))))/2)):=by omega
lemma cZN{a:ℤ}:eUM a:=by omega
lemma cZO{a:ℤ}:gME a:=by omega
lemma cZP{a b:ℤ}:cDI (((a-b)/2)):=by omega
lemma cZQ{a b c:ℤ}:0<=((max (0) (-a-8*b-8*c)))+a+8*b+8*c:=by omega
lemma cZR{a b c d e g j f:ℤ}(h:kgK a b c d e g j f):0<=14+6*a+-4*b+-4*c+-1*d+e+3*f:=by omega
lemma cZS{a b c d j k e f g:ℤ}(h:bZA a b c d j k e f g):khp a c g d b e f:=by omega
lemma cZT{a:ℤ}:acj a (((8*a)/16)):=by omega
lemma cZU{c d e f g n j k l m a b:ℤ}(h:kgC c d e f g n j k l m a b):kig c d e f g j k l m a b:=by omega
lemma cZV{d b a c:ℤ}(h:(d>=((((((b+(8*a))+(8*c))-b)-(8*a))-(((((b+(8*a))+(8*c))-b)-(8*a))%16))+(2*(8*a))))):eU1 d (((8*c)/16)) a:=by omega
lemma cZW{a b c d e f g j:ℤ}(h:bZ3 a b c d e f g j):khM f g j a b c d e:=by omega
lemma cZX{a b c d e f g:ℤ}:khI ((max (8*a+4*b+4*1-1) (4*a+2*b+4*c+2*d+2*1-4*e-2*f-g))) a b c d e f g:=by omega
lemma cZY{a b c d e f g:ℤ}:kiU ((max (2*a+b+3*1) (((max (8*c+4*d+4*1-1) (4*c+2*d+4*a+2*b+2*1-4*e-2*f-g)))))) a b ((max (8*c+4*d+4*1-1) (4*c+2*d+4*a+2*b+2*1-4*e-2*f-g))):=by omega
lemma cZZ{e a b c d f g j:ℤ}(h:kgH e a b c d f g j):XW e ((max (2*a+b+3*1) (((max (8*c+4*d+4*1-1) (4*c+2*d+4*a+2*b+2*1-4*f-2*g-j)))))):=by omega
lemma cZ0{a b c d e f g j k l:ℤ}(h:kgI a b c d e f g j k l):0<=16+-1*a+-1*b+-1*c+2*d+e+f+32*g+(((1+((max (0) (2*a+b+2*c-j-k-2*d-e))))/2))+32*l:=by omega
lemma cZ1{a b c d:ℤ}:kjg a b c d (((1+2*a+2*b-c-2*d)/2)):=by omega
lemma cZ2{a b c d:ℤ}:0<=(-2)*a+-2*b+c+2*d+2*(((1+2*a+2*b-c-2*d)/2)):=by omega
lemma cZ3{a b c d:ℤ}:acR ((max ((((1+2*a+2*b-c-2*d)/2))) (0))) (((1+2*a+2*b-c-2*d)/2)):=by omega
lemma cZ4{a b c d:ℤ}:cjM ((max ((((1+2*a+2*b-c-2*d)/2))) (0))) (((1+2*a+2*b-c-2*d)/2)):=by omega
lemma cZ5{a b c d e f:ℤ}(h:bLb a b c d e f):eUQ a b c d ((max ((((1+2*a+2*b-e-2*c)/2))) (0))) f:=by omega
lemma cZ6{a b:ℤ}:kiy a b:=by omega
lemma cZ7{a b c d e:ℤ}:0<=a+-2*b+2*c+d+-32*e+-2*(((a-2*b+2*c+d-32*e)/2)):=by omega
lemma cZ8{a b c d:ℤ}(h:(((((((2*a)+0)+0)+b)-(32*c))=0)/\(d>0))):gMy a b c:=by omega
lemma cZ9{a b c:ℤ}(h:ata a b c):eU8 a b c:=by omega
lemma c0a{a b c d:ℤ}:0<=2*a+-2*b+c+-2*d+2*(((1-2*a+2*b-c+2*d)/2)):=by omega
lemma c0b{a b c d:ℤ}:0<=2+-2*a+-2*b+c+2*d+2*(((-1+2*a+2*b-c-2*d)/2)):=by omega
lemma c0c{a b c d:ℤ}:cjM ((max ((((-1+2*a+2*b-c-2*d)/2))) (0))) (((-1+2*a+2*b-c-2*d)/2)):=by omega
lemma c0e{a b c d e f:ℤ}(h:bLc a b c d e f):0<=17+-1*a+-1*b+2*c+d+((max ((((-1+2*a+2*b-e-2*c)/2))) (0)))+32*f:=by omega
lemma c0g{a b c d:ℤ}(h:(((((((2*a)+1)+0)+b)-(32*c))=0)/\(d>0))):dSj a b c:=by omega
lemma c0h{a b:ℤ}:kiz a b:=by omega
lemma c0i{a b c d:ℤ}(h:bv4 a b c d):dSj a b c:=by omega
lemma c0j{a b c:ℤ}(h:((3*((2*a)+1))>(2*(((2*b)+1)+(2*c))))):0<=3*a+-2*b+-2*c:=by omega
lemma c0k{a b c d e f:ℤ}(h:bZw a b c d e f):gL4 a b c d e f:=by omega
lemma c0l{a b c d:ℤ}:0<=((max ((((2*a+2*b-c-2*d)/2))) (0))):=by omega
lemma c0m{a b c d:ℤ}:acR ((max ((((2+2*a+2*b-c-2*d)/2))) (0))) (((2+2*a+2*b-c-2*d)/2)):=by omega
lemma c0o{a b c d:ℤ}:cjM ((max ((((2+2*a+2*b-c-2*d)/2))) (0))) (((2+2*a+2*b-c-2*d)/2)):=by omega
lemma c0p{a b:ℤ}(h:bLA a b):0<=1+a+-1*b:=by omega
lemma c0q{a b c d e f:ℤ}(h:bLe a b c d e f):gMF a b c d ((max ((((2+2*a+2*b-e-2*c)/2))) (0))) f:=by omega
lemma c0r{a b c:ℤ}(h:a0C a b c):0<=3+2*a+b+-32*c:=by omega
lemma c0s{a b c d:ℤ}:0<=3+2*a+-2*b+c+-2*d+2*(((-2-2*a+2*b-c+2*d)/2)):=by omega
lemma c0t{a b:ℤ}(h:bLo a b):0<=2+2*a+-1*b:=by omega
lemma c0u{b a c d:ℤ}:ckb ((max (4*(((b-a)/4))+2*a) (4*(((-c-d-a)/4))+2*a))) (((b-a)/4)) a:=by omega
lemma c0v{a b c:ℤ}:0<=3+-1*a+b+c+4*(((a-b-c)/4)):=by omega
lemma c0w{b c d a e f:ℤ}(h:((((((b-c)-d)+a)-e)-(a%2))<=f)):bC8 b c d e (((a)/2)) f:=by omega
lemma c0x{e b a c d:ℤ}(h:(e>=(max (((b-a)-((b-a)%4))+(2*a)) (((((-c)-d)-a)-((((-c)-d)-a)%4))+(2*a))))):acR e ((max (4*(((b-a)/4))+2*a) (4*(((-c-d-a)/4))+2*a))):=by omega
lemma c0y{d b c a:ℤ}(h:(d>=((((b-c)-a)-(((b-c)-a)%4))+(2*a)))):ckb d (((b-c-a)/4)) a:=by omega
lemma c0A{b c d a e:ℤ}(h:((((b-c)-d)-(4*((a/4)%2)))<=e)):0<=(-1)*b+c+d+4*(((a)/4))+-8*((((((a)/4)))/2))+e:=by omega
lemma c0B{b c d a e f:ℤ}(h:((((((b-c)-d)+a)-e)-(4*((a/4)%2)))<=f)):0<=(-1)*b+c+d+-1*a+e+4*(((a)/4))+-8*((((((a)/4)))/2))+f:=by omega
lemma c0C{a b c f d e:ℤ}(h:((((-((a/2)%2))-(b/2))<=c)\/((((f/2)-(b/2))-(((d-e)/2)%2))<=c))):bph (((a)/2)) ((((((a)/2)))/2)) (((b)/2)) c (((f)/2)) (((d-e)/2)) ((((((d-e)/2)))/2)):=by omega
lemma c0D{a b c:ℤ}(h:(((a+((b-a)/2))-(((b-a)/2)%2))<=c)):bLn a ((((((b-a)/2)))/2)) c:=by omega
lemma dL7{a b:ℤ}:ahR a b (((a+0-0-b)/2)):=by omega
lemma dL8{a b c:ℤ}:0<=((max (0) (a-(((1+b)/2))-c-0+0))):=by omega
lemma dL9{a b c:ℤ}:aMh ((max (0) (a-(((1+b)/2))-c-0+0))) a (((1+b)/2)) c:=by omega
lemma dMa{a b:ℤ}(h:(((a>0)/\(((b+0)-0)<a))->(((((b+0)-0)-a)%2)=0))):c44 a b (((b+0-0-a)/2)):=by omega
lemma dMd{a:ℤ}:kh7 a:=by omega
lemma dMe{a:ℤ}:kiN a:=by omega
lemma dMf{a:ℤ}:b6K (((1+a)/2)):=by omega
lemma dMg{a:ℤ}:gMv a:=by omega
lemma dMh{a b:ℤ}:b6F (((1+a)/2)) b:=by omega
lemma dMi{a b:ℤ}:bZV (((a+b)/2)):=by omega
lemma dMj{a:ℤ}:gMi a:=by omega
lemma dMk{a:ℤ}:eUD (((1+a)/2)):=by omega
lemma dMl{a b c:ℤ}:bLj (((1+((max (0) (a-(((1+b)/2))-c))))/2)):=by omega
lemma dMm{a b c:ℤ}:eUV ((max (0) (a-(((1+b)/2))-c))) (((1+((max (0) (a-(((1+b)/2))-c))))/2)):=by omega
lemma dMn{a b c:ℤ}:aOe (((1+((max (0) (a-(((1+b)/2))-c))))/2)):=by omega
lemma dMo{a:ℤ}:baV (((a)/2)):=by omega
lemma dMp{a b:ℤ}(h:(((a-b)%8)=0)):aKx a b (((a-b)/8)):=by omega
lemma dMq{a b c d e:ℤ}(h:bC2 a b c d e):(0<=a+b+-1*c+-1*d\/0<=(-1)*e+((max (0) (-((min (a+b) (c+d))))))):=by omega
lemma dMr{a b c d e f g j:ℤ}(h:bvS a b c d e f g j):c49 e f g a b c d j:=by omega
lemma dMs{a b:ℤ}:dR9 a b (((a)/2)):=by omega
lemma dMt{a b:ℤ}:b6F a (((a-b)/2)):=by omega
lemma dMu{b c d a e f g:ℤ}(h:(((((((((((5*b)-(2*c))-(4*d))+a)+e)-(a%2))+(18*1))-(4*0))+(2*f))+(2*g))>=0)):0<=18+5*b+-2*c+-4*d+e+2*(((a)/2))+2*f+2*g:=by omega
lemma dMv{b c d a e f g:ℤ}(h:(((((((((((6*b)-(4*c))-(2*d))+a)+(11*e))-(4*f))-(a%2))+(28*1))-(6*1))+(3*g))>=0)):gMI b c d e f (((a)/2)) g:=by omega
lemma dMw{b c d a e f g:ℤ}(h:(((((((((((5*b)-(2*c))-(4*d))+a)+e)-(a%2))+(18*1))-(4*1))+(2*f))+(2*g))>=0)):0<=14+5*b+-2*c+-4*d+e+2*(((a)/2))+2*f+2*g:=by omega
lemma dMx{a e b f c d:ℤ}(h:((((-(a%2))-e)<=b)\/(((f-a)-((c-d)%2))<=b))):eU6 a (((a)/2)) e b f c d (((c-d)/2)):=by omega
lemma dMy{a b:ℤ}:bZV (((a+1-1-b)/2)):=by omega
lemma dMz{a b c:ℤ}:aMc (((1+((max (0) (a-(((1+b)/2))-c-1))))/2)):=by omega
lemma dMA{a b c d e f g j:ℤ}(h:bvS a b c d e f g j):c4X a b c e f g d j:=by omega
lemma dMB{a:ℤ}:bfu (((a)/2)):=by omega
lemma dMC{a b:ℤ}:cDU ((max (0) (-1+a+((min ((((1+a+3*1-3*1)/2))) ((((1+b)/2))+2*1-1)))))) a ((min ((((1+a+3*1-3*1)/2))) ((((1+b)/2))+2*1-1))):=by omega
lemma dMD{a b c:ℤ}(h:((((1:ℤ)=1)/\(a=1)/\(b=(-2)))->(c>=0))):c5d a b c:=by omega
lemma dME{a b:ℤ}:baY ((min (a) (b))):=by omega
lemma dMF{a b:ℤ}:cDU ((max (0) (-1+a+((min ((((1+a+3*1-3*0)/2))) ((((1+b)/2))+2*1-0)))))) a ((min ((((1+a+3*1-3*0)/2))) ((((1+b)/2))+2*1-0))):=by omega
lemma dMG{a b c d:ℤ}:XW ((min (((max (0) (-1+a+((min ((((1+a+3*1-3*0)/2))) ((((1+b)/2))+2*1-0))))))) (1+c+2*d))) ((max (0) (-1+a+((min ((((1+a+3*1-3*0)/2))) ((((1+b)/2))+2*1-0)))))):=by omega
lemma dMH{a b:ℤ}(h:(((a-b)%4)=0)):a6U a b (((a-b)/4)):=by omega
lemma dMI{a b:ℤ}:bfr (((a-b)/2)):=by omega
lemma dMJ{b c d e f l m g j k a:ℤ}(h:dRW b c d e f l m g j k a):kiD b c d e f g j k a:=by omega
lemma dMK{b c d e f l m g j k a:ℤ}(h:dRY b c d e f l m g j k a):0<=16*b+-5*c+-2*d+-9*e+5*f+8*g+-3*j+-24*k+3*a:=by omega
lemma dML{a b c d e f:ℤ}(h:dRV a b c d e f):kik a b c d e f:=by omega
lemma dMM{a b c d e:ℤ}:0<=((max (0) (4*a+2*b-2*c-d-2*e))):=by omega
lemma dMN{c d a b e f g:ℤ}:acR ((max (2*c+d+3*0) (((max (8*a+4*b+4*0-0) (4*a+2*b+4*c+2*d+2*0-4*e-2*f-g)))))) ((max (8*a+4*b+4*0-0) (4*a+2*b+4*c+2*d+2*0-4*e-2*f-g))):=by omega
lemma dMO{a b c d:ℤ}:XW ((min ((((1+2*a+b+3*0-3*0)/2))) (c+d+2*0-0))) (((1+2*a+b+3*0-3*0)/2)):=by omega
lemma dMP{a b c d:ℤ}:0<=((max (0) (-1+2*a+b+((min ((((1+2*a+b+3*0-3*0)/2))) (c+d+2*0-0)))))):=by omega
lemma dMQ{a b c d e f g h:ℤ}:kid ((max (0) (-2*a-b+2*c-d-e-f+2*g+h-0))) a b c d e f g h:=by omega
lemma dMR{a b c d e f g h:ℤ}:ahz ((max (0) (-2*a-b+2*c-d-e-f+2*g+h-0))) (((1+((max (0) (-2*a-b+2*c-d-e-f+2*g+h-0))))/2)):=by omega
lemma dMS{c d e a b f g j k:ℤ}(h:((((((2*c)+d)+(2*e))-((2*a)+b))<(a+b))->(((((((2*c)+d)+(2*e))-((2*a)+b))-(0:ℤ))-((2*f)+g))=(2*(j+(8*k)))))):kht c d e a b f g j k:=by omega
lemma dMT{a b c:ℤ}:kiH ((max (0) (-a-2*b-2*c))) a b c:=by omega
lemma dMU{a b c d:ℤ}(h:cDN a b c d):XW a ((max (0) (-b-2*c-2*d))):=by omega
lemma dMV{a:ℤ}:gM2 a:=by omega
lemma dMW{a:ℤ}:dSl a:=by omega
lemma dMX{a b:ℤ}:gMt a b (((a-b)/2)):=by omega
lemma dMY{a b:ℤ}:b6K (((a-b)/2)):=by omega
lemma dMZ{a b c:ℤ}:0<=((max (0) (a-(((1+b)/2))-c-1+1))):=by omega
lemma dM0{a:ℤ}:baV (((1+a)/2)):=by omega
lemma dM1{a b:ℤ}:bLj (((a-b)/2)):=by omega
lemma dM2{a b:ℤ}:c40 (((a-b)/2)):=by omega
lemma dM3{a:ℤ}:bZa (((a)/8)):=by omega
lemma dM4{a b c d e:ℤ}(h:asE 1 a b c d e):gMK a b c d e:=by omega
lemma dM5{c a d b:ℤ}:0<=((max (-8*c-a-32*d) (-8*0-16*b-a)))+16*b+a:=by omega
lemma dM6{b a c d:ℤ}:0<=((max (-8*b-a-32*c) (-8*1-16*d-a)))+8*b+a+32*c:=by omega
lemma dM7{a b c d e f g:ℤ}(h:((a>0)->(((((2*b)+c)+(0:ℤ))-(1:ℤ))<=(((2*d)+e)+(2*(f+(2*((8*(0:ℤ))+(16*g))))))))):kiV a b c d e f g:=by omega
lemma dM8{a b c d e f g:ℤ}:0<=-3+((max (8*a+4*b+4*1-1) (4*a+2*b+4*c+2*d+2*1-4*e-2*f-g)))+-8*a+-4*b:=by omega
lemma dM9{a b c d e f g:ℤ}(h:((a>0)->(((((2*b)+c)+(1:ℤ))-(1:ℤ))<=(((2*d)+e)+(2*(f+(2*((8*(0:ℤ))+(16*g))))))))):eUX a b c d e f g:=by omega
lemma dNa{a b c d e f g j:ℤ}(h:bZF a b c d e f g j):kih a b c d e f g j:=by omega
lemma dNb{b c d e f m g j k l a:ℤ}(h:kgO b c d e f m g j k l a):kil b c d e f g j k l a:=by omega
lemma dNc{c d e a b f g j k:ℤ}(h:((((((2*c)+d)+(2*e))-((2*a)+b))<(a+b))->(((((((2*c)+d)+(2*e))-((2*a)+b))-(0:ℤ))-((2*f)+g))=(2*(j+(32*k)))))):khK c d e a b f g j k:=by omega
lemma dNd{a:ℤ}:bjC a ((if 0<8*0+16*a then 1 else 0)):=by omega
lemma dNe{c d a b:ℤ}(h:(((1:ℤ)=1)->((c=(if (d>0) then 1 else 0))/\(a=(if (((8*(0:ℤ))+(16*b))>0) then 1 else 0))))):acR a ((if 0<8*0+16*b then 1 else 0)):=by omega
lemma dNf{a b:ℤ}:kiX (((a)/2)) b:=by omega
lemma dNg{a b:ℤ}(h:bLt a b):0<=2*a+-1*b:=by omega
lemma dNh{a b c d:ℤ}:cjM ((max ((((1-2*a+2*b-c+2*d)/2))) (0))) (((1-2*a+2*b-c+2*d)/2)):=by omega
lemma dNi{a b c d:ℤ}(h:am2 a b c d):(0<=-8+a+-16*b\/0<=(-1)*c+d+2*((min (a) (8+16*b)))):=by omega
lemma dNj{a b c d:ℤ}:0<=((max ((((-2-2*a+2*b-c+2*d)/2))) (0))):=by omega
lemma dNk{a b c d:ℤ}:cjM ((max ((((-2-2*a+2*b-c+2*d)/2))) (0))) (((-2-2*a+2*b-c+2*d)/2)):=by omega
lemma dNl{a b:ℤ}(h:aYb a b):eVa a b:=by omega
lemma dNm{e f b a c g d j k:ℤ}(h:(((((((((((((2*(2*e))-(((2*((2*f)+1))+0)-(((2*b)+1)+(2*a))))-(3*((-(c-(32*g)))-((16*d)+8))))+(2*j))+(3*b))+((2*b)+1))+0)+k)-c)+(2*(a-(a%2))))+(2*(((16*d)+8)-8)))+2)<0)):kif e f b a c g d j k (((a)/2)):=by omega
lemma dNn{a b c d e f:ℤ}(h:bLd a b c d e f):eUQ a b c d ((max ((((2*a+2*b-e-2*c)/2))) (0))) f:=by omega
lemma dNo{a b:ℤ}(h:bLv a b):eVa a b:=by omega
lemma dNp{a b c d e:ℤ}(h:((((a-((2*b)+0))+((((2*c)+0)+1)+(d-(32*e))))%2)=0)):dSo a b c d e (((1+a-2*b+2*c+d-32*e)/2)):=by omega
lemma dNq{a b c d e f:ℤ}(h:bLf a b c d e f):eUQ a b c d ((max ((((2*a+2*b-e-2*c)/2))) (0))) f:=by omega
lemma dNr{a b c:ℤ}:0<=3+a+b+c+4*(((-a-b-c)/4)):=by omega
lemma dNs{d a b c:ℤ}:ckb ((max (4*(((d-a)/4))+2*a) (4*(((-b-c-a)/4))+2*a))) (((-b-c-a)/4)) a:=by omega
lemma dNt{a b:ℤ}:bTL a b (((a-b)/8)):=by omega
lemma dNu{a:ℤ}:auV ((((((a)/4)))/2)):=by omega
lemma dNx{a e b f c d:ℤ}(h:((((-((a/2)%2))-(e/2))<=b)\/((((f/2)-(a/2))-(((c-d)/2)%2))<=b))):bLx (((a)/2)) ((((((a)/2)))/2)) (((e)/2)) b (((f)/2)) (((c-d)/2)) ((((((c-d)/2)))/2)):=by omega
lemma dNy{a b:ℤ}:bZV ((((((a-b)/2)))/2)):=by omega
lemma dNz{a b:ℤ}:bfu ((((((a-b)/2)))/2)):=by omega
lemma eLJ{a b c:ℤ}:kiJ a b c:=by omega
lemma eLO{a:ℤ}:khS a:=by omega
lemma eLP{a:ℤ}:dSb (((1+a)/2)):=by omega
lemma eLR{a b:ℤ}:kiY a b (((a-b)/8)):=by omega
lemma eLS{a:ℤ}:(0<=96+-1*a\/0<=-97+a):=by omega
lemma eLX{a b c:ℤ}:bvT ((max (0) (a-(((1+b)/2))-c))) (((1+((max (0) (a-(((1+b)/2))-c))))/2)):=by omega
lemma eLY{a:ℤ}:bfu (((a)/4)):=by omega
lemma eLZ{a b c:ℤ}:bZa (((1+((max (0) (a-(((1+b)/2))-c-1+0))))/2)):=by omega
lemma eL0{a b:ℤ}(h:((a=1)->(b<=1))):gMW a b:=by omega
lemma eL1{a b c d:ℤ}:gMr a b c d:=by omega
lemma eL2{a:ℤ}:a6R a (((1+a)/2)):=by omega
lemma eL3{a b:ℤ}:gMO a b (((a+b)/2)):=by omega
lemma eL4{a b:ℤ}:baY (((a+b)/2)):=by omega
lemma eL5{a:ℤ}:c4Y (((a)/2)):=by omega
lemma eL6{a b c:ℤ}:khB a (((a)/2)) b c:=by omega
lemma eL7{a:ℤ}:cDI (((1+a)/2)):=by omega
lemma eL8{a b c:ℤ}:b6L (((1+((max (0) (a-(((1+b)/2))-c))))/2)):=by omega
lemma eL9{a:ℤ}:(0<=-43+-1*a\/0<=42+a):=by omega
lemma eMa{a:ℤ}:(0<=-42+-1*a\/0<=41+a):=by omega
lemma eMb{a b c:ℤ}:baW (((1+((max (0) (a-(((1+b)/2))-c))))/2)):=by omega
lemma eMc{a b c d e:ℤ}(h:bC2 a b c d e):(0<=(-1)*a+-1*b+c+d\/0<=e+-1*((max (0) (-((min (a+b) (c+d))))))):=by omega
lemma eMd{a b c:ℤ}:dR9 (((a)/2)) b c:=by omega
lemma eMe{a b:ℤ}:c41 (((a-b)/2)):=by omega
lemma eMf{a b:ℤ}:bTL a (((a)/2)) b:=by omega
lemma eMg{a:ℤ}:ahz a (((1+a+3*0-3*0)/2)):=by omega
lemma eMh{a:ℤ}:aaJ a (((1+a+3*0-3*0)/2)):=by omega
lemma eMi{a b:ℤ}:XW ((min ((((1+a+3*0-3*0)/2))) ((((1+b)/2))+2*0-0))) (((1+a+3*0-3*0)/2)):=by omega
lemma eMj{b a:ℤ}:XW ((min ((((1+b+3*0-3*0)/2))) ((((1+a)/2))+2*0-0))) (((1+a)/2)):=by omega
lemma eMk{a b:ℤ}:am1 ((min ((((1+a+3*0-3*0)/2))) ((((1+b)/2))+2*0-0))) (((1+a+3*0-3*0)/2)) (((1+b)/2)):=by omega
lemma eMl{a b:ℤ}:0<=((max (0) (-1+a+((min ((((1+a+3*0-3*0)/2))) ((((1+b)/2))+2*0-0)))))):=by omega
lemma eMm{a b:ℤ}:bC4 ((max (0) (-1+a+((min ((((1+a+3*0-3*0)/2))) ((((1+b)/2))+2*0-0)))))) a ((min ((((1+a+3*0-3*0)/2))) ((((1+b)/2))+2*0-0))):=by omega
lemma eMn{a b c d:ℤ}:(0<=((min (((max (0) (-1+a+((min ((((1+a+3*0-3*0)/2))) ((((1+b)/2))+2*0-0))))))) (0+c+2*d)))+-1*((max (0) (-1+a+((min ((((1+a+3*0-3*0)/2))) ((((1+b)/2))+2*0-0))))))\/0<=((min (((max (0) (-1+a+((min ((((1+a+3*0-3*0)/2))) ((((1+b)/2))+2*0-0))))))) (0+c+2*d)))+-1*c+-2*d):=by omega
lemma eMo{b c a d:ℤ}(h:aGN 0 b c a d):(0<=(-1)*b+2*c+4*a\/0<=(-1)*d+a):=by omega
lemma eMp{a b c d e f g:ℤ}(h:bpg a b c d e f g):gMD c e f a b d g:=by omega
lemma eMq{a b c d e f g j:ℤ}(h:bvS a b c d e f g j):c46 j a b c d e f g:=by omega
lemma eMr{b d e f c a g:ℤ}(h:((b>0)->(((((((2*(d+(2*((e-f)+f))))+(2*c))+a)+0)-0)-b)>=(min (max 0 ((a+(min (((a+(3*(0-0)))+1)/2) (((((b+1)/2)+0)-0)+0)))-1)) ((0+g)+(2*c)))))):c42 b d e c a ((min (((max (0) (-1+a+((min ((((1+a+3*0-3*0)/2))) ((((1+b)/2))+2*0-0))))))) (0+g+2*c))):=by omega
lemma eMs{a b:ℤ}(h:(((a-b)%2)=0)):ahR a b (((a-b)/2)):=by omega
lemma eMt{b a:ℤ}:0<=1+-1*((min ((((1+b+3*1-3*1)/2))) ((((1+a)/2))+2*1-1)))+(((1+a)/2)):=by omega
lemma eMu{a b c d:ℤ}:XW ((min (((max (0) (-1+a+((min ((((1+a+3*1-3*1)/2))) ((((1+b)/2))+2*1-1))))))) (1+c+2*d))) ((max (0) (-1+a+((min ((((1+a+3*1-3*1)/2))) ((((1+b)/2))+2*1-1)))))):=by omega
lemma eMv{a b c:ℤ}:dR9 a b c:=by omega
lemma eMw{a b:ℤ}:(0<=-1+-1*a+-3*b\/0<=a+3*b):=by omega
lemma eMz{a b c d e:ℤ}(h:bC2 a b c d e):(0<=a+b+-1*c+-1*d\/0<=e+-1*((max (0) (-((min (a+b) (c+d))))))):=by omega
lemma eMA{b c d e a:ℤ}(h:asE 0 b c d e a):(0<=a+-1*e\/0<=4*a+-1*b+-1*c+2*d):=by omega
lemma eMB{a b:ℤ}:baV (((a+b)/2)):=by omega
lemma eMC{a:ℤ}(h:((a%2)=0)):afv a (((a)/2)):=by omega
lemma eMD{b c d e a:ℤ}(h:asE 1 b c d e a):(0<=-1+a+-1*e\/0<=4*a+-1*b+-1*c+2*d):=by omega
lemma eME{a b:ℤ}:(0<=((min (a) (2*0+4*b)))+-1*a\/0<=((min (a) (2*0+4*b)))+-4*b):=by omega
lemma eMF{a b c d e:ℤ}:0<=a+-2*b+-1*c+-2*d+-16*e+-2*(((a+2*0-2*b-c-2*d-16*e)/2)):=by omega
lemma eMG{a b c d e f g j:ℤ}(h:bZf a b c d e f g j):(0<=a+-1*f+-1*g+j\/0<=a+-2*b+-1*c+-2*d+-16*e):=by omega
lemma eMH{a b c d:ℤ}(h:khY a b c d):eUK a ((min (b) (2*0+4*c))) d:=by omega
lemma eMI{a b c:ℤ}:0<=((max (0) (-a-2*b-2*c)))+a+2*b+2*c:=by omega
lemma eMJ{a b c d:ℤ}(h:cDN a b c d):acR a ((max (0) (-b-2*c-2*d))):=by omega
lemma eMK{a b c d e:ℤ}:0<=(-1)*((min (a+b) (2*c+d+2*e-2*a-b)))+a+b:=by omega
lemma eML{a b c d e:ℤ}:0<=(-1)*((min (a+b) (2*c+d+2*e-2*a-b)))+2*c+d+2*e+-2*a+-1*b:=by omega
lemma eMM{a b c d e f g:ℤ}:0<=((max (8*a+4*b+4*0-0) (4*a+2*b+4*c+2*d+2*0-4*e-2*f-g)))+-4*a+-2*b+-4*c+-2*d+4*e+2*f+g:=by omega
lemma eMN{a b c d:ℤ}:gMS ((max (0) (-1+2*a+b+((min ((((1+2*a+b+3*0-3*0)/2))) (c+d+2*0-0)))))) a b ((min ((((1+2*a+b+3*0-3*0)/2))) (c+d+2*0-0))):=by omega
lemma eMO{a b f g c d e:ℤ}:0<=(-1)*((min (((max (0) (-1+2*a+b+((min ((((1+2*a+b+3*0-3*0)/2))) (f+g+2*0-0))))))) (0+2*c+d+2*e)))+2*c+d+2*e:=by omega
lemma eMP{e a b c d f g j:ℤ}(h:bZf e a b c d f g j):(0<=(-1)*e+2*a+b+2*c+16*d\/0<=(-1)*f+-1*g+j+2*a+b+2*c+16*d):=by omega
lemma eMQ{a b c d j k e f g:ℤ}(h:bZJ a b c d j k e f g):kh1 a c g d b e f:=by omega
lemma eMR{a b:ℤ}(h:kiq a b):awx a b:=by omega
lemma eMS{c d e f g m n j k l a b:ℤ}(h:dRZ c d e f g m n j k l a b):0<=8*c+-3*d+-1*e+-4*f+2*g+4*j+-1*k+-8*l+a+b:=by omega
lemma eMT{a b e g j f c d k:ℤ}(h:((((2*a)+b)>0)->(((((((2*(e+(2*((((2*(0:ℤ))+(4*g))-(2*j))+(2*j)))))+(2*f))+((2*c)+d))+(0:ℤ))-(0:ℤ))-((2*a)+b))>=(min (max 0 ((((2*c)+d)+(min (((((2*c)+d)+(3*((0:ℤ)-(0:ℤ))))+1)/2) ((((a+b)+(0:ℤ))-(0:ℤ))+(0:ℤ))))-1)) (((0:ℤ)+((2*e)+k))+(2*f)))))):(0<=(-2)*a+-1*b\/0<=2*e+16*g+2*f+2*c+d+-2*a+-1*b+-1*((min (((max (0) (-1+2*c+d+((min ((((1+2*c+d+3*0-3*0)/2))) (a+b+2*0-0))))))) (0+2*e+k+2*f)))):=by omega
lemma eMU{b d e c f g j k l m a:ℤ}(h:dR2 b d e c f g j k l m a):0<=(-1)*b+d+8*e+(((1+((max (0) (-2*c-f+2*b-g-j-k+2*l+m-0))))/2))+2*a+-1*c:=by omega
lemma eMV{a b c d e f g h:ℤ}:aMc (((1+((max (0) (-2*a-b+2*c-d-e-f+2*g+h-0))))/2)):=by omega
lemma eMW{a b:ℤ}(h:dSe a b):(0<=-1+-1*a\/0<=(-1)*b):=by omega
lemma eMX{d e f g j k m l b c a:ℤ}(h:bZW d e f g j k m l b c a):(0<=-2+l+8*b+c+d+e+-4*g\/0<=8*b+c+-1*f+-1*k+-2*j+-2*a):=by omega
lemma eMY{b a c d:ℤ}:kim ((max (-2*b-a-8*c) (-2*1-4*d-a))) b a c d:=by omega
lemma eMZ{b c a d e f g:ℤ}(h:((b>0)->((b<=(max ((-(2*c))-(a+(8*d))) ((-((2*(1:ℤ))+(4*e)))-a)))/\((4*b)<=(max (f-(4*(2*c))) ((-g)-(4*a))))))):aMd b ((max (-2*c-a-8*d) (-2*1-4*e-a))):=by omega
lemma eM0{a:ℤ}:dSy a:=by omega
lemma eM1{a:ℤ}:b6J (((a)/2)):=by omega
lemma eM2{a:ℤ}:gMu a:=by omega
lemma eM3{a:ℤ}:gMl a:=by omega
lemma eM4{a:ℤ}:eVf a:=by omega
lemma eM5{a:ℤ}:b6J (((1+a)/2)):=by omega
lemma eM6{a:ℤ}:eUG (((a)/2)):=by omega
lemma eM7{a b:ℤ}:b6J (((a-b)/2)):=by omega
lemma eM8{a b:ℤ}:b6L (((a-b)/2)):=by omega
lemma eM9{a:ℤ}:khG a:=by omega
lemma eNa{a:ℤ}:gMs a:=by omega
lemma eNb{a b:ℤ}:b6F (((a-b)/8)) (((a-b)/16)):=by omega
lemma eNc{a b c d e:ℤ}:kiC ((max (a+3*1) (((max (4*b+4*1-1) (2*b+a+2*1-c)))))) d e:=by omega
lemma eNd{a b:ℤ}:a6R (((a)/2)) b:=by omega
lemma eNe{a e b c d:ℤ}(h:bZI a e b c d):eVd d b a c:=by omega
lemma eNf{a b c d e f:ℤ}(h:bZc a b c d e f):kiI a b c d e f:=by omega
lemma eNg{c d a b e f g:ℤ}:acR ((max (2*c+d+3*1) (((max (8*a+4*b+4*1-1) (4*a+2*b+4*c+2*d+2*1-4*e-2*f-g)))))) ((max (8*a+4*b+4*1-1) (4*a+2*b+4*c+2*d+2*1-4*e-2*f-g))):=by omega
lemma eNh{a b c d e f g j k:ℤ}(h:kgQ a b c d e f g j k):0<=1+-1*((min (a+b) (2*c+d+2*e-2*a-b)))+2*f+g+2*j+64*k:=by omega
lemma eNi{c d e f g n j k l m a b:ℤ}(h:kgR c d e f g n j k l m a b):0<=16+8*c+-2*d+e+-5*f+2*g+4*j+2*k+-1*l+-32*m+2*a+4*b:=by omega
lemma eNj{b c d e f m g j k l a:ℤ}(h:kgN b c d e f m g j k l a):0<=265+148*b+-16*c+-2*d+-92*e+48*f+50*g+50*j+-3*k+-96*l+25*a:=by omega
lemma eNk{a b c d e f g:ℤ}:(0<=(-1)*((max (0) (2*a+b+2*c-d-e-2*f-g-1+0)))\/0<=-1+-1*((max (0) (2*a+b+2*c-d-e-2*f-g-1+0)))+2*a+b+2*c+-1*d+-1*e+-2*f+-1*g):=by omega
lemma eNl{a b c d e f g:ℤ}:ahz ((max (0) (2*a+b+2*c-d-e-2*f-g-1+0))) (((1+((max (0) (2*a+b+2*c-d-e-2*f-g-1+0))))/2)):=by omega
lemma eNm{a b c d e f g j k l:ℤ}(h:kgM a b c d e f g j k l):dSd a b c d e f g (((1+((max (0) (2*a+b+2*c-j-k-2*d-e-1+0))))/2)) l:=by omega
lemma eNn{c d e f g n j k l m a b:ℤ}(h:kgP c d e f g n j k l m a b):0<=37+21*c+-4*d+-2*e+-12*f+4*g+4*j+4*k+3*l+-1*m+-32*a+2*b:=by omega
lemma eNo{c d e a b f g j k:ℤ}(h:((((((2*c)+d)+(2*e))-((2*a)+b))<(a+b))->(((((((2*c)+d)+(2*e))-((2*a)+b))-(1:ℤ))-((2*f)+g))=(2*(j+(32*k)))))):kij c d e a b f g j k:=by omega
lemma eNp{c a d b:ℤ}:0<=8+((max (-8*c-a-32*d) (-8*1-16*b-a)))+16*b+a:=by omega
lemma eNq{b a c d:ℤ}:kiW ((min (8*b+a+32*c) (8*0+16*d+a))) b a c d:=by omega
lemma eNr{b a c d:ℤ}:bjF ((max (0) (-((min (8*b+a+32*c) (8*0+16*d+a)))))) ((min (8*b+a+32*c) (8*0+16*d+a))):=by omega
lemma eNs{a b c d e:ℤ}(h:kgF a b c d e):(0<=(-1)*a+-4*c+2*d\/0<=(-1)*e+((max (0) (-((min (8*a+b+32*c) (8*0+16*d+b))))))):=by omega
lemma eNt{a b:ℤ}:XW ((min (a) (8*0+16*b))) a:=by omega
lemma eNu{b a:ℤ}:0<=(-1)*((min (b) (8*0+16*a)))+16*a:=by omega
lemma eNv{a b:ℤ}:(0<=((min (a) (8*0+16*b)))+-1*a\/0<=((min (a) (8*0+16*b)))+-16*b):=by omega
lemma eNw{a b c d:ℤ}(h:kgU a b c d):eUK a ((min (b) (8*0+16*c))) d:=by omega
lemma eNx{a b c d e f:ℤ}(h:bCN a b c d e f):gMa a b c d e f:=by omega
lemma eNy{a b c d e f:ℤ}(h:bCN a b c d e f):gMc a b c d e f:=by omega
lemma eNz{a b:ℤ}:ki5 a (((a)/2)) b:=by omega
lemma eNA{a b c d e:ℤ}(h:((((a-((2*b)+0))+((((2*c)+0)+0)+(d-(32*e))))%2)=0)):0<=(-1)*a+2*b+-2*c+-1*d+32*e+2*(((a-2*b+2*c+d-32*e)/2)):=by omega
lemma eNB{a b:ℤ}:kji a b:=by omega
lemma eNC{a b c d:ℤ}:0<=((max ((((1-2*a+2*b-c+2*d)/2))) (0))):=by omega
lemma eND{a b c d e f:ℤ}(h:bCO a b c d e f):khW a b c d e f:=by omega
lemma eNE{a b c d e f:ℤ}(h:bCO a b c d e f):kh4 a b c d e f:=by omega
lemma eNF{a b c d:ℤ}:acR ((max ((((-1+2*a+2*b-c-2*d)/2))) (0))) (((-1+2*a+2*b-c-2*d)/2)):=by omega
lemma eNG{a b c:ℤ}(h:bLw a b c):0<=-1+-1*a+2*b+2*c:=by omega
lemma eNH{b a c d e f:ℤ}(h:bLh b a c d e f):aMh b a c ((max ((((1-2*d+2*a-e+2*f)/2))) (0))):=by omega
lemma eNI{a b c d e f:ℤ}(h:bZw a b c d e f):khU a b c d e f:=by omega
lemma eNJ{a b c d e f:ℤ}(h:aX7 a b c d e f):gMF a b c d ((max ((((2*a+2*b-e-2*c)/2))) (0))) f:=by omega
lemma eNK{e f b a c g d j k:ℤ}(h:(((((((((((((2*(2*e))-(((2*((2*f)+1))+0)-(((2*b)+1)+(2*a))))-(3*((-(c-(32*g)))-((16*d)+8))))+(2*j))+(3*b))+((2*b)+1))+0)+k)-c)+(2*(a-(a%2))))+(2*(((16*d)+8)-8)))+0)<0)):gL5 e f b a c g d j k (((a)/2)):=by omega
lemma eNL{a b:ℤ}:(0<=-2+((min (2+a) (3+b)))+-1*a\/0<=-3+((min (2+a) (3+b)))+-1*b):=by omega
lemma eNM{a b:ℤ}:0<=1+((max (0) (-1+2*a+((min (2+a) (3+b))))))+-2*a+-1*((min (2+a) (3+b))):=by omega
lemma eNN{a b c:ℤ}:c5a ((min (((max (0) (-1+2*a+((min (2+a) (3+b))))))) (2+2*c))) ((max (0) (-1+2*a+((min (2+a) (3+b)))))) c:=by omega
lemma eNO{b a c d:ℤ}(h:aX5 b a c d):cjS b ((min (((max (0) (-1+2*a+((min (2+a) (3+b))))))) (2+2*c))) a c d:=by omega
lemma eNP{a b c d e f:ℤ}(h:bZw a b c d e f):gL8 a b c d e f:=by omega
lemma eNQ{a b c d e f:ℤ}(h:bCP a b c d e f):gMa a b c d e f:=by omega
lemma eNR{a b c d e f:ℤ}(h:bCP a b c d e f):gMc a b c d e f:=by omega
lemma eNS{a b c d e:ℤ}:0<=-1+a+-2*b+2*c+d+-32*e+-2*(((-1+a-2*b+2*c+d-32*e)/2)):=by omega
lemma eNT{a b c d:ℤ}:0<=(-2)*a+2*b+-1*c+2*d+-2*(((-2*a+2*b-c+2*d)/2)):=by omega
lemma eNU{a b c d:ℤ}:0<=1+2*a+-2*b+c+-2*d+2*(((-2*a+2*b-c+2*d)/2)):=by omega
lemma eNV{a b c d:ℤ}:0<=((max ((((-2*a+2*b-c+2*d)/2))) (0))):=by omega
lemma eNW{a b c d:ℤ}:cjM ((max ((((-2*a+2*b-c+2*d)/2))) (0))) (((-2*a+2*b-c+2*d)/2)):=by omega
lemma eNX{a b c d e:ℤ}(h:((((a-((2*b)+1))+((((2*c)+0)+0)+(d-(32*e))))%2)=0)):0<=1+-1*a+2*b+-2*c+-1*d+32*e+2*(((-1+a-2*b+2*c+d-32*e)/2)):=by omega
lemma eNY{b a c d e f:ℤ}(h:bLi b a c d e f):aMh b a c ((max ((((-2*d+2*a-e+2*f)/2))) (0))):=by omega
lemma eNZ{a b c:ℤ}(h:a0A a b c):0<=1+-1*a+2*b+2*c:=by omega
lemma eN0{a b c d e f:ℤ}(h:bCQ a b c d e f):gL8 a b c d e f:=by omega
lemma eN1{a b c d e f:ℤ}(h:bCQ a b c d e f):gL4 a b c d e f:=by omega
lemma eN2{a b c:ℤ}(h:((((((2*a)+0)+1)+b)-(32*c))≠0)):gL7 a b c:=by omega
lemma eN3{a b c d:ℤ}(h:(((((((2*a)+0)+1)+b)-(32*c))=0)/\(d=0))):dSz a b c:=by omega
lemma eN4{a b c d:ℤ}(h:(((((((2*a)+0)+1)+b)-(32*c))=0)/\(d=0))):dSj a b c:=by omega
lemma eN5{b c d a:ℤ}(h:(((((((2*b)+0)+1)+c)-(32*d))=0)/\(a=0))):0<=(-1)*a:=by omega
lemma eN6{a b c d:ℤ}(h:(((((((2*a)+0)+1)+b)-(32*c))=0)/\(d>0))):dSz a b c:=by omega
lemma eN7{a b c d:ℤ}(h:(((((((2*a)+0)+1)+b)-(32*c))=0)/\(d>0))):dSj a b c:=by omega
lemma eN8{b c d a:ℤ}(h:(((((((2*b)+0)+1)+c)-(32*d))=0)/\(a>0))):0<=-1+a:=by omega
lemma eN9{a b c:ℤ}:c5a ((min (((max (0) (-1+2*a+((min (a) (1+b))))))) (2+2*c))) ((max (0) (-1+2*a+((min (a) (1+b)))))) c:=by omega
lemma eOa{b a c d:ℤ}(h:bK8 b a c d):cjS b ((min (((max (0) (-1+2*a+((min (a) (1+b))))))) (2+2*c))) a c d:=by omega
lemma eOb{a b c d e f:ℤ}(h:bCR a b c d e f):khX a b c d e f:=by omega
lemma eOc{a b c d e f:ℤ}(h:bCR a b c d e f):kh6 a b c d e f:=by omega
lemma eOd{a b c:ℤ}(h:((((((2*a)+1)+1)+b)-(32*c))≠0)):kiT a b c:=by omega
lemma eOe{a b c d e:ℤ}(h:((((a-((2*b)+1))+((((2*c)+1)+1)+(d-(32*e))))%2)=0)):dSo a b c d e (((1+a-2*b+2*c+d-32*e)/2)):=by omega
lemma eOf{a b c d:ℤ}(h:(((((((2*a)+1)+1)+b)-(32*c))=0)/\(d=0))):0<=2+2*a+b+-32*c:=by omega
lemma eOg{a b c d:ℤ}(h:(((((((2*a)+1)+1)+b)-(32*c))=0)/\(d=0))):gM3 a b c:=by omega
lemma eOh{b c d a:ℤ}(h:(((((((2*b)+1)+1)+c)-(32*d))=0)/\(a=0))):0<=(-1)*a:=by omega
lemma eOi{a b c d:ℤ}(h:(((((((2*a)+1)+1)+b)-(32*c))=0)/\(d>0))):0<=2+2*a+b+-32*c:=by omega
lemma eOj{a b c d:ℤ}(h:(((((((2*a)+1)+1)+b)-(32*c))=0)/\(d>0))):gM3 a b c:=by omega
lemma eOk{b c d a:ℤ}(h:(((((((2*b)+1)+1)+c)-(32*d))=0)/\(a>0))):0<=-1+a:=by omega
lemma eOl{a b:ℤ}:0<=1+-1*((min (1+a) (2+b)))+a:=by omega
lemma eOm{a b:ℤ}:(0<=-1+((min (1+a) (2+b)))+-1*a\/0<=-2+((min (1+a) (2+b)))+-1*b):=by omega
lemma eOn{a b:ℤ}:alP ((max (0) (2*a+((min (1+a) (2+b)))))) a ((min (1+a) (2+b))):=by omega
lemma eOo{a b c:ℤ}:c5a ((min (((max (0) (2*a+((min (1+a) (2+b))))))) (2+2*c))) ((max (0) (2*a+((min (1+a) (2+b)))))) c:=by omega
lemma eOp{b a c d:ℤ}(h:bK9 b a c d):cjS b ((min (((max (0) (2*a+((min (1+a) (2+b))))))) (2+2*c))) a c d:=by omega
lemma eOq{a b:ℤ}(h:(((a+b)%2)=0)):0<=(-1)*a+-1*b+2*(((a+b)/2)):=by omega
lemma eOr{b c d a e f g j k:ℤ}(h:(((((((((((((74*b)-(8*c))-(92*d))+(24*a))+(38*e))+(6*f))-(24*(a%2)))+(265*0))-(56*0))+(50*g))-(3*j))+(25*k))>=0)):0<=74*b+-8*c+-92*d+38*e+6*f+48*(((a)/2))+50*g+-3*j+25*k:=by omega
lemma eOs{a:ℤ}:gMb a (((a)/4)) (((a)/2)):=by omega
lemma eOt{b c d a e f g j:ℤ}(h:(((((((((((2*b)-(2*c))+(1*d))-(1*a))+(1*e))-(1*(a%2)))+(8*0))+(2*f))-(1*g))+(1*j))>=0)):0<=2*b+-2*c+d+-2*a+e+2*(((a)/2))+2*f+-1*g+j:=by omega
lemma eOu{a b c:ℤ}(h:(((((1*a)+(2*b))+(3*0))+(1*c))>=0)):0<=a+2*b+c:=by omega
lemma eOv{a:ℤ}:c4Y (((a)/4)):=by omega
lemma eOw{a b:ℤ}:0<=a+b+-8*(((a+b)/8)):=by omega
lemma eOx{a b:ℤ}(h:(((a+b)%8)=0)):0<=(-1)*a+-1*b+8*(((a+b)/8)):=by omega
lemma eOz{a:ℤ}:baY (((a)/2)):=by omega
lemma eOA{a b:ℤ}:afv (((a-b)/2)) ((((((a-b)/2)))/2)):=by omega
lemma eOB{a b c d e:ℤ}(h:((((((((6*a)-(3*b))+(2*c))+d)+(22*0))-(4*0))+(5*e))>=0)):0<=6*a+-3*b+2*c+d+5*e:=by omega
lemma eOC{b c a d e f:ℤ}(h:(((((((((2*b)-c)+a)+d)-(a%2))+(7*0))+e)+(2*f))>=0)):0<=2*b+-1*c+d+2*(((a)/2))+e+2*f:=by omega
