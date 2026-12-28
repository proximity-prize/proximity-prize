import ProximityPrize.SubmissionBinaryLower.ThinSite69
set_option Elab.async false
set_option linter.all false
noncomputable section
section
section ProofsEdge73row6_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvn:EdgeRate70:=⟨0,45,-45,-27,39,-55,18,38,14,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8W (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (d:h=16) (W:0<=fund) (S:8*k-4*w-34-31*i<=fund):0<=uvn.value i v k r e g c x D+1*fund:=by
 obtain ⟨L,o,N,p,M,m,n,f,q,H,O,U,F⟩:=j
 obtain ⟨G,V,b,P,s,t,u,B,A,C⟩:=l
 have E:0<=h-16/\0<=16-h:=by clear*-d;omega
 have hg:¬0<g:=by clear*-G d;omega
 suffices answer:0<=45*r-45*e-27*g+39*i-55*v+18*D+38*0+14*c+4*x+1*fund by
  simp only[EdgeRate70.value,uvn,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*0+14*c+4*x+1*fund):=by clear*-hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·(clear*-Q F M m;lia)
 ·obtain b|b:=b
  ·obtain A|A|A:=A
   ·(clear*-K W O U G b N A E M n f H;lia)
   ·obtain B|B|B|B:=B
    ·(clear*-K S Q L O F G V N B A E M H;lia)
    ·(clear*-B A E;lia)
    ·(clear*-K S Q L O U F G V N B E M H;lia)
    ·(clear*-K S Q L U F G V N B A E M H;lia)
   ·obtain C|C|C:=C
    ·obtain P|P:=P
     ·(clear*-K Q W L O F G P C H;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T F P M;lia)
      ·(clear*-K T W L O F G N C H;lia)
    ·(clear*-A C E;lia)
    ·(clear*-A C E;lia)
  ·obtain A|A|A:=A
   ·(clear*-K S L O U G b N A E M f H;lia)
   ·obtain B|B|B|B:=B
    ·(clear*-K S Q L O F G V N B A E M H;lia)
    ·(clear*-B A E;lia)
    ·(clear*-K S Q L O U F G V N B E M H;lia)
    ·(clear*-K S Q L U F G V N B A E M H;lia)
   ·obtain C|C|C:=C
    ·obtain P|P:=P
     ·(clear*-K Q W L O F G P C H;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T F P M;lia)
      ·(clear*-K T W L O F G N C H;lia)
    ·(clear*-A C E;lia)
    ·(clear*-A C E;lia)
private theorem uB8X (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund):0<=uvn.value i v k r e g c x D+1*fund:=by
 obtain ⟨U,V,G,W,H,b,d,K,f,L,M,N,j⟩:=C
 obtain ⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-16/\0<=16-h:=by clear*-A;omega
 have hg:0<g:=by clear*-B A;omega
 suffices answer:0<=45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund by
  simp only[EdgeRate70.value,uvn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund):=by clear*-hn;omega
 (clear*-S F M N B O G P Q H K L;lia)
private theorem uB8Y (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (b:h=16) (H:0<=fund) (O:8*k-4*w-34-31*i<=fund):0<=uvn.value i v k r e g c x D+1*fund:=by
 obtain ⟨P,n,L,o,C,Q,p,S,l,d,E,q,T⟩:=f
 obtain ⟨W,U,s,V,A,t,u,y,z,Ua,Ub,m,K,Uc,M,Ud,Ue,B⟩:=j
 have G:0<=h-16/\0<=16-h:=by clear*-b;omega
 have hg:0<g:=by clear*-W b;omega
 suffices answer:0<=45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund by
  simp only[EdgeRate70.value,uvn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund):=by clear*-hn;omega
 obtain N|N:=lt_or_ge ((r-e)/2) 0
 ·(clear*-N T C Q;lia)
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·(clear*-F N H P E T U V A K G C;lia)
   ·(clear*-A B G;lia)
   ·(clear*-F O E U A L K B G C Q S;lia)
  ·obtain A|A|A:=A
   ·(clear*-F N H P E T U V A K G C;lia)
   ·obtain M|M:=M
    ·(clear*-F N H P E T V A M B Q;lia)
    ·(clear*-F H P E V A L M B C;lia)
   ·(clear*-F O E U A L K B G C Q S;lia)
  ·(clear*-F O H E W L m K B G C S l d;lia)
  ·(clear*-F O H E W L K B G C S d;lia)
private theorem uB8Z (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (f:h=16) (H:0<=fund) (Q:8*k-4*w-34-31*i<=fund):0<=uvn.value i v k r e g c x D+1*fund:=by
 obtain ⟨S,n,T,o,O,q,s,C,E,P,F,K,j⟩:=l
 obtain ⟨L,p,t,U,u,A,y,z,Ua,Ub,Uc,B,V,W,M⟩:=m
 have N:0<=h-16/\0<=16-h:=by clear*-f;omega
 have hg:0<g:=by clear*-L f;omega
 suffices answer:0<=45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund by
  simp only[EdgeRate70.value,uvn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(45*r-45*e-27*g+39*i-55*v+18*D+38*e+14*c+4*x+1*fund):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-G Q H F K U A B V W N O C E;lia)
 ·(clear*-G Q H F L A B V W N O C E P;lia)
 ·obtain b|b:=lt_or_ge e 1
  ·(clear*-G b H S F K L p A B C E P;lia)
  ·obtain d|d:=lt_or_ge ((r-e)/2) 22
   ·(clear*-d n j L A T B N O C E;lia)
   ·obtain M|M:=M
    ·(clear*-G b d H S F K j U A B M N C E;lia)
    ·(clear*-G H S F K L A T B M O C P;lia)
 ·(clear*-G Q F K U A T B V W N o E P;lia)
theorem uAuE (height:h=16):uvn.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8W base cur height pos floor
 ·exact uB8X base cur height pos floor
 ·exact uB8Y base cur height pos floor
 ·exact uB8Z base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row6_94
section ProofsEdge73row6_40
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def utb:EdgeRate70:=⟨3,16,-19,-11,25,-38,8,7,5,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8S (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (f:h=16) (o:0<=fund) (p:8*k-4*w-34-31*i<=fund):0<=utb.value i v k r e g c x D+0*fund:=by
 obtain ⟨O,q,P,s,G,m,n,V,t,H,N,S,C⟩:=j
 obtain ⟨E,W,T,B,u,y,z,F,A,K⟩:=l
 have L:0<=h-16/\0<=16-h:=by clear*-f;omega
 have hg:¬0<g:=by clear*-E f;omega
 suffices answer:0<=3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*0+5*c+2*x by
  simp only[EdgeRate70.value,utb,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have M:0<=-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*0+5*c+2*x):=by clear*-hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·(clear*-Q C G m;lia)
 ·obtain A|A|A:=A
  ·obtain T|T:=T
   ·(clear*-M N S E T P A L G n V H;lia)
   ·(clear*-M O N S E T P A L G V H;lia)
  ·obtain F|F|F|F:=F
   ·(clear*-M Q O N C E W P F A L G H;lia)
   ·(clear*-F A L;lia)
   ·obtain B|B:=B
    ·(clear*-M Q O N S C E W B F L G H;lia)
    ·obtain b|b:=lt_or_ge ((r-e)/2) 1
     ·(clear*-b C B G;lia)
     ·(clear*-M b O N S C E B P F L H;lia)
   ·(clear*-M Q O S C E W P F A L G H;lia)
  ·obtain K|K|K:=K
   ·obtain U|U:=lt_or_ge w 1
    ·obtain B|B:=B
     ·(clear*-M Q U O N C E B A K H;lia)
     ·obtain d|d:=lt_or_ge ((r-e)/2) 1
      ·(clear*-d C B G;lia)
      ·(clear*-M U d O N C E P A K H;lia)
    ·(clear*-M Q U N C E P A K G V H;lia)
   ·(clear*-A K L;lia)
   ·(clear*-A K L;lia)
private theorem uB8T (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=16) (S:0<=fund) (T:8*k-4*w-34-31*i<=fund):0<=utb.value i v k r e g c x D+0*fund:=by
 obtain ⟨F,U,G,V,H,W,K,b,d,L,M,N,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,O,y,z,Ua,Ub⟩:=E
 have P:0<=h-16/\0<=16-h:=by clear*-A;omega
 have hg:0<g:=by clear*-B A;omega
 suffices answer:0<=3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x by
  simp only[EdgeRate70.value,utb,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have Q:0<=-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x):=by clear*-hn;omega
 (clear*-Q F M N B G O P H K L;lia)
private theorem uB8U (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (b:h=16) (l:0<=fund) (m:8*k-4*w-34-31*i<=fund):0<=utb.value i v k r e g c x D+0*fund:=by
 obtain ⟨E,n,N,o,L,W,p,F,d,U,G,q,V⟩:=f
 obtain ⟨P,Q,s,S,B,t,u,y,z,Ua,Ub,H,O,M,Uc,Ud,Ue,A⟩:=j
 have C:0<=h-16/\0<=16-h:=by clear*-b;omega
 have hg:0<g:=by clear*-P b;omega
 suffices answer:0<=3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x by
  simp only[EdgeRate70.value,utb,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x):=by clear*-hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·(clear*-T V L W;lia)
 ·obtain M|M:=M
  ·obtain A|A|A|A:=A
   ·obtain B|B|B:=B
    ·(clear*-K T E G V Q S B N H M C F;lia)
    ·(clear*-B A C;lia)
    ·(clear*-K E G Q B H O A C L W F;lia)
   ·obtain B|B|B:=B
    ·(clear*-K T E G V Q S B N H M C F;lia)
    ·(clear*-K T E G V Q S B H A C L F;lia)
    ·(clear*-K E G Q B H O A C L W F;lia)
   ·(clear*-K E G P N H M A C L F d U;lia)
   ·(clear*-K E G P N H M A C L F U;lia)
  ·obtain A|A|A|A:=A
   ·(clear*-K E G S N H O M A C L F;lia)
   ·(clear*-K E G S N H O M A C L F;lia)
   ·(clear*-K E G P N H O A C L F d U;lia)
   ·(clear*-K E G P N H O A C L F U;lia)
private theorem uB8V (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase370 i v k r e w g a c x D h)
 (f:h=16) (o:0<=fund) (p:8*k-4*w-34-31*i<=fund):0<=utb.value i v k r e g c x D+0*fund:=by
 obtain ⟨K,q,L,s,C,t,u,O,T,P,E,M,j⟩:=m
 obtain ⟨Q,l,U,S,y,A,z,Ua,Ub,Uc,N,B,V,Ud,F⟩:=n
 have G:0<=h-16/\0<=16-h:=by clear*-f;omega
 have hg:0<g:=by clear*-Q f;omega
 suffices answer:0<=3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x by
  simp only[EdgeRate70.value,utb,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(3*k+16*r-19*e-11*g+25*i-38*v+8*D+7*e+5*c+2*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-H K E M S A L B V G C O T;lia)
 ·(clear*-H K E Q l A B V G C O T P;lia)
 ·obtain W|W:=lt_or_ge r 45
  ·(clear*-H W E M Q A L B G C O T P;lia)
  ·obtain F|F:=F
   ·(clear*-H W K E M S A B F G C O T;lia)
   ·obtain b|b:=lt_or_ge k 43
    ·(clear*-H b E M Q A L B F G C O P;lia)
    ·obtain N|N|N|N:=N
     ·(clear*-H K E M S A L N B F G C O;lia)
     ·(clear*-H W K E L N B V F C O P;lia)
     ·(clear*-H b K E M Q L N B F G C P;lia)
     ·obtain d|d:=lt_or_ge ((r-e)/2) 23
      ·(clear*-b d j Q A B F G C;lia)
      ·obtain U|U:=U
       ·(clear*-H K E M U S A L B F G C O;lia)
       ·(clear*-H d K E M j l U S L N B F G;lia)
 ·(clear*-H K E M S A L B V G C T P;lia)
theorem uAdw (height:h=16):utb.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8S base cur height pos floor
 ·exact uB8T base cur height pos floor
 ·exact uB8U base cur height pos floor
 ·exact uB8V base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row6_40
end
section
section ProofsTEdgeCost3x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDM0 (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase070 i v k r e w g a c x D h)
 (b:h=16):0<=uyL.value i v k r e g c x D:=by
 obtain ⟨K,d,M,E,f,P,S,U,j,F,L,N,l⟩:=V
 obtain ⟨G,T,O,A,m,n,o,C,p,B⟩:=W
 have Q:0<=h-16/\0<=16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x by
  simp only[EdgeRate70.value,uyL,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x):=by clear*-hn;omega
 obtain B|B|B:=B
 ·obtain A|A:=A
  ·(clear*-H K L G A B E P S F;lia)
  ·(clear*-H K L G A M B E S F;lia)
 ·obtain O|O:=O
  ·(clear*-H L N G O M B Q E S U F;lia)
  ·(clear*-H K L N G O M B Q E U F;lia)
 ·obtain C|C|C|C:=C
  ·(clear*-H K L G T M C B Q E P F;lia)
  ·(clear*-C B Q;lia)
  ·obtain A|A:=A
   ·(clear*-H K L N G T A C E P F;lia)
   ·(clear*-H K L N G A M C E F;lia)
  ·obtain A|A:=A
   ·(clear*-H K N G T A C B E P F;lia)
   ·(clear*-H K N G A M C B E F;lia)
private theorem uDM1 (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=16):0<=uyL.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x by
  simp only[EdgeRate70.value,uyL,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x):=by clear*-hn;omega
 (clear*-P C H K L M E N O F G;lia)
private theorem uDM2 (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase270 i v k r e w g a c x D h)
 (j:h=16):0<=uyL.value i v k r e g c x D:=by
 obtain ⟨C,l,M,m,f,P,n,E,W,S,F,o,V⟩:=b
 obtain ⟨T,G,p,Q,B,q,s,t,u,y,z,H,N,O,Ua,Ub,Uc,A⟩:=d
 have K:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x by
  simp only[EdgeRate70.value,uyL,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x):=by clear*-hn;omega
 obtain O|O:=O
 ·obtain A|A|A|A:=A
  ·obtain B|B|B:=B
   ·(clear*-L C F G Q B M H N K P E;lia)
   ·(clear*-B A K;lia)
   ·(clear*-L C F G B M H N A K P E;lia)
  ·obtain U|U:=lt_or_ge ((r-e)/2) 0
   ·(clear*-U V f P;lia)
   ·obtain B|B|B:=B
    ·(clear*-L U C F V G Q B M H N K E;lia)
    ·(clear*-L U C F V G Q B H A P E;lia)
    ·(clear*-L C F G B M H N A K P E;lia)
  ·(clear*-L C F T G M H O A K E W S;lia)
  ·(clear*-L C F T G M H O A K E S;lia)
 ·obtain A|A|A|A:=A
  ·(clear*-L C F G Q M H N O A K E;lia)
  ·(clear*-L C F G Q M H N O A K E;lia)
  ·(clear*-L C F T G M H N A K E W S;lia)
  ·(clear*-L C F T G M H N A K E S;lia)
private theorem uDM3 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase370 i v k r e w g a c x D h)
 (o:h=16):0<=uyL.value i v k r e g c x D:=by
 obtain ⟨E,m,n,T,p,q,s,F,M,O,B,K,f⟩:=j
 obtain ⟨U,P,Q,S,t,A,u,y,z,Ua,G,L,V,b,N⟩:=l
 have H:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x by
  simp only[EdgeRate70.value,uyL,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have C:0<=-1-(2*k+13*r+3*e-9*g+18*i-19*v+6*D+5*c+1*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-C E B K S A L V b H T F M;lia)
 ·(clear*-C E B U A L V b H T F M O;lia)
 ·obtain N|N:=N
  ·obtain W|W:=lt_or_ge r 45
   ·(clear*-C W m B K U A L H T F M O;lia)
   ·obtain G|G|G|G:=G
    ·(clear*-C E B K P S A G L N H F M;lia)
    ·(clear*-C W E B U P A G L V F M O;lia)
    ·(clear*-C E B K U P G L N H F M O;lia)
    ·obtain Q|Q:=Q
     ·(clear*-C E B K P Q S A L N H F M;lia)
     ·obtain d|d:=lt_or_ge ((r-e)/2) 23
      ·(clear*-C W d E B K f Q S G N H F;lia)
      ·(clear*-C d E B K f P Q S G H T F;lia)
  ·(clear*-C E B K U P A n L N H F O;lia)
 ·(clear*-C E B K S A L V b H T M O;lia)
theorem uB9T (height:h=16):uyL.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDM0 base cur height
 ·exact uDM1 base cur height
 ·exact uDM2 base cur height
 ·exact uDM3 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost3x70
section ProofsTEdgeCost0x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMQ (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase070 i v k r e w g a c x D h)
 (f:h=4):0<=uyC.value i v k r e g c x D:=by
 obtain ⟨K,j,N,l,O,Q,W,U,m,E,L,S,T⟩:=b
 obtain ⟨F,V,G,A,n,o,p,C,q,B⟩:=d
 have M:0<=h-4/\0<=4-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x by
  simp only[EdgeRate70.value,uyC,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x):=by clear*-hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·(clear*-P T O Q;lia)
 ·obtain B|B|B:=B
  ·obtain A|A:=A
   ·(clear*-H P K L T F A B Q W E;lia)
   ·obtain G|G:=G
    ·(clear*-H K L F G A N B O U E;lia)
    ·(clear*-H K L F G A N B O U E;lia)
  ·obtain G|G:=G
   ·(clear*-H L S F G N B M O W U E;lia)
   ·(clear*-H K L S F G N B M O U E;lia)
  ·obtain C|C|C|C:=C
   ·obtain A|A:=A
    ·(clear*-H P K L T F V A C B M Q E;lia)
    ·(clear*-H K L F A N C B M O E;lia)
   ·(clear*-C B M;lia)
   ·obtain A|A:=A
    ·(clear*-H P K L S T F V A C M Q E;lia)
    ·(clear*-H K L S F A N C M O E;lia)
   ·(clear*-H P K S T F V N C B M Q E;lia)
private theorem uDMR (M:EdgeCore70 i v k r e w g a c x D h) (N:EdgeCase170 i v k r e w g a c x D h)
 (U:h=4):0<=uyC.value i v k r e g c x D:=by
 obtain ⟨B,V,O,W,C,b,P,Q,d,E,F,G,f⟩:=M
 obtain ⟨H,S,j,l,m,n,o,p,q,s,t,T,A,u,y,z⟩:=N
 have K:0<=h-4/\0<=4-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x by
  simp only[EdgeRate70.value,uyC,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x):=by clear*-hn;omega
 obtain A|A:=A
 ·(clear*-L B F G H S T A K C Q E;lia)
 ·(clear*-L B F G H O A K C P E;lia)
private theorem uDMS (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase270 i v k r e w g a c x D h)
 (q:h=4):0<=uyC.value i v k r e g c x D:=by
 obtain ⟨H,s,O,t,K,l,u,C,m,d,E,y,P⟩:=n
 obtain ⟨b,U,B,M,Q,z,Ua,Ub,Uc,Ud,Ue,F,S,N,T,p,V,A⟩:=o
 have L:0<=h-4/\0<=4-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x by
  simp only[EdgeRate70.value,uyC,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x):=by clear*-hn;omega
 obtain W|W:=lt_or_ge ((r-e)/2) 0
 ·(clear*-W P K l;lia)
 ·obtain N|N:=N
  ·obtain A|A|A|A:=A
   ·obtain Q|Q|Q:=Q
    ·(clear*-G W H E P U M Q F S L K C;lia)
    ·(clear*-Q A L;lia)
    ·(clear*-G W H E P U Q F S A L K C;lia)
   ·obtain T|T:=T
    ·obtain B|B:=B
     ·(clear*-G W H E P B M F S N T C;lia)
     ·(clear*-G W H E P B M F T A l C;lia)
    ·obtain B|B:=B
     ·(clear*-G H E B M O F N T K C;lia)
     ·(clear*-G H E B M O F T A K C;lia)
   ·(clear*-G H E b O F N A L K C m d;lia)
   ·(clear*-G H E b O F N A L K C d;lia)
  ·obtain A|A|A|A:=A
   ·(clear*-G H E U M F S N A L K C;lia)
   ·obtain B|B:=B
    ·(clear*-G H E U B M F S N L K C;lia)
    ·(clear*-G H E U B M F N A L K C;lia)
   ·(clear*-G H E b O F S A L K C m d;lia)
   ·obtain f|f:=lt_or_ge i 1
    ·obtain V|V:=V
     ·(clear*-G H E M O F p V A L K C;lia)
     ·obtain j|j:=lt_or_ge ((r-e)/2) 4
      ·(clear*-f j P b A L K;lia)
      ·obtain B|B:=B
       ·(clear*-G H E B M O F V A L K C;lia)
       ·(clear*-G j H E P U B M O F V L C;lia)
    ·(clear*-G f E b O F S A L K C d;lia)
private theorem uDMT (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase370 i v k r e w g a c x D h)
 (p:h=4):0<=uyC.value i v k r e g c x D:=by
 obtain ⟨M,l,Q,q,G,s,t,B,C,S,H,N,m⟩:=n
 obtain ⟨T,W,P,O,u,A,y,z,Ua,Ub,K,E,U,b,Uc⟩:=o
 have F:0<=h-4/\0<=4-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x by
  simp only[EdgeRate70.value,uyC,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(1*k+4*r-3*e-3*g+6*i-6*v+2*D+2*c+1*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-L M H N O A E U b F G B C;lia)
 ·(clear*-L M H T A E U b F G B C S;lia)
 ·obtain d|d:=lt_or_ge r 11
  ·(clear*-d l T A Q E F B C;lia)
  ·obtain f|f:=lt_or_ge i 1
   ·obtain V|V:=lt_or_ge r 12
    ·(clear*-f V l T A E F B C;lia)
    ·obtain K|K|K|K:=K
     ·(clear*-L M H N W O A K E F G B C;lia)
     ·(clear*-L V M H K E U G B C S;lia)
     ·(clear*-L M H N T W K E F G B C S;lia)
     ·obtain P|P:=P
      ·(clear*-L M H N P O A Q E F G B C;lia)
      ·obtain j|j:=lt_or_ge ((r-e)/2) 6
       ·(clear*-V j m G;lia)
       ·(clear*-L j M H N m W P O Q K F B;lia)
   ·(clear*-L d f H N O Q E F G B C;lia)
 ·(clear*-L M H N O A E U b F G C S;lia)
theorem uB9K (height:h=4):uyC.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMQ base cur height
 ·exact uDMR base cur height
 ·exact uDMS base cur height
 ·exact uDMT base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost0x70
section ProofsMoreEdge72row1_72315
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxo:EdgeRate70:=⟨30,185,-194,-132,270,-259,88,250,66,15⟩
private theorem uDOz (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=8):0<=uxo.value i v k r e g c x D:=by
 obtain ⟨M,o,P,p,C,f,m,V,q,G,N,Q,E⟩:=j
 obtain ⟨H,b,U,A,s,t,u,K,B,O⟩:=l
 have F:0<=h-8/\0<=8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*0+66*c+15*x by
  simp only[EdgeRate70.value,uxo,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*0+66*c+15*x):=by clear*-hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·(clear*-S E C f;lia)
 ·obtain B|B|B:=B
  ·obtain U|U:=U
   ·(clear*-L N Q H U P B F C m V G;lia)
   ·(clear*-L M N Q H U P B F C V G;lia)
  ·obtain W|W:=lt_or_ge k 24
   ·obtain K|K|K|K:=K
    ·obtain A|A:=A
     ·(clear*-L S M N E H b A K B F C G;lia)
     ·(clear*-L M N H A P K B F C G;lia)
    ·(clear*-K B F;lia)
    ·(clear*-L S W N Q E H b P K F C G;lia)
    ·obtain A|A:=A
     ·(clear*-L S M Q E H b A K B F C G;lia)
     ·obtain d|d:=lt_or_ge ((r-e)/2) 1
      ·(clear*-d E A C;lia)
      ·(clear*-L d M Q E H A P K B F G;lia)
   ·obtain A|A:=A
    ·(clear*-L S W M N Q E H A F C G;lia)
    ·obtain T|T:=lt_or_ge ((r-e)/2) 1
     ·(clear*-T E A C;lia)
     ·(clear*-L W T M N Q E H P F C G;lia)
  ·obtain O|O|O:=O
   ·obtain A|A:=A
    ·(clear*-L S M N E H A B O f V G;lia)
    ·obtain T|T:=lt_or_ge ((r-e)/2) 1
     ·(clear*-T E A C;lia)
     ·(clear*-L T M N E H A P B O V G;lia)
   ·(clear*-B O F;lia)
   ·(clear*-B O F;lia)
private theorem uDO0 (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=8):0<=uxo.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x by
  simp only[EdgeRate70.value,uxo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x):=by clear*-hn;omega
 (clear*-P C H K L M E N O F G;lia)
private theorem uDO1 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase270 i v k r e w g a c x D h)
 (q:h=8):0<=uxo.value i v k r e g c x D:=by
 obtain ⟨K,n,M,o,p,d,s,L,j,S,C,t,T⟩:=l
 obtain ⟨U,G,u,P,A,y,z,Ua,Ub,Uc,Ud,E,N,O,V,Ue,Uf,B⟩:=m
 have H:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x by
  simp only[EdgeRate70.value,uxo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x):=by clear*-hn;omega
 obtain W|W:=lt_or_ge w 9
 ·obtain O|O:=O
  ·obtain B|B|B|B:=B
   ·obtain A|A|A:=A
    ·obtain V|V:=V
     ·(clear*-F K C G P A E N V d L;lia)
     ·(clear*-F K C G P A M E O V L;lia)
    ·(clear*-A B H;lia)
    ·(clear*-F K C G A M E N B H d L;lia)
   ·obtain Q|Q:=lt_or_ge ((r-e)/2) 0
    ·(clear*-Q T p d;lia)
    ·obtain A|A|A:=A
     ·(clear*-F Q K C T G P A E N O L;lia)
     ·(clear*-F Q K C T G P A E B d L;lia)
     ·(clear*-F Q K C T G A M E N B H L;lia)
   ·(clear*-F K C U G M E O B H L j S;lia)
   ·(clear*-F K C U G M E O B H L S;lia)
  ·obtain b|b:=lt_or_ge r 15
   ·obtain Q|Q:=lt_or_ge D 18
    ·(clear*-F W b Q C U G M E N H S;lia)
    ·obtain f|f:=lt_or_ge ((r-e)/2) 7
     ·obtain B|B|B|B:=B
      ·obtain A|A|A:=A
       ·(clear*-F K C G P A M E N O H L;lia)
       ·(clear*-A B H;lia)
       ·(clear*-F K C G A M E N O B H L;lia)
      ·obtain A|A|A:=A
       ·(clear*-F K C G P A M E N O H L;lia)
       ·(clear*-F K C G P A M E O B H L;lia)
       ·(clear*-F K C G A M E N O B H L;lia)
      ·(clear*-F Q K C U G M E B H L j S;lia)
      ·(clear*-F b Q f C T U M E B H L S;lia)
     ·(clear*-F W b f K C T G P E N H S;lia)
   ·(clear*-F W b K C G P M E N H S;lia)
 ·(clear*-F W n C P M E N o H L S;lia)
private theorem uDO2 (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase370 i v k r e w g a c x D h)
 (s:h=8):0<=uxo.value i v k r e g c x D:=by
 obtain ⟨K,j,l,T,m,t,u,C,E,O,F,L,n⟩:=p
 obtain ⟨P,Q,U,S,y,A,z,Ua,Ub,Uc,M,B,W,o,V⟩:=q
 have G:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x by
  simp only[EdgeRate70.value,uxo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(30*k+185*r-194*e-132*g+270*i-259*v+88*D+250*e+66*c+15*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-H K F L S A B W o G T C E;lia)
 ·(clear*-H K F P A B W o G T C E O;lia)
 ·obtain b|b:=lt_or_ge r 22
  ·(clear*-b j P A l B G C E;lia)
  ·obtain d|d:=lt_or_ge i 1
   ·obtain N|N:=lt_or_ge r 23
    ·(clear*-d N j P A B G C E;lia)
    ·obtain M|M|M|M:=M
     ·(clear*-H K F L Q S A M B G m C E;lia)
     ·(clear*-H N K F P Q A M B W C E O;lia)
     ·(clear*-H K F L P Q M B G m C E O;lia)
     ·obtain f|f:=lt_or_ge ((r-e)/2) 12
      ·obtain U|U:=U
       ·(clear*-H K F L Q U S A l B G C E;lia)
       ·obtain V|V:=V
        ·(clear*-H N f K F L n U S M V G C;lia)
        ·(clear*-H f K F L n P A B V G m C O;lia)
      ·(clear*-H f K F L n Q S A B G T C E;lia)
   ·obtain N|N:=lt_or_ge k 20
    ·(clear*-H b d N j F L P B T C E O;lia)
    ·(clear*-H b d N F L Q A l B G E O;lia)
 ·(clear*-H K F L S A B W o G T E O;lia)
theorem uBUS (height:h=8):uxo.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOz base cur height
 ·exact uDO0 base cur height
 ·exact uDO1 base cur height
 ·exact uDO2 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row1_72315
section ProofsMoreEdge72row2_72046
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvG:EdgeRate70:=⟨18,118,-135,-79,270,-270,53,0,39,9⟩
private theorem uDPB (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (q:h=8):0<=uvG.value i v k r e g c x D:=by
 obtain ⟨H,n,U,s,M,o,p,b,t,E,O,P,L⟩:=l
 obtain ⟨F,T,d,A,u,y,C,B,K,V⟩:=m
 have N:0<=h-8/\0<=8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x by
  simp only[EdgeRate70.value,uvG,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x):=by clear*-hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·(clear*-Q L M o;lia)
 ·obtain K|K|K:=K
  ·obtain d|d:=d
   ·(clear*-G H O P F d K N M p b E;lia)
   ·(clear*-G H O P F d U K N M b E;lia)
  ·obtain W|W:=lt_or_ge k 24
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·(clear*-G Q H O L F T A B K N M E;lia)
     ·(clear*-G H O F A U B K N M E;lia)
    ·(clear*-B K N;lia)
    ·(clear*-G Q W O P L F T U B N M E;lia)
    ·obtain A|A:=A
     ·obtain C|C|C|C:=C
      ·(clear*-G H P F T A C B K N M E;lia)
      ·(clear*-G Q H P L F T A C B K N E;lia)
      ·(clear*-G H P F T A C B K N M E;lia)
      ·(clear*-G Q H P L F T A C B K N E;lia)
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·(clear*-S L A M;lia)
      ·(clear*-G S H P L F A U B K N E;lia)
   ·obtain B|B|B|B:=B
    ·(clear*-G Q W H O L F U B M E;lia)
    ·(clear*-B K N;lia)
    ·obtain C|C|C|C:=C
     ·obtain A|A:=A
      ·(clear*-G W H O P F T A C B M E;lia)
      ·obtain S|S:=lt_or_ge ((r-e)/2) 1
       ·(clear*-S L C M;lia)
       ·(clear*-G S H O P L F A C U B N E;lia)
     ·obtain A|A:=A
      ·(clear*-G Q W H O P L F T A C B E;lia)
      ·linarith only[A,C]
     ·obtain A|A:=A
      ·(clear*-G W H O P F T A C B M E;lia)
      ·linarith only[A,C]
     ·obtain A|A:=A
      ·(clear*-G Q W H O P L F T A C B E;lia)
      ·obtain S|S:=lt_or_ge ((r-e)/2) 1
       ·(clear*-S L A M;lia)
       ·(clear*-G S H O P L F A C U B N E;lia)
    ·(clear*-G Q W H P L F U B N M E;lia)
  ·obtain V|V|V:=V
   ·obtain f|f:=lt_or_ge w 1
    ·obtain A|A:=A
     ·(clear*-G Q f H O L F A K V b E;lia)
     ·obtain j|j:=lt_or_ge ((r-e)/2) 1
      ·(clear*-j L A M;lia)
      ·(clear*-G f j H O L F U K V b E;lia)
    ·(clear*-G f H n O F K V M b E;lia)
   ·(clear*-K V N;lia)
   ·(clear*-K V N;lia)
private theorem uDPC (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=8):0<=uvG.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x by
  simp only[EdgeRate70.value,uvG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x):=by clear*-hn;omega
 (clear*-P C K L M E N O F G H;lia)
private theorem uDPD (s:EdgeCore70 i v k r e w g a c x D h) (t:EdgeCase270 i v k r e w g a c x D h)
 (Ua:h=8):0<=uvG.value i v k r e g c x D:=by
 obtain ⟨K,u,T,Ub,B,y,Uc,L,z,j,F,Ud,M⟩:=s
 obtain ⟨b,q,C,N,A,Ue,Uf,Ug,Uh,Ui,Uj,H,U,Q,S,Uk,d,O⟩:=t
 have E:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x by
  simp only[EdgeRate70.value,uvG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x):=by clear*-hn;omega
 obtain W|W:=lt_or_ge ((r-e)/2) 0
 ·(clear*-W M B y;lia)
 ·obtain f|f:=lt_or_ge r 18
  ·obtain l|l:=lt_or_ge w 11
   ·obtain V|V:=lt_or_ge c 22
    ·obtain O|O|O|O:=O
     ·(clear*-V N O E;lia)
     ·obtain S|S:=S
      ·obtain C|C:=C
       ·(clear*-V C N E;lia)
       ·(clear*-G W K F M C N H S O E B L;lia)
      ·obtain P|P:=lt_or_ge ((r-e)/2) 1
       ·(clear*-P M S B;lia)
       ·obtain C|C:=C
        ·(clear*-V C N E;lia)
        ·(clear*-G P K F M C N T H O E B L;lia)
     ·(clear*-f l b O E z;lia)
     ·obtain m|m:=lt_or_ge k 7
      ·(clear*-G m F b T H U O E B L j;lia)
      ·obtain P|P:=lt_or_ge v 1
       ·(clear*-G m P K F b U O E B j;lia)
       ·obtain n|n:=lt_or_ge ((r-e)/2) 8
        ·(clear*-P n M b T O E B;lia)
        ·obtain d|d:=d
         ·(clear*-G f F N T H U d O E B L;lia)
         ·(clear*-G n K F M N T H d O E B L;lia)
    ·obtain Q|Q:=Q
     ·obtain S|S:=S
      ·obtain C|C:=C
       ·obtain A|A|A:=A
        ·obtain o|o:=lt_or_ge w 1
         ·(clear*-G W o K F M N A H Q S L;lia)
         ·(clear*-G o K u F N A H Q B L;lia)
        ·(clear*-C A E;lia)
        ·(clear*-G W K F M C A H U S E B L;lia)
       ·(clear*-G W V K F M C H Q S E B L;lia)
      ·obtain P|P:=lt_or_ge ((r-e)/2) 1
       ·(clear*-P M S B;lia)
       ·obtain C|C:=C
        ·obtain A|A|A:=A
         ·obtain p|p:=lt_or_ge w 1
          ·(clear*-G P p K F M q N A H Q B;lia)
          ·(clear*-G P p K F M N A H Q B L;lia)
         ·(clear*-C A E;lia)
         ·(clear*-G P K F M C A T H Q E B L;lia)
        ·(clear*-G V P K F M C T H Q E B L;lia)
     ·obtain A|A|A:=A
      ·(clear*-G K F N A T H U Q E B L;lia)
      ·(clear*-G V K F A T H U Q E B L;lia)
      ·(clear*-G K F b A T H U Q E B L;lia)
   ·(clear*-G f l K F N H U E B L j;lia)
  ·(clear*-G f K F q N H U E B L j;lia)
private theorem uDPE (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (o:h=8):0<=uvG.value i v k r e g c x D:=by
 obtain ⟨G,n,O,p,H,q,s,K,M,P,B,N,j⟩:=l
 obtain ⟨Q,V,S,T,t,A,u,y,z,Ua,L,C,b,Ub,U⟩:=m
 have E:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x by
  simp only[EdgeRate70.value,uvG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(18*k+118*r-135*e-79*g+270*i-270*v+53*D+39*c+9*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-F G B N T A O C b E H K M;lia)
 ·(clear*-F G B Q V A C b E H K M P;lia)
 ·obtain d|d:=lt_or_ge i 1
  ·obtain W|W:=lt_or_ge r 23
   ·(clear*-d W n Q A C E K M;lia)
   ·obtain L|L|L|L:=L
    ·(clear*-F G B N T A O L C E H K M;lia)
    ·(clear*-F W G B Q V A L C H K M P;lia)
    ·(clear*-F G B N Q O L C E H K M P;lia)
    ·obtain S|S:=S
     ·(clear*-F G B N V S T A C E H K M;lia)
     ·obtain U|U:=U
      ·(clear*-F W G B N S T L U E H K;lia)
      ·obtain f|f:=lt_or_ge ((r-e)/2) 12
       ·(clear*-F f G B N j Q A C U E H K P;lia)
       ·(clear*-F f G B N j V S T O L C U E;lia)
  ·(clear*-F d B N Q A O C E H K M P;lia)
 ·(clear*-F G B N T A O C b E H M P;lia)
theorem uApa (height:h=8):uvG.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPB base cur height
 ·exact uDPC base cur height
 ·exact uDPD base cur height
 ·exact uDPE base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row2_72046
section ProofsTEdgeCost1x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMs (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase070 i v k r e w g a c x D h)
 (j:h=8):0<=uyD.value i v k r e g c x D:=by
 obtain ⟨H,l,L,m,M,S,b,V,n,E,K,P,T⟩:=d
 obtain ⟨F,W,N,A,o,p,q,B,s,C⟩:=f
 have O:0<=h-8/\0<=8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*0+5*c+1*x by
  simp only[EdgeRate70.value,uyD,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*0+5*c+1*x):=by clear*-hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·(clear*-Q T M S;lia)
 ·obtain C|C|C:=C
  ·obtain A|A:=A
   ·(clear*-G Q H K T F A C S b E;lia)
   ·obtain N|N:=N
    ·(clear*-G H K F N A L C M V E;lia)
    ·(clear*-G H K F N A L C M V E;lia)
  ·obtain N|N:=N
   ·(clear*-G K P F N L C O M b V E;lia)
   ·(clear*-G H K P F N L C O M V E;lia)
  ·obtain U|U:=lt_or_ge k 24
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·(clear*-G Q H K T F W A B C O S E;lia)
     ·(clear*-G H K F A L B C O M E;lia)
    ·(clear*-B C O;lia)
    ·(clear*-G Q U K P T F W L B O S E;lia)
    ·obtain A|A:=A
     ·(clear*-G Q H P T F W A B C S E;lia)
     ·(clear*-G H P F A L B C M E;lia)
   ·obtain A|A:=A
    ·(clear*-G Q U H K P T F A O S E;lia)
    ·obtain B|B|B|B:=B
     ·(clear*-G U H K F A L B M E;lia)
     ·(clear*-B C O;lia)
     ·(clear*-G H K P F A L B M E;lia)
     ·(clear*-G U H P F A L B O M E;lia)
private theorem uDMt (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=8):0<=uyD.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x by
  simp only[EdgeRate70.value,uyD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x):=by clear*-hn;omega
 (clear*-P C K L M E N O F G H;lia)
private theorem uDMu (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (l:h=8):0<=uyD.value i v k r e g c x D:=by
 obtain ⟨K,m,O,n,L,Q,o,C,j,V,E,p,T⟩:=d
 obtain ⟨W,b,q,P,A,s,t,u,y,z,Ua,F,M,Ub,N,Uc,Ud,B⟩:=f
 have H:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x by
  simp only[EdgeRate70.value,uyD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x):=by clear*-hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·(clear*-S T L Q;lia)
 ·obtain U|U:=lt_or_ge r 16
  ·obtain B|B|B|B:=B
   ·obtain A|A|A:=A
    ·(clear*-G S K E T b P A O F M H C;lia)
    ·(clear*-A B H;lia)
    ·(clear*-G K E A O F M B H L Q C;lia)
   ·obtain N|N:=N
    ·obtain A|A|A:=A
     ·(clear*-G S K E T P A F M N H Q C;lia)
     ·(clear*-G S K E T P A F N B Q C;lia)
     ·(clear*-G K E A F M N B H L Q C;lia)
    ·obtain A|A|A:=A
     ·(clear*-G K E P A O F M N H L C;lia)
     ·(clear*-G K E P A O F N B L C;lia)
     ·(clear*-G K E A O F M N B H L C;lia)
   ·(clear*-G U E W O F M B H L C j V;lia)
   ·(clear*-G U E W O F M B H L C V;lia)
  ·(clear*-G U K E b P F M H L C V;lia)
private theorem uDMv (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase370 i v k r e w g a c x D h)
 (s:h=8):0<=uyD.value i v k r e g c x D:=by
 obtain ⟨H,m,P,t,K,u,y,B,L,Q,F,M,V⟩:=n
 obtain ⟨S,p,U,T,z,A,Ua,Ub,Uc,Ud,N,C,W,q,O⟩:=o
 have E:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x by
  simp only[EdgeRate70.value,uyD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(2*k+13*r-9*e-9*g+18*i-20*v+6*D+4*e+5*c+1*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-G H F M T A C W E K B L;lia)
 ·(clear*-G H F S A C W E K B L Q;lia)
 ·obtain d|d:=lt_or_ge r 22
  ·(clear*-d m S A P C E B L;lia)
  ·obtain f|f:=lt_or_ge ((r-e)/2) 11
   ·(clear*-d f V K;lia)
   ·obtain j|j:=lt_or_ge i 1
    ·obtain b|b:=lt_or_ge r 23
     ·(clear*-j b m S A C E B L;lia)
     ·obtain N|N|N|N:=N
      ·(clear*-G H F M T A P N C E K B L;lia)
      ·(clear*-G b H F P N C W K B L Q;lia)
      ·(clear*-G H F M S P N C E K B L Q;lia)
      ·obtain O|O:=O
       ·obtain U|U:=U
        ·(clear*-G H F M U T A C O E K B L;lia)
        ·(clear*-G b H F M U T N O E K B;lia)
       ·obtain l|l:=lt_or_ge ((r-e)/2) 12
        ·(clear*-G l H F M V S A C O E K B Q;lia)
        ·(clear*-G l H F M V p T A P C O E B;lia)
    ·(clear*-G f j F M V S A P C E B L Q;lia)
 ·(clear*-G H F M T A C W q E K L Q;lia)
theorem uB9R (height:h=8):uyD.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMs base cur height
 ·exact uDMt base cur height
 ·exact uDMu base cur height
 ·exact uDMv base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxp:EdgeRate70:=⟨8,51,-54,-36,75,-71,24,70,18,4⟩
private theorem uDO3 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (q:h=8):0<=uxp.value i v k r e g c x D:=by
 obtain ⟨M,s,Q,t,K,o,p,W,u,E,O,N,L⟩:=m
 obtain ⟨F,S,V,A,y,z,C,B,G,U⟩:=n
 have T:0<=h-8/\0<=8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*0+18*c+4*x by
  simp only[EdgeRate70.value,uxp,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*0+18*c+4*x):=by clear*-hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·(clear*-P L K o;lia)
 ·obtain G|G|G:=G
  ·obtain V|V:=V
   ·(clear*-H O N F V Q G T K p W E;lia)
   ·(clear*-H M O N F V Q G T K W E;lia)
  ·obtain b|b:=lt_or_ge k 24
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·(clear*-H P M O L F S A B G T K E;lia)
     ·(clear*-H M O F A Q B G T K E;lia)
    ·(clear*-B G T;lia)
    ·(clear*-H P b O N L F S Q B T K E;lia)
    ·obtain A|A:=A
     ·obtain C|C|C|C:=C
      ·(clear*-H M N F S A C B G K E;lia)
      ·(clear*-H P M N L F S A C B G E;lia)
      ·(clear*-H M N F S A C B G K E;lia)
      ·(clear*-H P M N L F S A C B G E;lia)
     ·obtain d|d:=lt_or_ge ((r-e)/2) 1
      ·(clear*-d L A K;lia)
      ·(clear*-H d M N L F A Q B G E;lia)
   ·obtain B|B|B|B:=B
    ·(clear*-H P b M O L F Q B K E;lia)
    ·(clear*-B G T;lia)
    ·obtain C|C|C|C:=C
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·(clear*-f L C K;lia)
      ·(clear*-H f M O N L F S Q B K E;lia)
     ·obtain A|A:=A
      ·(clear*-H P M O N L F S A C B E;lia)
      ·linarith only[A,C]
     ·obtain A|A:=A
      ·(clear*-H M O N F S A C B K E;lia)
      ·linarith only[A,C]
     ·obtain A|A:=A
      ·(clear*-H P M O N L F S A C B E;lia)
      ·obtain j|j:=lt_or_ge ((r-e)/2) 1
       ·(clear*-j L A K;lia)
       ·(clear*-H j M O N L F A C Q B E;lia)
    ·(clear*-H P b M N L F Q B T K E;lia)
  ·obtain U|U|U:=U
   ·obtain A|A:=A
    ·(clear*-H P M O L F A G U K W E;lia)
    ·obtain l|l:=lt_or_ge ((r-e)/2) 1
     ·(clear*-l L A K;lia)
     ·(clear*-H l M O L F Q G U K W E;lia)
   ·(clear*-G U T;lia)
   ·(clear*-G U T;lia)
private theorem uDO4 (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=8):0<=uxp.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x by
  simp only[EdgeRate70.value,uxp,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x):=by clear*-hn;omega
 (clear*-P C H K L M E N O F G;lia)
private theorem uDO5 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase270 i v k r e w g a c x D h)
 (q:h=8):0<=uxp.value i v k r e g c x D:=by
 obtain ⟨K,n,M,o,p,V,s,C,j,Q,E,t,W⟩:=l
 obtain ⟨b,H,S,O,B,u,y,z,Ua,Ub,Uc,F,P,N,T,Ud,Ue,A⟩:=m
 have L:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x by
  simp only[EdgeRate70.value,uxp,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x):=by clear*-hn;omega
 obtain d|d:=lt_or_ge r 15
 ·obtain f|f:=lt_or_ge w 9
  ·obtain N|N:=N
   ·obtain A|A|A|A:=A
    ·obtain B|B|B:=B
     ·obtain T|T:=T
      ·(clear*-G K E H O B F P T V C;lia)
      ·(clear*-G K E H O B M F N T C;lia)
     ·(clear*-B A L;lia)
     ·(clear*-G K E H B M F P A L V C;lia)
    ·obtain U|U:=lt_or_ge ((r-e)/2) 0
     ·(clear*-U W p V;lia)
     ·obtain B|B|B:=B
      ·(clear*-G U K E W H O B F P N C;lia)
      ·(clear*-G U K E W H O B F A V C;lia)
      ·(clear*-G U K E W H B M F P A L C;lia)
    ·(clear*-G K E b H M F N A L C j Q;lia)
    ·(clear*-G K E b H M F N A L C Q;lia)
   ·obtain A|A|A|A:=A
    ·(clear*-G K E H O M F P N A L C;lia)
    ·obtain S|S:=S
     ·(clear*-G K E H S O M F P N L C;lia)
     ·(clear*-G K E H S O M F N A L C;lia)
    ·(clear*-d f b A L j;lia)
    ·(clear*-G d E b H M F P A L C Q;lia)
  ·(clear*-G f n E O M F P o L C Q;lia)
 ·(clear*-G d K E H O M F P L C Q;lia)
private theorem uDO6 (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase370 i v k r e w g a c x D h)
 (p:h=8):0<=uxp.value i v k r e g c x D:=by
 obtain ⟨K,f,j,O,o,q,s,E,F,S,G,L,T⟩:=m
 obtain ⟨P,l,t,M,u,A,y,z,Ua,Ub,Uc,B,U,V,N⟩:=n
 have C:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x by
  simp only[EdgeRate70.value,uxp,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(8*k+51*r-54*e-36*g+75*i-71*v+24*D+70*e+18*c+4*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-H K G L M A B U V C O E F;lia)
 ·(clear*-H K G P A B U V C O E F S;lia)
 ·obtain W|W:=lt_or_ge r 22
  ·(clear*-W f P A j B C E F;lia)
  ·obtain b|b:=lt_or_ge i 1
   ·obtain d|d:=lt_or_ge r 23
    ·(clear*-b d f P A B C E F;lia)
    ·obtain Q|Q:=lt_or_ge ((r-e)/2) 12
     ·obtain N|N:=N
      ·(clear*-H d Q K G L T M A B N C E F;lia)
      ·(clear*-H Q K G L T P A B N C o E S;lia)
     ·(clear*-H Q K G L T l M A B C O E F;lia)
   ·(clear*-H W b G L l M A j B C E F;lia)
 ·(clear*-H K G L M A B U V C O F S;lia)
theorem uBUT (height:h=8):uxp.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDO3 base cur height
 ·exact uDO4 base cur height
 ·exact uDO5 base cur height
 ·exact uDO6 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost1x70
section ProofsTEdgeCost2x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMw (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=8):0<=uyK.value i v k r e g c x D:=by
 obtain ⟨H,o,V,p,L,f,m,d,q,C,K,O,M⟩:=j
 obtain ⟨E,W,b,A,s,t,P,B,F,Q⟩:=l
 have N:0<=h-8/\0<=8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x by
  simp only[EdgeRate70.value,uyK,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x):=by clear*-hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·(clear*-S M L f;lia)
 ·obtain F|F|F:=F
  ·obtain b|b:=b
   ·(clear*-G K O E b V F N L m d C;lia)
   ·(clear*-G H K O E b V F N L d C;lia)
  ·obtain B|B|B|B:=B
   ·obtain A|A:=A
    ·(clear*-G S H K M E W A B F N L C;lia)
    ·(clear*-G H K E A V B F N L C;lia)
   ·(clear*-B F N;lia)
   ·obtain T|T:=lt_or_ge k 25
    ·obtain A|A:=A
     ·obtain P|P|P|P:=P
      ·(clear*-G H K O E W A P B L C;lia)
      ·(clear*-G S H K O M E W A P B C;lia)
      ·(clear*-G H K O E W A P B L C;lia)
      ·(clear*-G S H K O M E A P B C;lia)
     ·(clear*-T A B N;lia)
    ·obtain A|A:=A
     ·(clear*-G S T H K O M E A N L C;lia)
     ·obtain U|U:=lt_or_ge ((r-e)/2) 1
      ·(clear*-U M A L;lia)
      ·(clear*-G U H K O M E A V B C;lia)
   ·(clear*-G S H O M E W V B F N L C;lia)
  ·obtain Q|Q|Q:=Q
   ·obtain T|T:=lt_or_ge k 1
    ·(clear*-G S T H K M E F Q f d C;lia)
    ·obtain A|A:=A
     ·(clear*-G S T H K M E A Q L C;lia)
     ·obtain U|U:=lt_or_ge ((r-e)/2) 1
      ·(clear*-U M A L;lia)
      ·(clear*-G U H K M E A V F Q C;lia)
   ·(clear*-F Q N;lia)
   ·(clear*-F Q N;lia)
private theorem uDMx (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=8):0<=uyK.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x by
  simp only[EdgeRate70.value,uyK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x):=by clear*-hn;omega
 (clear*-P C K L M E N O F G H;lia)
private theorem uDMy (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase270 i v k r e w g a c x D h)
 (s:h=8):0<=uyK.value i v k r e g c x D:=by
 obtain ⟨K,p,U,t,B,f,u,H,q,j,C,y,L⟩:=n
 obtain ⟨l,m,M,N,A,z,Ua,Ub,Uc,Ud,Ue,G,S,E,O,Uf,Ug,P⟩:=o
 have Q:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x by
  simp only[EdgeRate70.value,uyK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x):=by clear*-hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·(clear*-T L B f;lia)
 ·obtain d|d:=lt_or_ge r 16
  ·obtain P|P|P|P:=P
   ·obtain A|A|A:=A
    ·obtain E|E:=E
     ·obtain V|V:=lt_or_ge k 1
      ·(clear*-F T V C L N A G S E H;lia)
      ·obtain O|O:=O
       ·(clear*-F T V K C L N A E O B;lia)
       ·obtain W|W:=lt_or_ge ((r-e)/2) 1
        ·(clear*-W L O B;lia)
        ·(clear*-F W K C L N A U G E B H;lia)
     ·(clear*-F K C N A U G S E Q B H;lia)
    ·(clear*-A P Q;lia)
    ·(clear*-F T K C L m A G S P Q B H;lia)
   ·obtain O|O:=O
    ·obtain M|M:=M
     ·obtain E|E:=E
      ·obtain A|A|A:=A
       ·obtain W|W:=lt_or_ge w 1
        ·(clear*-F T W K C L N A G E O;lia)
        ·(clear*-F T W p C L N A G E B H;lia)
       ·(clear*-M A Q;lia)
       ·(clear*-F K C M A G S O Q B f H;lia)
      ·(clear*-F K C M N G S E O Q B H;lia)
     ·obtain V|V:=lt_or_ge k 1
      ·(clear*-F T V K C L M N G P f H;lia)
      ·(clear*-F T V K C L M N O P B;lia)
    ·obtain b|b:=lt_or_ge ((r-e)/2) 1
     ·(clear*-b L O B;lia)
     ·obtain M|M:=M
      ·obtain A|A|A:=A
       ·obtain E|E:=E
        ·(clear*-F b K C L N A U G E B H;lia)
        ·(clear*-F K C N A U G S E Q B H;lia)
       ·(clear*-M A Q;lia)
       ·(clear*-F b K C L M A U G S Q B H;lia)
      ·(clear*-F b K C L M N U G P B H;lia)
   ·(clear*-F d C l U G S P Q B H q j;lia)
   ·(clear*-F d C l U G S P Q B H j;lia)
  ·(clear*-F d K C m N G S Q B H j;lia)
private theorem uDMz (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (p:h=8):0<=uyK.value i v k r e g c x D:=by
 obtain ⟨C,n,U,q,B,s,t,E,M,Q,F,N,S⟩:=l
 obtain ⟨V,o,T,P,u,A,y,z,Ua,Ub,L,G,W,d,O⟩:=m
 have H:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x by
  simp only[EdgeRate70.value,uyK,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(4*k+27*r-31*e-18*g+37*i-41*v+12*D+9*c+4*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-K C F N P A G W d H B E M;lia)
 ·(clear*-K C F V A G W d H B E M Q;lia)
 ·obtain f|f:=lt_or_ge r 22
  ·(clear*-f n V A U G H E M;lia)
  ·obtain b|b:=lt_or_ge ((r-e)/2) 11
   ·(clear*-f b S B;lia)
   ·obtain L|L|L|L:=L
    ·(clear*-K C F N P A U L G H B E M;lia)
    ·(clear*-K b C F S o L G W B E M Q;lia)
    ·(clear*-K C F N V U L G H B E M Q;lia)
    ·obtain O|O:=O
     ·obtain T|T:=T
      ·(clear*-K C F N T P A G O H B E M;lia)
      ·(clear*-K b C F N S T P L O H B E;lia)
     ·obtain j|j:=lt_or_ge ((r-e)/2) 12
      ·(clear*-K j C F N S V A G O H B E Q;lia)
      ·(clear*-K j C F N S P A U G O H B E;lia)
 ·(clear*-K C F N P A G W d H B M Q;lia)
theorem uB9S (height:h=8):uyK.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMw base cur height
 ·exact uDMx base cur height
 ·exact uDMy base cur height
 ·exact uDMz base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvF:EdgeRate70:=⟨518,3482,-4000,-2329,4000,-4000,1553,0,1165,259⟩
private theorem uDO7 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=8):0<=uvF.value i v k r e g c x D:=by
 obtain ⟨K,o,S,p,M,f,m,b,q,E,N,O,Q⟩:=j
 obtain ⟨F,U,W,A,s,t,C,B,H,T⟩:=l
 have L:0<=h-8/\0<=8-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x by
  simp only[EdgeRate70.value,uvF,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x):=by clear*-hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·(clear*-P Q M f;lia)
 ·obtain H|H|H:=H
  ·obtain W|W:=W
   ·(clear*-G N O F W S H L M m b E;lia)
   ·(clear*-G K N O F W S H L M b E;lia)
  ·obtain V|V:=lt_or_ge k 24
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·(clear*-G P K N Q F U A B H L M E;lia)
     ·(clear*-G K N F A S B H L M E;lia)
    ·(clear*-B H L;lia)
    ·(clear*-G P V N O Q F U S B L M E;lia)
    ·obtain A|A:=A
     ·obtain C|C|C|C:=C
      ·(clear*-G K O F U A C B H L M E;lia)
      ·(clear*-G P K O Q F U A C B H L E;lia)
      ·(clear*-G O F U A C B H L M E;lia)
      ·(clear*-G P K O Q F A C B H L E;lia)
     ·(clear*-G K O F A S B H L M E;lia)
   ·obtain B|B|B|B:=B
    ·(clear*-G P V K N Q F S B M E;lia)
    ·(clear*-B H L;lia)
    ·obtain C|C|C|C:=C
     ·obtain A|A:=A
      ·(clear*-G V K N O F U A C B M E;lia)
      ·(clear*-G K N O F A C S B L M E;lia)
     ·obtain A|A:=A
      ·(clear*-G P V K N O Q F U A C B E;lia)
      ·linarith only[A,C]
     ·obtain A|A:=A
      ·(clear*-G V K N O F U A C B M E;lia)
      ·linarith only[A,C]
     ·obtain A|A:=A
      ·(clear*-G P K N O Q F A C B L E;lia)
      ·(clear*-G K N O F A C S B L M E;lia)
    ·(clear*-G P V K O Q F S B L M E;lia)
  ·obtain T|T|T:=T
   ·obtain d|d:=lt_or_ge k 1
    ·(clear*-G P d K N Q F H T f b E;lia)
    ·obtain A|A:=A
     ·(clear*-G P d K N Q F A T M E;lia)
     ·(clear*-G K N F A S H T M b E;lia)
   ·(clear*-H T L;lia)
   ·(clear*-H T L;lia)
private theorem uDO8 (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=8):0<=uvF.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x by
  simp only[EdgeRate70.value,uvF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x):=by clear*-hn;omega
 (clear*-P C K L M E N O F G H;lia)
private theorem uDO9 (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase270 i v k r e w g a c x D h)
 (o:h=8):0<=uvF.value i v k r e g c x D:=by
 obtain ⟨L,W,Q,p,H,d,q,M,n,f,E,s,U⟩:=l
 obtain ⟨j,t,P,O,A,u,y,z,Ua,Ub,Uc,F,S,B,K,Ud,Ue,N⟩:=m
 have C:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x by
  simp only[EdgeRate70.value,uvF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x):=by clear*-hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·(clear*-T U H d;lia)
 ·obtain N|N|N|N:=N
  ·obtain A|A|A:=A
   ·obtain B|B:=B
    ·obtain b|b:=lt_or_ge w 1
     ·obtain K|K:=K
      ·(clear*-G T b L E U O A F B K C;lia)
      ·(clear*-G L E O A Q F B K C H M;lia)
     ·(clear*-G T b W E U O A F B C H M;lia)
    ·(clear*-G L E O A Q F S B C H M;lia)
   ·(clear*-A N C;lia)
   ·(clear*-G T L E U A Q F S N C H M;lia)
  ·obtain V|V:=lt_or_ge w 1
   ·obtain K|K:=K
    ·obtain B|B:=B
     ·obtain A|A|A:=A
      ·(clear*-G T V L E U O A F B K C;lia)
      ·(clear*-G T V L E U O A F K N C;lia)
      ·(clear*-G T L E U A F S K N C H M;lia)
     ·(clear*-G V E O F S B K N C H;lia)
    ·obtain P|P:=P
     ·obtain A|A|A:=A
      ·obtain B|B:=B
       ·(clear*-G L E O A Q F B K C H M;lia)
       ·(clear*-G V L E O A Q F S B C H;lia)
      ·(clear*-P A C;lia)
      ·(clear*-G L E P A Q F S K C H M;lia)
     ·(clear*-G L E P O Q F K N C H M;lia)
   ·obtain P|P:=P
    ·obtain A|A|A:=A
     ·obtain B|B:=B
      ·(clear*-G T V W E U O A F B C H M;lia)
      ·(clear*-G L E O A Q F S B C H M;lia)
     ·(clear*-P A C;lia)
     ·(clear*-G V E P A Q F S C H d M;lia)
    ·(clear*-G T V W E U P O F N C H M;lia)
  ·(clear*-G L E j Q F S N C H M n f;lia)
  ·(clear*-G L E j Q F S N C H M f;lia)
private theorem uDPA (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (o:h=8):0<=uvF.value i v k r e g c x D:=by
 obtain ⟨C,n,U,p,B,q,s,E,M,Q,F,N,b⟩:=l
 obtain ⟨S,t,T,P,u,A,y,z,Ua,Ub,L,G,V,d,O⟩:=m
 have H:0<=h-8/\0<=8-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x by
  simp only[EdgeRate70.value,uvF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(518*k+3482*r-4000*e-2329*g+4000*i-4000*v+1553*D+1165*c+259*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-K C F N P A G V d H B E M;lia)
 ·(clear*-K C F S A G V d H B E M Q;lia)
 ·obtain f|f:=lt_or_ge r 22
  ·(clear*-f n S A U G H E M;lia)
  ·obtain W|W:=lt_or_ge ((r-e)/2) 11
   ·(clear*-f W b B;lia)
   ·obtain L|L|L|L:=L
    ·(clear*-K C F N P A U L G H B E M;lia)
    ·(clear*-K W C F b S A L G V B E M Q;lia)
    ·(clear*-K C F N S U L G H B E M Q;lia)
    ·obtain O|O:=O
     ·obtain T|T:=T
      ·(clear*-K C F N T P A G O H B E M;lia)
      ·(clear*-K W C F N b T P L O H B E;lia)
     ·obtain j|j:=lt_or_ge r 24
      ·(clear*-K j C F N S A G O H B E Q;lia)
      ·(clear*-K j C F N P A U G O H B E;lia)
 ·(clear*-K C F N P A G V d H B M Q;lia)
theorem uApZ (height:h=8):uvF.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDO7 base cur height
 ·exact uDO8 base cur height
 ·exact uDO9 base cur height
 ·exact uDPA base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost2x70
end
section
section ProofsEdge73row11_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvm:EdgeRate70:=⟨0,1970,-1970,-1179,1541,-2400,786,0,590,134⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8E (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (d:h=64) (W:0<=fund) (P:8*k-4*w-34-31*i<=fund):0<=uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨L,o,Q,p,M,m,n,f,q,G,O,S,N⟩:=j
 obtain ⟨F,V,b,A,s,t,u,B,C,H⟩:=l
 have E:0<=h-64/\0<=64-h:=by clear*-d;omega
 have hg:¬0<g:=by clear*-F d;omega
 suffices answer:0<=1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear*-hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·(clear*-T N M m;lia)
 ·obtain b|b:=b
  ·obtain C|C|C:=C
   ·(clear*-K W O S F b Q C E M n f G;lia)
   ·obtain B|B|B|B:=B
    ·(clear*-K P T L O N F V Q B C E M G;lia)
    ·(clear*-B C E;lia)
    ·obtain A|A:=A
     ·(clear*-K P T L O S N F V A B E M G;lia)
     ·(clear*-K P L O S F A Q B E M G;lia)
    ·obtain A|A:=A
     ·(clear*-K P T L S N F V A B C E M G;lia)
     ·(clear*-K P L S F A Q B C E M G;lia)
   ·obtain H|H|H:=H
    ·obtain A|A:=A
     ·(clear*-K T W L O N F A H G;lia)
     ·obtain U|U:=lt_or_ge ((r-e)/2) 1
      ·(clear*-U N A M;lia)
      ·(clear*-K U W L O N F Q H G;lia)
    ·(clear*-C H E;lia)
    ·(clear*-C H E;lia)
  ·obtain C|C|C:=C
   ·(clear*-K P L O S F b Q C E M f G;lia)
   ·obtain B|B|B|B:=B
    ·(clear*-K P T L O N F V Q B C E M G;lia)
    ·(clear*-B C E;lia)
    ·obtain A|A:=A
     ·(clear*-K P T L O S N F V A B E M G;lia)
     ·(clear*-K P L O S F A Q B E M G;lia)
    ·obtain A|A:=A
     ·(clear*-K P T L S N F V A B C E M G;lia)
     ·(clear*-K P L S F A Q B C E M G;lia)
   ·obtain H|H|H:=H
    ·obtain A|A:=A
     ·(clear*-K T W L O N F A H G;lia)
     ·obtain U|U:=lt_or_ge ((r-e)/2) 1
      ·(clear*-U N A M;lia)
      ·(clear*-K U W L O N F Q H G;lia)
    ·(clear*-C H E;lia)
    ·(clear*-C H E;lia)
private theorem uB8F (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=64) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund):0<=uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨G,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-64/\0<=64-h:=by clear*-A;omega
 have hg:0<g:=by clear*-B A;omega
 suffices answer:0<=1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear*-hn;omega
 (clear*-S F G N O B H P Q K L M;lia)
private theorem uB8G (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase270 i v k r e w g a c x D h)
 (l:h=64) (L:0<=fund) (Q:8*k-4*w-34-31*i<=fund):0<=uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨U,s,N,t,G,d,u,S,p,m,E,y,O⟩:=n
 obtain ⟨f,W,H,P,A,z,Ua,Ub,Uc,Ud,Ue,q,T,B,K,Uf,Ug,M⟩:=o
 have C:0<=h-64/\0<=64-h:=by clear*-l;omega
 have hg:0<g:=by clear*-f l;omega
 suffices answer:0<=1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear*-hn;omega
 obtain V|V:=lt_or_ge ((r-e)/2) 0
 ·(clear*-V O G d;lia)
 ·obtain M|M|M|M:=M
  ·obtain A|A|A:=A
   ·obtain B|B:=B
    ·obtain K|K:=K
     ·(clear*-F V L U E O P A B K C;lia)
     ·obtain j|j:=lt_or_ge ((r-e)/2) 1
      ·(clear*-j O K G;lia)
      ·(clear*-F j L U E O P A N B C;lia)
    ·(clear*-F Q L E P A N T B C G S;lia)
   ·(clear*-A M C;lia)
   ·(clear*-F Q E W A N T M C G d S;lia)
  ·obtain K|K:=K
   ·obtain H|H:=H
    ·obtain A|A|A:=A
     ·obtain B|B:=B
      ·(clear*-F V L U E O P A B K C;lia)
      ·(clear*-F Q L E P A N T B C G S;lia)
     ·(clear*-H A C;lia)
     ·(clear*-F Q E H A N T K C G d S;lia)
    ·(clear*-F V L U E O H P K M;lia)
   ·obtain b|b:=lt_or_ge ((r-e)/2) 1
    ·(clear*-b O K G;lia)
    ·obtain H|H:=H
     ·obtain B|B:=B
      ·obtain A|A|A:=A
       ·(clear*-F b L U E O W P A B C G;lia)
       ·(clear*-H A C;lia)
       ·(clear*-F Q E W H A N T K C G S;lia)
      ·(clear*-F Q L E H P N T B C G S;lia)
     ·(clear*-F b L U E O W H P M G;lia)
  ·(clear*-F Q L E f N q T M C G S p m;lia)
  ·(clear*-F Q L E f N T M C G S m;lia)
private theorem uB8H (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase370 i v k r e w g a c x D h)
 (f:h=64) (K:0<=fund) (S:8*k-4*w-34-31*i<=fund):0<=uvm.value i v k r e g c x D+34*fund:=by
 obtain ⟨o,j,T,q,B,s,t,N,E,U,F,L,l⟩:=m
 obtain ⟨O,p,P,Q,u,A,y,z,Ua,Ub,Uc,G,V,W,Ud⟩:=n
 have C:0<=h-64/\0<=64-h:=by clear*-f;omega
 have hg:0<g:=by clear*-O f;omega
 suffices answer:0<=1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund by
  simp only[EdgeRate70.value,uvm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(1970*r-1970*e-1179*g+1541*i-2400*v+786*D+590*c+134*x+34*fund):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-H S K F L Q A G V W C B N E;lia)
 ·(clear*-H S K F O A G V W C B N E U;lia)
 ·obtain b|b:=lt_or_ge k 167
  ·obtain d|d:=lt_or_ge i 1
   ·(clear*-H b d K j F L O G C B N E U;lia)
   ·obtain M|M:=lt_or_ge w 334
    ·(clear*-H d M K F L O T G C B E U;lia)
    ·(clear*-H M K j F L Q A T G C B N E;lia)
  ·obtain P|P:=P
   ·(clear*-H S K F L P Q A T G C B N E;lia)
   ·obtain M|M:=lt_or_ge ((r-e)/2) 90
    ·(clear*-b M l O A G C B E;lia)
    ·(clear*-H M K o F L l p P Q C B;lia)
 ·(clear*-H S F L Q A T G V W C B E U;lia)
theorem uAuD (height:h=64):uvm.Good72 34 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8E base cur height pos floor
 ·exact uB8F base cur height pos floor
 ·exact uB8G base cur height pos floor
 ·exact uB8H base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row11_94
section ProofsEdge73row9_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uvo:EdgeRate70:=⟨0,519,-518,-308,630,-630,206,0,154,36⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8f (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase070 i v k r e w g a c x D h)
 (j:h=32) (d:0<=fund) (L:8*k-4*w-34-31*i<=fund):0<=uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨M,p,V,q,O,l,o,f,s,H,Q,N,P⟩:=m
 obtain ⟨F,S,W,A,t,u,B,C,G,U⟩:=n
 have E:0<=h-32/\0<=32-h:=by clear*-j;omega
 have hg:¬0<g:=by clear*-F j;omega
 suffices answer:0<=519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear*-hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·(clear*-T P O l;lia)
 ·obtain W|W:=W
  ·obtain G|G|G:=G
   ·(clear*-K d Q N F W V G E O o f H;lia)
   ·obtain C|C|C|C:=C
    ·(clear*-K L T M Q P F S V C G E O H;lia)
    ·(clear*-C G E;lia)
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·(clear*-K L M Q N F S A B C E O H;lia)
      ·(clear*-K L T M Q N P F S A B C E H;lia)
      ·(clear*-K L T Q N P F S A B C E O H;lia)
      ·(clear*-K L T M Q N P F S A B C E H;lia)
     ·(clear*-K L M Q N F A V C E O H;lia)
    ·obtain A|A:=A
     ·obtain B|B|B|B:=B
      ·(clear*-K L M N F S A B C G E O H;lia)
      ·(clear*-K L T M N P F S A B C G E H;lia)
      ·(clear*-K L T N P F S A B C G E O H;lia)
      ·(clear*-K L T M N P F S A B C G E H;lia)
     ·(clear*-K L M N F A V C G E O H;lia)
   ·obtain U|U|U:=U
    ·obtain A|A:=A
     ·(clear*-K T d M Q P F W A G U f H;lia)
     ·obtain b|b:=lt_or_ge ((r-e)/2) 1
      ·(clear*-b P A O;lia)
      ·(clear*-K b d M Q P F W V G U f H;lia)
    ·(clear*-G U E;lia)
    ·(clear*-G U E;lia)
  ·obtain G|G|G:=G
   ·(clear*-K L M Q N F W V G E O f H;lia)
   ·obtain C|C|C|C:=C
    ·(clear*-K L T M Q P F S V C G E O H;lia)
    ·(clear*-C G E;lia)
    ·obtain B|B|B|B:=B
     ·obtain A|A:=A
      ·(clear*-K L M Q N F S A B C E O H;lia)
      ·(clear*-K L M Q N F A B V C E O H;lia)
     ·obtain A|A:=A
      ·(clear*-K L T M Q N P F S A B C E H;lia)
      ·linarith only[A,B]
     ·obtain A|A:=A
      ·(clear*-K L T Q N P F S A B C E O H;lia)
      ·linarith only[A,B]
     ·obtain A|A:=A
      ·(clear*-K L T M Q N P F S A B C E H;lia)
      ·(clear*-K L M Q N F A B V C E O H;lia)
    ·obtain B|B|B|B:=B
     ·obtain A|A:=A
      ·(clear*-K L M N F S A B C G E O H;lia)
      ·(clear*-K L M N F A B V C G E O H;lia)
     ·obtain A|A:=A
      ·(clear*-K L T M N P F S A B C G E H;lia)
      ·linarith only[A,B]
     ·obtain A|A:=A
      ·(clear*-K L T N P F S A B C G E O H;lia)
      ·linarith only[A,B]
     ·obtain A|A:=A
      ·(clear*-K L T M N P F S A B C G E H;lia)
      ·(clear*-K L M N F A B V C G E O H;lia)
   ·obtain U|U|U:=U
    ·obtain A|A:=A
     ·(clear*-K T d M Q P F A U l H;lia)
     ·obtain b|b:=lt_or_ge ((r-e)/2) 1
      ·(clear*-b P A O;lia)
      ·(clear*-K b d M Q P F A V U H;lia)
    ·(clear*-G U E;lia)
    ·(clear*-G U E;lia)
private theorem uB8g (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=32) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund):0<=uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨G,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-32/\0<=32-h:=by clear*-A;omega
 have hg:0<g:=by clear*-B A;omega
 suffices answer:0<=519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear*-hn;omega
 (clear*-S F G N O B H P Q K L M;lia)
private theorem uB8h (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase270 i v k r e w g a c x D h)
 (f:h=32) (T:0<=fund) (O:8*k-4*w-34-31*i<=fund):0<=uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨L,p,P,q,G,W,s,Q,n,j,E,t,b⟩:=l
 obtain ⟨d,U,S,N,A,u,y,z,Ua,Ub,Uc,o,M,K,C,Ud,Ue,H⟩:=m
 have B:0<=h-32/\0<=32-h:=by clear*-f;omega
 have hg:0<g:=by clear*-d f;omega
 suffices answer:0<=519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear*-hn;omega
 obtain V|V:=lt_or_ge ((r-e)/2) 0
 ·(clear*-V b G W;lia)
 ·obtain H|H|H|H:=H
  ·obtain A|A|A:=A
   ·obtain K|K:=K
    ·obtain C|C:=C
     ·(clear*-F V T L E b N A M K C B;lia)
     ·(clear*-F T L E U N A K C B G;lia)
    ·(clear*-F O L E N A P M K B G Q;lia)
   ·(clear*-A H B;lia)
   ·(clear*-F O L E U A M H B G W Q;lia)
  ·obtain C|C:=C
   ·obtain A|A|A:=A
    ·(clear*-F V T L E b N A M C B G;lia)
    ·(clear*-F V T L E b N A C H B W;lia)
    ·(clear*-F O L E A M C H B G W Q;lia)
   ·obtain S|S:=S
    ·obtain K|K:=K
     ·obtain A|A|A:=A
      ·(clear*-F T L E N A P K C B G;lia)
      ·(clear*-S A B;lia)
      ·(clear*-F O L E S A P M C B G Q;lia)
     ·(clear*-F O E U S N P M K B G Q;lia)
    ·(clear*-F T L E S N P C H B G;lia)
  ·(clear*-F O E d U P o M H B G Q n j;lia)
  ·(clear*-F O E d U P M H B G Q j;lia)
private theorem uB8i (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase370 i v k r e w g a c x D h)
 (b:h=32) (Q:0<=fund) (S:8*k-4*w-34-31*i<=fund):0<=uvo.value i v k r e g c x D+9*fund:=by
 obtain ⟨H,j,l,m,B,n,o,K,L,O,C,M,p⟩:=d
 obtain ⟨P,q,s,T,t,A,u,y,z,Ua,Ub,E,U,V,N⟩:=f
 have F:0<=h-32/\0<=32-h:=by clear*-b;omega
 have hg:0<g:=by clear*-P b;omega
 suffices answer:0<=519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund by
  simp only[EdgeRate70.value,uvo,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(519*r-518*e-308*g+630*i-630*v+206*D+154*c+36*x+9*fund):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-G S H C M T A E U V F B K L;lia)
 ·(clear*-G S H C P A E U V F B K L O;lia)
 ·obtain W|W:=lt_or_ge r 90
  ·(clear*-G W Q j C M P A E F B K L O;lia)
  ·obtain N|N:=N
   ·(clear*-G W Q H C M T A E N F B K L;lia)
   ·(clear*-G Q H C M P A l E N F B K O;lia)
 ·(clear*-G S H C M T A E U V F B L O;lia)
theorem uAuF (height:h=32):uvo.Good72 9 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8f base cur height pos floor
 ·exact uB8g base cur height pos floor
 ·exact uB8h base cur height pos floor
 ·exact uB8i base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row9_94
end
section
section ProofsMoreEdge72row13_72043
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvE:EdgeRate70:=⟨924,6077,-7000,-4155,1847,-14000,2770,0,2078,462⟩
private theorem uDOf (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (o:h=128):0<=uvE.value i v k r e g c x D:=by
 obtain ⟨N,p,W,q,M,f,n,b,s,C,P,O,K⟩:=l
 obtain ⟨E,V,d,A,t,u,L,F,G,U⟩:=m
 have B:0<=h-128/\0<=128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear*-hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·(clear*-Q K M f;lia)
 ·obtain G|G|G:=G
  ·obtain d|d:=d
   ·(clear*-H P O E d W G B M n b C;lia)
   ·(clear*-H N P O E d W G B M b C;lia)
  ·obtain F|F|F|F:=F
   ·(clear*-H N P E V W F G B M f C;lia)
   ·(clear*-F G B;lia)
   ·obtain S|S:=lt_or_ge k 385
    ·obtain A|A:=A
     ·obtain L|L|L|L:=L
      ·(clear*-H N P O E V A L F B M C;lia)
      ·(clear*-H Q N P O K E V A L F B C;lia)
      ·(clear*-H Q P O K E V A L F B M C;lia)
      ·(clear*-H Q N P O K E V A L F B C;lia)
     ·(clear*-S A F B;lia)
    ·obtain A|A:=A
     ·(clear*-H Q S N P O K E A B M C;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T K A M;lia)
      ·(clear*-H T N P O K E A W F B C;lia)
   ·obtain S|S:=lt_or_ge k 129
    ·obtain A|A:=A
     ·obtain L|L|L|L:=L
      ·(clear*-H N O E V A L F G B M C;lia)
      ·(clear*-H Q N O K E V A L F G B C;lia)
      ·(clear*-H Q O K E V A L F G B M C;lia)
      ·(clear*-H Q N O K E V A L F G B C;lia)
     ·(clear*-S A G B;lia)
    ·obtain A|A:=A
     ·(clear*-H Q S N O K E A F B M C;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T K A M;lia)
      ·(clear*-H T N O K E A W F G B C;lia)
  ·obtain U|U|U:=U
   ·obtain S|S:=lt_or_ge k 1
    ·obtain j|j:=lt_or_ge i 1
     ·(clear*-H Q S j P K E G U f b C;lia)
     ·(clear*-H Q j P K E W G U M b C;lia)
    ·obtain A|A:=A
     ·(clear*-H Q S N P K E A U M C;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T K A M;lia)
      ·(clear*-H T N P K E A W G U b C;lia)
   ·(clear*-G U B;lia)
   ·(clear*-G U B;lia)
private theorem uDOg (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=128):0<=uvE.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear*-hn;omega
 (clear*-P C K L M E N O F G H;lia)
private theorem uDOh (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase270 i v k r e w g a c x D h)
 (s:h=128):0<=uvE.value i v k r e g c x D:=by
 obtain ⟨S,t,L,u,E,f,y,M,o,j,B,z,P⟩:=p
 obtain ⟨l,b,Q,N,A,Ua,Ub,Uc,Ud,Ue,Uf,G,V,O,H,Ug,Uh,F⟩:=q
 have K:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have C:0<=-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear*-hn;omega
 obtain W|W:=lt_or_ge ((r-e)/2) 0
 ·(clear*-W P E f;lia)
 ·obtain O|O:=O
  ·obtain F|F|F|F:=F
   ·obtain A|A|A:=A
    ·obtain m|m:=lt_or_ge k 1
     ·obtain H|H:=H
      ·(clear*-C W m B P N A G O H K E M;lia)
      ·(clear*-C m B N A L G O H K E M;lia)
     ·obtain H|H:=H
      ·(clear*-C W m S B P N A O H K E;lia)
      ·obtain T|T:=lt_or_ge ((r-e)/2) 1
       ·(clear*-T P H E;lia)
       ·obtain n|n:=lt_or_ge w 1
        ·(clear*-C T n S B P b N A L G O K;lia)
        ·(clear*-C T n B P N A L G O K E M;lia)
    ·(clear*-A F K;lia)
    ·(clear*-C B b A L G V F K E f M;lia)
   ·obtain d|d:=lt_or_ge k 1
    ·obtain Q|Q:=Q
     ·obtain A|A|A:=A
      ·obtain H|H:=H
       ·(clear*-C W d B P N A G O H K E M;lia)
       ·(clear*-C d B N A L G O H K E M;lia)
      ·(clear*-Q A K;lia)
      ·(clear*-C d B Q A L G V K E f M;lia)
     ·obtain U|U:=lt_or_ge i 1
      ·(clear*-C W d U B P Q N G F f M;lia)
      ·(clear*-C W U B P Q N L G F E M;lia)
    ·obtain H|H:=H
     ·obtain A|A|A:=A
      ·(clear*-C W d S B P N A O H K E;lia)
      ·(clear*-C W d S B P N A H F E;lia)
      ·(clear*-C B A L G V H F K E f M;lia)
     ·obtain U|U:=lt_or_ge ((r-e)/2) 1
      ·(clear*-U P H E;lia)
      ·obtain T|T:=lt_or_ge w 1
       ·obtain A|A|A:=A
        ·(clear*-C U T S B P b N A L G O K;lia)
        ·(clear*-C U T S B P b N A L G F;lia)
        ·(clear*-C S B A L G V H F K E M;lia)
       ·obtain A|A|A:=A
        ·(clear*-C U T B P N A L G O K E M;lia)
        ·(clear*-C U T B P N A L G F E M;lia)
        ·(clear*-C T B A L G V H F K E M;lia)
   ·(clear*-C S B l L G O F K E M o j;lia)
   ·(clear*-C S B l L G O F K E M j;lia)
  ·obtain F|F|F|F:=F
   ·(clear*-C B b N L G V O F K E M;lia)
   ·obtain Q|Q:=Q
    ·(clear*-C B b Q N L G V O K E M;lia)
    ·(clear*-C B b Q N L G O F K E M;lia)
   ·(clear*-C S B l L G V F K E M o j;lia)
   ·(clear*-C S B l L G V F K E M j;lia)
private theorem uDOi (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase370 i v k r e w g a c x D h)
 (q:h=128):0<=uvE.value i v k r e g c x D:=by
 obtain ⟨S,p,E,s,F,t,u,G,P,V,H,O,T⟩:=n
 obtain ⟨U,f,M,Q,y,A,z,Ua,Ub,Uc,K,B,W,Ud,N⟩:=o
 have C:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x by
  simp only[EdgeRate70.value,uvE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(924*k+6077*r-7000*e-4155*g+1847*i-14000*v+2770*D+2078*c+462*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-L S H O Q A E B W C F G P;lia)
 ·(clear*-L H U f A E B W C F G P V;lia)
 ·obtain b|b:=lt_or_ge r 358
  ·(clear*-b p U A E B C G P;lia)
  ·obtain d|d:=lt_or_ge ((r-e)/2) 179
   ·(clear*-b d T F;lia)
   ·obtain K|K|K|K:=K
    ·(clear*-L S H O Q A E K B C F G P;lia)
    ·(clear*-L b H f E K B W F G P V;lia)
    ·(clear*-L S H O U E K B C F G P V;lia)
    ·obtain N|N:=N
     ·obtain M|M:=M
      ·(clear*-L H O M Q A E B N C F G P;lia)
      ·(clear*-L d S H O T M Q K N C F G;lia)
     ·obtain j|j:=lt_or_ge v 1
      ·(clear*-L d j H O T Q A E B N C F G;lia)
      ·obtain l|l:=lt_or_ge k 335
       ·(clear*-j l U E K B N C G;lia)
       ·obtain m|m:=lt_or_ge ((r-e)/2) 180
        ·(clear*-l m T U A B N C F;lia)
        ·obtain M|M:=M
         ·(clear*-L S H O M Q A E B N C F G;lia)
         ·(clear*-L m S H O T f M Q E K B N C;lia)
 ·(clear*-L S H O Q A E B W C F P V;lia)
theorem uApY (height:h=128):uvE.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOf base cur height
 ·exact uDOg base cur height
 ·exact uDOh base cur height
 ·exact uDOi base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row13_72043
section ProofsTEdgeCost14x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMk (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (o:h=256):0<=uyI.value i v k r e g c x D:=by
 obtain ⟨S,m,P,p,H,f,n,T,q,E,K,V,N⟩:=j
 obtain ⟨F,b,U,B,s,t,L,M,A,C⟩:=l
 have O:0<=h-256/\0<=256-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*0+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*0+34*c+7*x):=by clear*-hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·(clear*-Q N H f;lia)
 ·obtain A|A|A:=A
  ·obtain U|U:=U
   ·(clear*-G K V F U P A O H n T E;lia)
   ·(clear*-G S K V F U P A O H T E;lia)
  ·obtain M|M|M|M:=M
   ·(clear*-G S K F b P M A O H f E;lia)
   ·(clear*-M A O;lia)
   ·(clear*-G Q S K V N F b P M O H E;lia)
   ·(clear*-G Q S V N F b P M A O H E;lia)
  ·obtain C|C|C:=C
   ·obtain W|W:=lt_or_ge k 1
    ·obtain B|B:=B
     ·obtain L|L|L|L:=L
      ·(clear*-G K F B L A C H T E;lia)
      ·(clear*-G Q K N F B L A C T E;lia)
      ·(clear*-G m K F L P A C H T E;lia)
      ·(clear*-G Q W K N F B L A C T E;lia)
     ·(clear*-W B A;lia)
    ·obtain B|B:=B
     ·(clear*-G Q W S K N F B C H E;lia)
     ·obtain d|d:=lt_or_ge ((r-e)/2) 1
      ·(clear*-d N B H;lia)
      ·(clear*-G d S K N F B P A C E;lia)
   ·(clear*-A C O;lia)
   ·(clear*-A C O;lia)
private theorem uDMl (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=256):0<=uyI.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-256/\0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=by clear*-hn;omega
 (clear*-P C K L M E N O F G H;lia)
private theorem uDMm (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase270 i v k r e w g a c x D h)
 (n:h=256):0<=uyI.value i v k r e g c x D:=by
 obtain ⟨T,m,K,o,C,S,p,E,f,U,F,q,V⟩:=j
 obtain ⟨W,O,s,P,B,t,u,y,z,Ua,Ub,G,M,Q,N,Uc,Ud,A⟩:=l
 have L:0<=h-256/\0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=by clear*-hn;omega
 obtain b|b:=lt_or_ge ((r-e)/2) 0
 ·(clear*-b V C S;lia)
 ·obtain Q|Q:=Q
  ·obtain A|A|A|A:=A
   ·obtain B|B|B:=B
    ·(clear*-H F O P B K G M L C S E;lia)
    ·(clear*-B A L;lia)
    ·(clear*-H F O B K G M A L C S E;lia)
   ·obtain N|N:=N
    ·obtain B|B|B:=B
     ·(clear*-H F P B K G M N L C S E;lia)
     ·(clear*-H b F V P B G N A S E;lia)
     ·(clear*-H F B K G M N A L C S E;lia)
    ·obtain d|d:=lt_or_ge ((r-e)/2) 1
     ·(clear*-d V N C;lia)
     ·obtain B|B|B:=B
      ·(clear*-H F O P B K G M N L C E;lia)
      ·(clear*-H d T F V O P B K G A E;lia)
      ·(clear*-H T F B K G M N A L C E;lia)
   ·(clear*-H m F W K G Q A L C E f U;lia)
   ·(clear*-H T F W K G Q A L C E U;lia)
  ·obtain A|A|A|A:=A
   ·(clear*-H F O P K G M Q A L C E;lia)
   ·(clear*-H F O P K G M Q A L C E;lia)
   ·(clear*-H F W O K G M A L C E f U;lia)
   ·(clear*-H T F W K G M A L C E U;lia)
private theorem uDMn (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase370 i v k r e w g a c x D h)
 (s:h=256):0<=uyI.value i v k r e g c x D:=by
 obtain ⟨m,d,F,t,B,u,y,N,O,T,C,L,n⟩:=o
 obtain ⟨U,q,P,Q,z,A,Ua,Ub,Uc,Ud,G,H,V,W,S⟩:=p
 have K:0<=h-256/\0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x by
  simp only[EdgeRate70.value,uyI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have E:0<=-1-(13*k+83*r-96*e-57*g+13*i-132*v+38*D+23*e+34*c+7*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-E C L Q A F H V W K B N O;lia)
 ·(clear*-E C U A F H V W K B N O T;lia)
 ·obtain M|M:=lt_or_ge r 717
  ·(clear*-M d U A F H K N O;lia)
  ·obtain G|G|G|G:=G
   ·(clear*-E M C L Q A F G H K B N O;lia)
   ·(clear*-E M C F G H V W B N O T;lia)
   ·(clear*-E M C L U F G H K B N O T;lia)
   ·obtain P|P:=P
    ·(clear*-E M C L P Q A F H K B N O;lia)
    ·obtain f|f:=lt_or_ge k 665
     ·(clear*-E M f d C L P Q F G B N;lia)
     ·obtain b|b:=lt_or_ge k 666
      ·obtain j|j:=lt_or_ge i 1
       ·(clear*-E M b j d C L P Q G B N;lia)
       ·(clear*-E M f j C L P Q F K B;lia)
      ·obtain S|S:=S
       ·(clear*-E M b m C L A H S K B O T;lia)
       ·obtain l|l:=lt_or_ge ((r-e)/2) 359
        ·(clear*-b l n U A H S K B;lia)
        ·(clear*-E l m C L n q P Q F G H S K;lia)
 ·(clear*-E C L Q A F H V W K B O T;lia)
theorem uB9P (height:h=256):uyI.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMk base cur height
 ·exact uDMl base cur height
 ·exact uDMm base cur height
 ·exact uDMn base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxk:EdgeRate70:=⟨142,929,-1071,-637,1376,-1296,425,2000,319,71⟩
private theorem uDOj (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase070 i v k r e w g a c x D h)
 (m:h=256):0<=uxk.value i v k r e g c x D:=by
 obtain ⟨L,n,P,o,E,U,l,V,p,F,N,Q,O⟩:=f
 obtain ⟨G,W,T,A,q,s,t,C,B,M⟩:=j
 have H:0<=h-256/\0<=256-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*0+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*0+319*c+71*x):=by clear*-hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·(clear*-S O E U;lia)
 ·obtain B|B|B:=B
  ·obtain T|T:=T
   ·(clear*-K N Q G T P B H E l V F;lia)
   ·(clear*-K L N Q G T P B H E V F;lia)
  ·obtain C|C|C|C:=C
   ·(clear*-K L N G W P C B H E U F;lia)
   ·(clear*-C B H;lia)
   ·obtain A|A:=A
    ·(clear*-K S L N Q O G W A C H E F;lia)
    ·(clear*-K L N Q G A P C H E F;lia)
   ·obtain A|A:=A
    ·(clear*-K S L Q O G W A C B H E F;lia)
    ·(clear*-K L Q G A P C B H E F;lia)
  ·obtain M|M|M:=M
   ·obtain b|b:=lt_or_ge k 1
    ·(clear*-K S b L N O G B M U V F;lia)
    ·obtain A|A:=A
     ·(clear*-K S b L N O G A M E F;lia)
     ·obtain d|d:=lt_or_ge ((r-e)/2) 1
      ·(clear*-d O A E;lia)
      ·(clear*-K d L N O G A P B M F;lia)
   ·(clear*-B M H;lia)
   ·(clear*-B M H;lia)
private theorem uDOk (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=256):0<=uxk.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-256/\0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=by clear*-hn;omega
 (clear*-P C H K L M E N O F G;lia)
private theorem uDOl (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (l:h=256):0<=uxk.value i v k r e g c x D:=by
 obtain ⟨K,j,P,W,Q,S,m,E,b,T,F,n,o⟩:=d
 obtain ⟨U,L,p,O,B,q,s,t,u,y,z,G,M,N,Ua,Ub,Uc,A⟩:=f
 have C:0<=h-256/\0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=by clear*-hn;omega
 obtain V|V:=lt_or_ge w 263
 ·obtain N|N:=N
  ·obtain A|A|A|A:=A
   ·obtain B|B|B:=B
    ·(clear*-H K F L O B G M C Q S E;lia)
    ·(clear*-B A C;lia)
    ·(clear*-H K F L B G M A C Q S E;lia)
   ·obtain B|B|B:=B
    ·(clear*-H K F L O B G M C Q S E;lia)
    ·(clear*-H K F L O B G A C Q S E;lia)
    ·(clear*-H K F L B G M A C Q S E;lia)
   ·(clear*-H K F U L G N W A C E b T;lia)
   ·(clear*-H K F U L P G N A C E T;lia)
  ·obtain A|A|A|A:=A
   ·(clear*-H K F L O P G M N A C E;lia)
   ·(clear*-H K F L O P G M N A C E;lia)
   ·(clear*-H V K F U L G M A C E b T;lia)
   ·(clear*-H K F U L P G M A C E T;lia)
 ·(clear*-H V j F O P G M W C E T;lia)
private theorem uDOm (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase370 i v k r e w g a c x D h)
 (f:h=256):0<=uxk.value i v k r e g c x D:=by
 obtain ⟨B,b,j,K,l,m,n,L,C,N,E,M,T⟩:=V
 obtain ⟨U,d,o,O,p,A,q,s,t,u,y,F,P,Q,z⟩:=W
 have G:0<=h-256/\0<=256-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x by
  simp only[EdgeRate70.value,uxk,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(142*k+929*r-1071*e-637*g+1376*i-1296*v+425*D+2000*e+319*c+71*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-H B E M O A F P Q G K L C;lia)
 ·(clear*-H B E U A F P Q G K L C N;lia)
 ·obtain S|S:=lt_or_ge ((r-e)/2) 359
  ·(clear*-H S B b E M T U A F G L C N;lia)
  ·(clear*-H S B E M T d O A F G K L C;lia)
 ·(clear*-H B E M O A F P Q G K C N;lia)
theorem uBUO (height:h=256):uxk.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOj base cur height
 ·exact uDOk base cur height
 ·exact uDOl base cur height
 ·exact uDOm base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost14x70
section ProofsTEdgeCost15x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMo (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase070 i v k r e w g a c x D h)
 (q:256<=h):0<=uyJ.value i v k r e g c x D:=by
 obtain ⟨G,s,Q,t,K,b,n,d,u,C,M,O,N⟩:=o
 obtain ⟨E,S,P,B,y,z,H,A,T,L⟩:=p
 have U:0<=h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear*-hn;omega
 obtain V|V:=lt_or_ge D 0
 ·obtain L|L|L:=L
  ·linarith only[V,L]
  ·obtain P|P:=P
   ·(clear*-F M O E P Q L U K n d C;lia)
   ·(clear*-F G M O E P Q L U K d C;lia)
  ·obtain W|W:=lt_or_ge ((r-e)/2) 0
   ·(clear*-W N K b;lia)
   ·obtain B|B:=B
    ·obtain A|A|A|A:=A
     ·(clear*-F G M E S B A L U K b C;lia)
     ·(clear*-A L U;lia)
     ·obtain H|H|H|H:=H
      ·(clear*-F G M O E S B H A K C;lia)
      ·(clear*-F W G M O N E S B H A C;lia)
      ·(clear*-F G M O E S B H A K C;lia)
      ·(clear*-F W G M O N E B H A C;lia)
     ·obtain H|H|H|H:=H
      ·(clear*-F G O E S B H A L K C;lia)
      ·(clear*-F W G O N E S B H A L C;lia)
      ·(clear*-F G O E S B H A L K C;lia)
      ·(clear*-F W G O N E B H A L C;lia)
    ·obtain f|f:=lt_or_ge ((r-e)/2) 1
     ·(clear*-f N B K;lia)
     ·obtain A|A|A|A:=A
      ·(clear*-F G M E S B Q A L U K C;lia)
      ·(clear*-A L U;lia)
      ·(clear*-F f G M O N E B Q A C;lia)
      ·(clear*-F f G O N E B Q A L C;lia)
 ·obtain j|j:=lt_or_ge ((r-e)/2) 0
  ·(clear*-j N K b;lia)
  ·obtain T|T|T:=T
   ·obtain P|P:=P
    ·(clear*-F V M E P Q T U K n d C;lia)
    ·(clear*-F V G M E P Q T U K d C;lia)
   ·(clear*-F V G M E S Q T U K b C;lia)
   ·obtain l|l:=lt_or_ge k 1
    ·(clear*-F V j l G M N E T b d C;lia)
    ·obtain B|B:=B
     ·(clear*-F V j l G M N E B K C;lia)
     ·obtain m|m:=lt_or_ge ((r-e)/2) 1
      ·(clear*-m N B K;lia)
      ·(clear*-F V m G M N E B Q T C;lia)
private theorem uDMp (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:256<=h):0<=uyJ.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear*-hn;omega
 (clear*-P C K L M E N O F G H;lia)
private theorem uDMq (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase270 i v k r e w g a c x D h)
 (n:256<=h):0<=uyJ.value i v k r e g c x D:=by
 obtain ⟨E,o,V,p,C,M,q,H,m,W,F,s,O⟩:=j
 obtain ⟨b,P,t,Q,A,u,y,z,Ua,Ub,Uc,K,N,Ud,S,Ue,Uf,B⟩:=l
 have L:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear*-hn;omega
 obtain T|T:=lt_or_ge D 630
 ·(clear*-G T E F b V K N L C H W;lia)
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·(clear*-G E F P Q A K N L C M H;lia)
   ·(clear*-A B L;lia)
   ·(clear*-G E F P A K N B L C M H;lia)
  ·obtain U|U:=lt_or_ge ((r-e)/2) 0
   ·(clear*-U O C M;lia)
   ·obtain A|A|A:=A
    ·(clear*-G E F P Q A K N L C M H;lia)
    ·obtain d|d:=lt_or_ge k 1
     ·(clear*-G U d E F O Q A K B M H;lia)
     ·obtain S|S:=S
      ·(clear*-G U d E F O Q A S B C;lia)
      ·obtain f|f:=lt_or_ge ((r-e)/2) 1
       ·(clear*-f O S C;lia)
       ·(clear*-G f E F O Q A V K B C H;lia)
    ·(clear*-G E F A V K N B L C M H;lia)
  ·(clear*-G T E F b P K B L C H m W;lia)
  ·(clear*-G T E F b P K N B C H W;lia)
private theorem uDMr (T:EdgeCore70 i v k r e w g a c x D h) (U:EdgeCase370 i v k r e w g a c x D h)
 (W:256<=h):0<=uyJ.value i v k r e g c x D:=by
 obtain ⟨B,b,V,d,C,f,j,L,E,M,F,N,l⟩:=T
 obtain ⟨Q,m,n,S,o,A,p,q,s,t,u,G,O,P,y⟩:=U
 have H:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x by
  simp only[EdgeRate70.value,uyJ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(10*k+66*r-76*e-45*g+93*i-100*v+30*D+28*c+5*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-K B F N S A G O P H C L E;lia)
 ·(clear*-K B F Q A G O P H C L E M;lia)
 ·(clear*-K B F N Q A V G H C L E M;lia)
 ·(clear*-K B F N S A G O P H C E M;lia)
theorem uB9Q (height:256<=h):uyJ.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMo base cur height
 ·exact uDMp base cur height
 ·exact uDMq base cur height
 ·exact uDMr base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxl:EdgeRate70:=⟨32718,215216,-247934,-147038,32718,-300000,98026,0,73519,16359⟩
private theorem uDOn (o:EdgeCore70 i v k r e w g a c x D h) (p:EdgeCase070 i v k r e w g a c x D h)
 (s:256<=h):0<=uxl.value i v k r e g c x D:=by
 obtain ⟨U,q,P,t,C,d,n,S,u,E,H,V,N⟩:=o
 obtain ⟨F,W,Q,A,y,z,T,B,K,L⟩:=p
 have M:0<=h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear*-hn;omega
 obtain O|O:=lt_or_ge D 0
 ·obtain L|L|L:=L
  ·linarith only[O,L]
  ·obtain Q|Q:=Q
   ·(clear*-G H V F Q P L M C n S E;lia)
   ·(clear*-G U H V F Q P L M C S E;lia)
  ·obtain f|f:=lt_or_ge ((r-e)/2) 0
   ·(clear*-f N C d;lia)
   ·obtain A|A:=A
    ·obtain B|B|B|B:=B
     ·(clear*-G H F W A B L M C d E;lia)
     ·(clear*-B L M;lia)
     ·(clear*-G f H V N F W A B M C E;lia)
     ·(clear*-G f V N F W A B L M C E;lia)
    ·obtain j|j:=lt_or_ge ((r-e)/2) 1
     ·(clear*-j N A C;lia)
     ·obtain B|B|B|B:=B
      ·(clear*-G U H F W A P B L M C E;lia)
      ·(clear*-B L M;lia)
      ·(clear*-G j U H V N F A P B M E;lia)
      ·(clear*-G j U V N F A P B L M E;lia)
 ·obtain b|b:=lt_or_ge ((r-e)/2) 0
  ·(clear*-b N C d;lia)
  ·obtain K|K|K:=K
   ·obtain Q|Q:=Q
    ·(clear*-G O H F Q P K M C n S E;lia)
    ·(clear*-G O U H F Q P K M C S E;lia)
   ·(clear*-G O U H F W P K M C d E;lia)
   ·obtain l|l:=lt_or_ge k 1
    ·obtain A|A:=A
     ·obtain T|T|T|T:=T
      ·(clear*-G O H F A T K C S E;lia)
      ·(clear*-G O b H N F A T K S E;lia)
      ·(clear*-G O q H F T P K C S E;lia)
      ·(clear*-G O b l H N F A T K S E;lia)
     ·(clear*-l A K;lia)
    ·obtain A|A:=A
     ·(clear*-G O b l U H N F A C E;lia)
     ·obtain m|m:=lt_or_ge ((r-e)/2) 1
      ·(clear*-m N A C;lia)
      ·(clear*-G O m U H N F P K C S E;lia)
private theorem uDOo (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:256<=h):0<=uxl.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear*-hn;omega
 (clear*-P C K L M E N O F G H;lia)
private theorem uDOp (q:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase270 i v k r e w g a c x D h)
 (t:256<=h):0<=uxl.value i v k r e g c x D:=by
 obtain ⟨W,b,O,u,E,d,y,F,p,l,G,z,N⟩:=q
 obtain ⟨m,o,S,P,A,Ua,Ub,Uc,Ud,Ue,Uf,H,f,Q,B,Ug,Uh,K⟩:=s
 have C:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear*-hn;omega
 obtain U|U:=lt_or_ge ((r-e)/2) 0
 ·(clear*-U N E d;lia)
 ·obtain Q|Q:=Q
  ·obtain K|K|K|K:=K
   ·obtain A|A|A:=A
    ·obtain n|n:=lt_or_ge k 1
     ·obtain B|B:=B
      ·obtain M|M:=lt_or_ge e 1
       ·(clear*-L M G P A H Q B C d F;lia)
       ·obtain T|T:=lt_or_ge i 1
        ·(clear*-U n M T b N H F;lia)
        ·obtain V|V:=lt_or_ge k 0
         ·(clear*-U M V b N O H F;lia)
         ·(clear*-L U T V G N P A Q B C E;lia)
      ·(clear*-L n G P A O H Q B C E F;lia)
     ·obtain B|B:=B
      ·(clear*-L U n W G N P A Q B C E;lia)
      ·obtain M|M:=lt_or_ge ((r-e)/2) 1
       ·(clear*-M N B E;lia)
       ·(clear*-L M W G N P A O H Q C E F;lia)
    ·(clear*-A K C;lia)
    ·(clear*-L W G A O H f K C E d F;lia)
   ·obtain j|j:=lt_or_ge k 1
    ·obtain S|S:=S
     ·obtain A|A|A:=A
      ·obtain M|M:=lt_or_ge e 1
       ·(clear*-L M G o P A H Q C d F;lia)
       ·obtain T|T:=lt_or_ge i 1
        ·(clear*-U j M T b N H F;lia)
        ·obtain V|V:=lt_or_ge k 0
         ·(clear*-U M V b N O H F;lia)
         ·(clear*-L U T V G N P A O Q C E;lia)
      ·(clear*-S A C;lia)
      ·(clear*-L j G S A O H f C E d F;lia)
     ·obtain B|B:=B
      ·obtain M|M:=lt_or_ge e 1
       ·(clear*-L M G S P H B K C d F;lia)
       ·obtain T|T:=lt_or_ge i 1
        ·(clear*-U j M T b N H F;lia)
        ·obtain V|V:=lt_or_ge k 0
         ·(clear*-U M V b N O H F;lia)
         ·(clear*-L U T V G N S P B K C E;lia)
      ·(clear*-L j G S P O H B K C E F;lia)
    ·obtain S|S:=S
     ·obtain A|A|A:=A
      ·obtain B|B:=B
       ·(clear*-L U j W G N P A Q B C E;lia)
       ·obtain T|T:=lt_or_ge ((r-e)/2) 1
        ·(clear*-T N B E;lia)
        ·(clear*-L T W G N P A O H Q C E F;lia)
      ·(clear*-S A C;lia)
      ·(clear*-L W G S A O H f C E d F;lia)
     ·obtain B|B:=B
      ·(clear*-L U j W G N S P B K C E;lia)
      ·obtain M|M:=lt_or_ge ((r-e)/2) 1
       ·(clear*-M N B E;lia)
       ·(clear*-L M W G N S P O H K C E F;lia)
   ·clear*-b G m O H Q K C E F p l L;omega
   ·(clear*-L W G m O H Q K C E F l;lia)
  ·obtain K|K|K|K:=K
   ·(clear*-L G o P O H f Q K C E F;lia)
   ·(clear*-L G o P O H f Q K C E F;lia)
   ·(clear*-L b G m O H f K C E F p l;lia)
   ·(clear*-L W G m O H f K C E F l;lia)
private theorem uDOq (W:EdgeCore70 i v k r e w g a c x D h) (b:EdgeCase370 i v k r e w g a c x D h)
 (d:256<=h):0<=uxl.value i v k r e g c x D:=by
 obtain ⟨f,O,B,j,F,l,m,G,C,L,H,P,n⟩:=W
 obtain ⟨M,o,p,V,q,A,s,t,u,y,z,E,Q,S,Ua⟩:=b
 have N:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x by
  simp only[EdgeRate70.value,uxl,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(32718*k+215216*r-247934*e-147038*g+32718*i-300000*v+98026*D+73519*c+16359*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-K H P V A B E Q S N F G C;lia)
 ·(clear*-K H M A B E Q S N F G C L;lia)
 ·obtain T|T:=lt_or_ge r 717
  ·(clear*-T O M A B E N G C;lia)
  ·obtain U|U:=lt_or_ge D (-256)
   ·(clear*-K U O H P M A B E F G C L;lia)
   ·(clear*-K T U O H M A B E F G C L;lia)
 ·(clear*-K H P V A B E Q S N F C L;lia)
theorem uBUP (height:256<=h):uxl.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOn base cur height
 ·exact uDOo base cur height
 ·exact uDOp base cur height
 ·exact uDOq base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost15x70
section ProofsTEdgeCost12x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMc (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=128):0<=uyG.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,d,m,f,q,C,O,N,L⟩:=j
 obtain ⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have S:0<=h-128/\0<=128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*0+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*0+36*c+8*x):=by clear*-hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·(clear*-T L M d;lia)
 ·obtain G|G|G:=G
  ·obtain b|b:=b
   ·(clear*-H O N E b W G S M m f C;lia)
   ·(clear*-H K O N E b W G S M f C;lia)
  ·obtain B|B|B|B:=B
   ·(clear*-H K O E V W B G S M d C;lia)
   ·(clear*-B G S;lia)
   ·obtain P|P:=lt_or_ge k 385
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·(clear*-H K O N E V A F B M C;lia)
      ·(clear*-H T K O N L E V A F B C;lia)
      ·(clear*-H K O N E V A F B M C;lia)
      ·(clear*-H T K O N L E A F B C;lia)
     ·(clear*-P A B S;lia)
    ·obtain A|A:=A
     ·(clear*-H T P K O N L E A S M C;lia)
     ·obtain Q|Q:=lt_or_ge ((r-e)/2) 1
      ·(clear*-Q L A M;lia)
      ·(clear*-H Q K O N L E A W B C;lia)
   ·obtain P|P:=lt_or_ge k 129
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·(clear*-H K N E V A F B G M C;lia)
      ·(clear*-H T K N L E V A F B G C;lia)
      ·(clear*-H K N E V A F B G M C;lia)
      ·(clear*-H T K N L E A F B G C;lia)
     ·(clear*-P A G S;lia)
    ·obtain A|A:=A
     ·(clear*-H T P K N L E A B S M C;lia)
     ·obtain Q|Q:=lt_or_ge ((r-e)/2) 1
      ·(clear*-Q L A M;lia)
      ·(clear*-H Q K N L E A W B G C;lia)
  ·obtain U|U|U:=U
   ·obtain P|P:=lt_or_ge k 1
    ·(clear*-H T P K O L E G U d f C;lia)
    ·obtain A|A:=A
     ·(clear*-H T P K O L E A U M C;lia)
     ·obtain Q|Q:=lt_or_ge ((r-e)/2) 1
      ·(clear*-Q L A M;lia)
      ·(clear*-H Q K O L E A W G U C;lia)
   ·(clear*-G U S;lia)
   ·(clear*-G U S;lia)
private theorem uDMd (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=128):0<=uyG.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=by clear*-hn;omega
 (clear*-P C H K L M E N O F G;lia)
private theorem uDMe (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase270 i v k r e w g a c x D h)
 (o:h=128):0<=uyG.value i v k r e g c x D:=by
 obtain ⟨K,p,M,n,f,Q,q,C,j,S,E,s,b⟩:=l
 obtain ⟨U,F,t,P,B,u,y,z,Ua,Ub,Uc,G,N,O,T,Ud,Ue,A⟩:=m
 have L:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=by clear*-hn;omega
 obtain V|V:=lt_or_ge r 199
 ·obtain d|d:=lt_or_ge w 132
  ·obtain O|O:=O
   ·obtain A|A|A|A:=A
    ·obtain B|B|B:=B
     ·obtain T|T:=T
      ·(clear*-H K E F P B G N T Q C;lia)
      ·(clear*-H K E F P B M G O T C;lia)
     ·(clear*-B A L;lia)
     ·(clear*-H K E F B M G N A L Q C;lia)
    ·obtain W|W:=lt_or_ge ((r-e)/2) 0
     ·(clear*-W b f Q;lia)
     ·obtain B|B|B:=B
      ·(clear*-H W K E b F P B G N O C;lia)
      ·(clear*-H W K E b F P B G A Q C;lia)
      ·(clear*-H K E F B M G N A L Q C;lia)
    ·(clear*-H K E U F M G O A L C j S;lia)
    ·(clear*-H K E U F G O A L f C S;lia)
   ·obtain A|A|A|A:=A
    ·(clear*-H K E F P M G N O A L C;lia)
    ·(clear*-H K E F P M G N O A L C;lia)
    ·(clear*-V d U A L j;lia)
    ·(clear*-H V E U F M G N A L C S;lia)
  ·(clear*-H d E F P M G N n L C S;lia)
 ·(clear*-H V K E F P M G N L C S;lia)
private theorem uDMf (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase370 i v k r e w g a c x D h)
 (n:h=128):0<=uyG.value i v k r e g c x D:=by
 obtain ⟨K,f,S,T,o,p,q,E,F,U,G,L,s⟩:=j
 obtain ⟨Q,M,O,P,t,A,u,y,z,Ua,Ub,B,V,m,N⟩:=l
 have C:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x by
  simp only[EdgeRate70.value,uyG,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(16*k+105*r-121*e-72*g+147*i-165*v+48*D+172*e+36*c+8*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-H K G L M P A B V C T E F;lia)
 ·(clear*-H K G Q M A B V C T E F U;lia)
 ·obtain W|W:=lt_or_ge r 358
  ·(clear*-W f Q A S B C E F;lia)
  ·obtain b|b:=lt_or_ge i 1
   ·obtain d|d:=lt_or_ge r 359
    ·(clear*-b d f Q A B C E F;lia)
    ·obtain N|N:=N
     ·obtain O|O:=O
      ·(clear*-H K G L M O P A B N C E F;lia)
      ·(clear*-H d K G L M O P B N C E F;lia)
     ·(clear*-H K G L Q M A S B N C E U;lia)
   ·(clear*-H W b G L M P A S B C E F;lia)
 ·(clear*-H K G L P A B V m C T F U;lia)
theorem uB9N (height:h=128):uyG.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMc base cur height
 ·exact uDMd base cur height
 ·exact uDMe base cur height
 ·exact uDMf base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvD:EdgeRate70:=⟨10934,71711,-82645,-49074,10934,-100000,32716,10934,24537,5467⟩
private theorem uDOX (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (p:h=128):0<=uvD.value i v k r e g c x D:=by
 obtain ⟨U,n,P,q,C,j,o,Q,s,E,L,V,H⟩:=l
 obtain ⟨F,d,W,A,t,u,O,M,B,K⟩:=m
 have N:0<=h-128/\0<=128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*0+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*0+24537*c+5467*x):=by clear*-hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·(clear*-S H C j;lia)
 ·obtain B|B|B:=B
  ·obtain W|W:=W
   ·(clear*-G L V F W P B N C o Q E;lia)
   ·(clear*-G U L V F W P B N C Q E;lia)
  ·obtain M|M|M|M:=M
   ·(clear*-G U L F d P M B N C j E;lia)
   ·(clear*-M B N;lia)
   ·obtain A|A:=A
    ·(clear*-G S L V H F d A M N C E;lia)
    ·obtain T|T:=lt_or_ge ((r-e)/2) 1
     ·(clear*-T H A C;lia)
     ·(clear*-G T U L V H F A P M N E;lia)
   ·obtain A|A:=A
    ·(clear*-G S V H F d A M B N C E;lia)
    ·obtain T|T:=lt_or_ge ((r-e)/2) 1
     ·(clear*-T H A C;lia)
     ·(clear*-G T U V H F A P M B N E;lia)
  ·obtain K|K|K:=K
   ·obtain b|b:=lt_or_ge k 1
    ·obtain A|A:=A
     ·obtain O|O|O|O:=O
      ·(clear*-G L F A O B K C Q E;lia)
      ·(clear*-G S L H F A O B K Q E;lia)
      ·(clear*-G n L F O P B K C Q E;lia)
      ·(clear*-G S b L H F A O B K Q E;lia)
     ·(clear*-b A B;lia)
    ·obtain A|A:=A
     ·(clear*-G S b U L H F A K C E;lia)
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·(clear*-f H A C;lia)
      ·(clear*-G f U L H F P B K C Q E;lia)
   ·(clear*-B K N;lia)
   ·(clear*-B K N;lia)
private theorem uDOY (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=128):0<=uvD.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=by clear*-hn;omega
 (clear*-P C K L M E N O F G H;lia)
private theorem uDOZ (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase270 i v k r e w g a c x D h)
 (q:h=128):0<=uvD.value i v k r e g c x D:=by
 obtain ⟨U,o,O,s,L,T,t,C,p,d,E,u,Q⟩:=m
 obtain ⟨l,V,H,P,A,y,z,Ua,Ub,Uc,Ud,F,S,B,K,Ue,Uf,M⟩:=n
 have N:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=by clear*-hn;omega
 obtain W|W:=lt_or_ge ((r-e)/2) 0
 ·(clear*-W Q L T;lia)
 ·obtain f|f:=lt_or_ge w 134
  ·obtain M|M|M|M:=M
   ·obtain B|B:=B
    ·obtain A|A|A:=A
     ·obtain K|K:=K
      ·(clear*-G W E Q P A F B K T C;lia)
      ·obtain j|j:=lt_or_ge ((r-e)/2) 1
       ·(clear*-j Q K L;lia)
       ·(clear*-G j E Q V P A F B L C;lia)
     ·(clear*-A M N;lia)
     ·(clear*-G U E A O F S M N L T C;lia)
    ·(clear*-G E V P O F S B M N L C;lia)
   ·obtain K|K:=K
    ·obtain H|H:=H
     ·obtain B|B:=B
      ·obtain A|A|A:=A
       ·(clear*-G W E Q P A F B K T C;lia)
       ·(clear*-H A N;lia)
       ·(clear*-G E H A O F S K N L T C;lia)
      ·(clear*-G E H P O F S B K N L C;lia)
     ·(clear*-G W E Q H P F K M T C;lia)
    ·obtain b|b:=lt_or_ge ((r-e)/2) 1
     ·(clear*-b Q K L;lia)
     ·obtain H|H:=H
      ·obtain B|B:=B
       ·obtain A|A|A:=A
        ·(clear*-G b U E Q V P A O F B C;lia)
        ·(clear*-H A N;lia)
        ·(clear*-G U E H A O F S K N L C;lia)
       ·(clear*-G E V H P O F S B N L C;lia)
      ·(clear*-G b U E Q V H P O F M C;lia)
   ·(clear*-G f E l O F S M N L C p d;lia)
   ·(clear*-G U E l O F S M N L C d;lia)
  ·(clear*-G f o E P O F S N L C d;lia)
private theorem uDOa (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase370 i v k r e w g a c x D h)
 (q:h=128):0<=uvD.value i v k r e g c x D:=by
 obtain ⟨p,P,C,s,K,t,u,E,F,Q,L,N,b⟩:=n
 obtain ⟨S,y,U,O,z,B,Ua,Ub,Uc,Ud,A,G,V,W,Ue⟩:=o
 have H:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x by
  simp only[EdgeRate70.value,uvD,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have M:0<=-1-(10934*k+71711*r-82645*e-49074*g+10934*i-100000*v+32716*D+10934*e+24537*c+5467*x):=by clear*-hn;omega
 obtain B|B|B|B:=B
 ·(clear*-M L N O B C G V W H K E F;lia)
 ·(clear*-M L S B C G V W H K E F Q;lia)
 ·obtain d|d:=lt_or_ge ((r-e)/2) 180
  ·obtain T|T:=lt_or_ge r 359
   ·obtain f|f:=lt_or_ge i 1
    ·(clear*-T f P S B G H E F;lia)
    ·obtain A|A|A|A:=A
     ·(clear*-M P L N O B C A G H K E F;lia)
     ·(clear*-M L S C A G V W H K E F Q;lia)
     ·(clear*-M P L N S C A G H K E F Q;lia)
     ·obtain j|j:=lt_or_ge w 667
      ·obtain l|l:=lt_or_ge ((r-e)/2) 179
       ·(clear*-l P b S B C G H K E F;lia)
       ·(clear*-M T f j l L N b O C A G F Q;lia)
      ·(clear*-T j P B C H E;lia)
   ·obtain A|A|A|A:=A
    ·(clear*-M P L N O B C A G H K E F;lia)
    ·(clear*-M T L C A G V W K E F Q;lia)
    ·(clear*-M T L N S C A G H K E F Q;lia)
    ·obtain m|m:=lt_or_ge v 1
     ·obtain U|U:=U
      ·(clear*-M P L N U O B C G H K E F;lia)
      ·(clear*-M T m L N U O A H K E;lia)
     ·(clear*-d m b S B C G H K E F;lia)
  ·(clear*-M d p L N b O B C G H K E F;lia)
 ·(clear*-M L N O B C G V W H K F Q;lia)
theorem uApX (height:h=128):uvD.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOX base cur height
 ·exact uDOY base cur height
 ·exact uDOZ base cur height
 ·exact uDOa base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxj:EdgeRate70:=⟨10310,67572,-77881,-46395,100000,-94498,30930,100000,23198,5155⟩
private theorem uDOb (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=128):0<=uxj.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,f,m,d,q,C,O,N,L⟩:=j
 obtain ⟨E,U,b,A,s,t,F,B,G,V⟩:=l
 have S:0<=h-128/\0<=128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*0+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*0+23198*c+5155*x):=by clear*-hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·(clear*-T L M f;lia)
 ·obtain G|G|G:=G
  ·obtain b|b:=b
   ·(clear*-H O N E b W G S M m d C;lia)
   ·(clear*-H K O N E b W G S M d C;lia)
  ·obtain B|B|B|B:=B
   ·(clear*-H K O E U W B G S M f C;lia)
   ·(clear*-B G S;lia)
   ·obtain P|P:=lt_or_ge k 385
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·(clear*-H K O N E U A F B M C;lia)
      ·(clear*-H T K O N L E U A F B C;lia)
      ·(clear*-H K O N E U A F B M C;lia)
      ·(clear*-H T K O N L E U A F B C;lia)
     ·(clear*-P A B S;lia)
    ·obtain A|A:=A
     ·(clear*-H T P K O N L E A S M C;lia)
     ·obtain Q|Q:=lt_or_ge ((r-e)/2) 1
      ·(clear*-Q L A M;lia)
      ·(clear*-H Q K O N L E A W B C;lia)
   ·obtain P|P:=lt_or_ge k 129
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·(clear*-H K N E U A F B G M C;lia)
      ·(clear*-H T K N L E U A F B G C;lia)
      ·(clear*-H K N E U A F B G M C;lia)
      ·(clear*-H T K N L E U A F B G C;lia)
     ·(clear*-P A G S;lia)
    ·obtain A|A:=A
     ·(clear*-H T P K N L E A B S M C;lia)
     ·obtain Q|Q:=lt_or_ge ((r-e)/2) 1
      ·(clear*-Q L A M;lia)
      ·(clear*-H Q K N L E A W B G C;lia)
  ·obtain V|V|V:=V
   ·obtain P|P:=lt_or_ge k 1
    ·(clear*-H T P K O L E G V f d C;lia)
    ·obtain A|A:=A
     ·(clear*-H T P K O L E A V M C;lia)
     ·obtain Q|Q:=lt_or_ge ((r-e)/2) 1
      ·(clear*-Q L A M;lia)
      ·(clear*-H Q K O L E A W G V d C;lia)
   ·(clear*-G V S;lia)
   ·(clear*-G V S;lia)
private theorem uDOc (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=128):0<=uxj.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=by clear*-hn;omega
 (clear*-P C H K L M E N O F G;lia)
private theorem uDOd (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (l:h=128):0<=uxj.value i v k r e g c x D:=by
 obtain ⟨C,m,N,n,b,Q,o,E,d,T,F,p,W⟩:=f
 obtain ⟨U,G,q,P,B,s,t,u,y,z,Ua,H,O,M,S,Ub,Uc,A⟩:=j
 have K:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=by clear*-hn;omega
 obtain M|M:=M
 ·obtain A|A|A|A:=A
  ·obtain B|B|B:=B
   ·obtain S|S:=S
    ·(clear*-L C F G P B H O S K Q E;lia)
    ·(clear*-L C F G P B N H M S K E;lia)
   ·(clear*-B A K;lia)
   ·(clear*-L C F G B H O A K b Q E;lia)
  ·obtain V|V:=lt_or_ge ((r-e)/2) 0
   ·(clear*-V W b Q;lia)
   ·obtain B|B|B:=B
    ·(clear*-L V C F W G P B H O M K E;lia)
    ·(clear*-L V C F W G P B H A Q E;lia)
    ·(clear*-L C F G B N H O A K Q E;lia)
  ·(clear*-L C F U G N H M A K E d T;lia)
  ·(clear*-L C F U G N H M A K E T;lia)
 ·obtain A|A|A|A:=A
  ·(clear*-L C F G P N H O M A K E;lia)
  ·(clear*-L C F G P N H O M A K E;lia)
  ·(clear*-L C F U G N H O A K E d T;lia)
  ·(clear*-L C F U G N H O A K E T;lia)
private theorem uDOe (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase370 i v k r e w g a c x D h)
 (s:h=128):0<=uxj.value i v k r e g c x D:=by
 obtain ⟨K,f,j,T,l,t,u,E,F,O,G,L,m⟩:=p
 obtain ⟨P,Q,U,S,y,A,z,Ua,Ub,Uc,M,B,W,n,V⟩:=q
 have C:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x by
  simp only[EdgeRate70.value,uxj,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(10310*k+67572*r-77881*e-46395*g+100000*i-94498*v+30930*D+100000*e+23198*c+5155*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-H K G L S A B W n C T E F;lia)
 ·(clear*-H K G P A B W n C T E F O;lia)
 ·obtain b|b:=lt_or_ge r 358
  ·(clear*-b f P A j B C E F;lia)
  ·obtain o|o:=lt_or_ge i 1
   ·obtain N|N:=lt_or_ge r 359
    ·(clear*-o N f P A B C E F;lia)
    ·obtain M|M|M|M:=M
     ·(clear*-H K G L Q S A M B C l E F;lia)
     ·(clear*-H N K G P Q A M B W E F O;lia)
     ·(clear*-H K G L P Q M B C l E F O;lia)
     ·obtain d|d:=lt_or_ge ((r-e)/2) 180
      ·obtain U|U:=U
       ·(clear*-H K G L Q U S A j B C E F;lia)
       ·obtain V|V:=V
        ·(clear*-H N d K G L m U S M V C E;lia)
        ·(clear*-H d K G L m P A B V C l E O;lia)
      ·(clear*-H d K G L m Q S A B C T E F;lia)
   ·obtain N|N:=lt_or_ge k 332
    ·(clear*-H b N f G L P B C T E F O;lia)
    ·(clear*-H b o N G L Q A j B C F O;lia)
 ·(clear*-H K G L S A B W n C T F O;lia)
theorem uBUN (height:h=128):uxj.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOb base cur height
 ·exact uDOc base cur height
 ·exact uDOd base cur height
 ·exact uDOe base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost12x70
end
section
section ProofsMoreEdge72row5_72345
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def ur2:EdgeRate70:=⟨1039,6481,-7519,-4577,1039,-9560,3052,14000,2288,520⟩
private theorem uDPJ (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (p:h=16):0<=ur2.value i v k r e g c x D:=by
 obtain ⟨U,m,Q,q,H,n,o,S,s,C,L,V,E⟩:=j
 obtain ⟨F,d,W,A,t,u,O,M,B,K⟩:=l
 have N:0<=h-16/\0<=16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*0+2288*c+520*x by
  simp only[EdgeRate70.value,ur2,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*0+2288*c+520*x):=by clear*-hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·(clear*-P E H n;lia)
 ·obtain B|B|B:=B
  ·obtain W|W:=W
   ·(clear*-G L V F W Q B N H o S C;lia)
   ·(clear*-G U L V F W Q B N H S C;lia)
  ·obtain M|M|M|M:=M
   ·(clear*-G P U L E F d Q M B N H C;lia)
   ·(clear*-M B N;lia)
   ·obtain A|A:=A
    ·(clear*-G P L V E F d A M N H C;lia)
    ·obtain T|T:=lt_or_ge ((r-e)/2) 1
     ·(clear*-T E A H;lia)
     ·(clear*-G T U L V E F A Q M N C;lia)
   ·obtain A|A:=A
    ·(clear*-G P V E F d A M B N H C;lia)
    ·obtain T|T:=lt_or_ge ((r-e)/2) 1
     ·(clear*-T E A H;lia)
     ·(clear*-G T U V E F A Q M B N C;lia)
  ·obtain K|K|K:=K
   ·obtain b|b:=lt_or_ge k 1
    ·obtain A|A:=A
     ·obtain O|O|O|O:=O
      ·(clear*-G L F A O B K H S C;lia)
      ·(clear*-G P L E F A O B K S C;lia)
      ·(clear*-G m L F O Q B K H S C;lia)
      ·(clear*-G P b L E F A O B K S C;lia)
     ·(clear*-b A B;lia)
    ·obtain A|A:=A
     ·(clear*-G P b U L E F A K H C;lia)
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·(clear*-f E A H;lia)
      ·(clear*-G f U L E F A Q B K S C;lia)
   ·(clear*-B K N;lia)
   ·(clear*-B K N;lia)
private theorem uDPK (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=16):0<=ur2.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x by
  simp only[EdgeRate70.value,ur2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x):=by clear*-hn;omega
 (clear*-P C H K L M E N O F G;lia)
private theorem uDPL (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase270 i v k r e w g a c x D h)
 (m:h=16):0<=ur2.value i v k r e g c x D:=by
 obtain ⟨U,f,N,Q,j,T,n,E,l,V,F,o,p⟩:=b
 obtain ⟨W,L,P,O,A,q,s,t,u,y,z,G,S,H,B,Ua,Ub,M⟩:=d
 have C:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x by
  simp only[EdgeRate70.value,ur2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x):=by clear*-hn;omega
 obtain M|M|M|M:=M
 ·obtain A|A|A:=A
  ·obtain H|H:=H
   ·obtain B|B:=B
    ·(clear*-K F L O A G H B C T E;lia)
    ·(clear*-K F L O A G H B C j E;lia)
   ·(clear*-K F L O A N G S H Q C E;lia)
  ·(clear*-A M C;lia)
  ·(clear*-K F L A N G S Q M C T E;lia)
 ·obtain P|P:=P
  ·obtain A|A|A:=A
   ·obtain H|H:=H
    ·obtain B|B:=B
     ·(clear*-K F L O A G H B C T E;lia)
     ·(clear*-K U F L O A N G H B C E;lia)
    ·(clear*-K F L O A N G S H Q C E;lia)
   ·(clear*-P A C;lia)
   ·(clear*-K F L P A N G S Q C T E;lia)
  ·obtain B|B:=B
   ·(clear*-K F L P O G B M C T E;lia)
   ·(clear*-K U F L P O N G B M C E;lia)
 ·(clear*-K f F W N G S Q M C E l V;lia)
 ·(clear*-K F W L N G S Q M C E V;lia)
private theorem uDPM (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase370 i v k r e w g a c x D h)
 (u:h=16):0<=ur2.value i v k r e g c x D:=by
 obtain ⟨s,S,H,T,t,y,z,G,M,U,B,K,d⟩:=p
 obtain ⟨W,l,N,O,Ua,C,Ub,Uc,Ud,Ue,A,L,f,o,b⟩:=q
 have E:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x by
  simp only[EdgeRate70.value,ur2,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(1039*k+6481*r-7519*e-4577*g+1039*i-9560*v+3052*D+14000*e+2288*c+520*x):=by clear*-hn;omega
 obtain C|C|C|C:=C
 ·(clear*-F B K O C H L f o E T G M;lia)
 ·(clear*-F S B W C H L f E T G M U;lia)
 ·obtain P|P:=lt_or_ge r 45
  ·(clear*-P S W C H L E G M;lia)
  ·obtain Q|Q:=lt_or_ge e 1
   ·obtain m|m:=lt_or_ge ((r-e)/2) 23
    ·(clear*-P Q m d;lia)
    ·obtain A|A|A|A:=A
     ·(clear*-F S B K O C H A L E T G M;lia)
     ·(clear*-F P B l C H A L E T G M U;lia)
     ·(clear*-F P B K W H A L E T G M U;lia)
     ·obtain N|N:=N
      ·(clear*-F S B K N O C H L E T G M;lia)
      ·(clear*-F m B K d l N O A E T G;lia)
   ·obtain A|A|A|A:=A
    ·(clear*-F Q S B K O C H A L E G M;lia)
    ·(clear*-F P Q B C H A L f E G M U;lia)
    ·(clear*-F P Q B K W H A L E G M U;lia)
    ·obtain N|N:=N
     ·(clear*-F Q S B K N O C H L E G M;lia)
     ·obtain j|j:=lt_or_ge k 42
      ·obtain n|n:=lt_or_ge i 1
       ·(clear*-F P Q j n S B K N O A G;lia)
       ·obtain V|V:=lt_or_ge k 41
        ·(clear*-F P Q V S B K N O H A G;lia)
        ·(clear*-F P Q n V B K N O H E;lia)
      ·obtain b|b:=b
       ·(clear*-F P Q j s B K C L b E M U;lia)
       ·obtain V|V:=lt_or_ge ((r-e)/2) 23
        ·(clear*-j V d W C L b E t;lia)
        ·(clear*-F Q V B K d l N O A E G;lia)
 ·(clear*-F B K O C H L f o E T M U;lia)
theorem VUz (height:h=16):ur2.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPJ base cur height
 ·exact uDPK base cur height
 ·exact uDPL base cur height
 ·exact uDPM base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row5_72345
section ProofsTEdgeCost4x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDM4 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=16):0<=uyM.value i v k r e g c x D:=by
 obtain ⟨H,o,V,p,M,f,m,d,q,C,K,N,L⟩:=j
 obtain ⟨E,W,b,A,s,t,O,B,F,P⟩:=l
 have Q:0<=h-16/\0<=16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+2*x by
  simp only[EdgeRate70.value,uyM,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*0+5*c+2*x):=by clear*-hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·(clear*-S L M f;lia)
 ·obtain F|F|F:=F
  ·obtain b|b:=b
   ·(clear*-G K N E b V F Q M m d C;lia)
   ·(clear*-G H K N E b V F Q M d C;lia)
  ·obtain B|B|B|B:=B
   ·(clear*-G S H K L E W V B F Q M C;lia)
   ·(clear*-B F Q;lia)
   ·obtain T|T:=lt_or_ge k 49
    ·obtain A|A:=A
     ·obtain O|O|O|O:=O
      ·(clear*-G H K N E W A O B M C;lia)
      ·(clear*-G S H K N L E W A O B C;lia)
      ·(clear*-G H K N E W A O B M C;lia)
      ·(clear*-G S H K N L E A O B C;lia)
     ·(clear*-T A B Q;lia)
    ·obtain A|A:=A
     ·(clear*-G S T H K N L E A Q M C;lia)
     ·obtain U|U:=lt_or_ge ((r-e)/2) 1
      ·(clear*-U L A M;lia)
      ·(clear*-G U H K N L E A V B C;lia)
   ·(clear*-G S H N L E W V B F Q M C;lia)
  ·obtain P|P|P:=P
   ·obtain T|T:=lt_or_ge k 1
    ·(clear*-G S T H K L E F P f d C;lia)
    ·obtain A|A:=A
     ·(clear*-G S T H K L E A P M C;lia)
     ·obtain U|U:=lt_or_ge ((r-e)/2) 1
      ·(clear*-U L A M;lia)
      ·(clear*-G U H K L E A V F P C;lia)
   ·(clear*-F P Q;lia)
   ·(clear*-F P Q;lia)
private theorem uDM5 (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=16):0<=uyM.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[EdgeRate70.value,uyM,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=by clear*-hn;omega
 (clear*-P C H K L M E N O F G;lia)
private theorem uDM6 (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase270 i v k r e w g a c x D h)
 (j:h=16):0<=uyM.value i v k r e g c x D:=by
 obtain ⟨C,l,M,m,f,P,n,E,W,S,F,o,V⟩:=b
 obtain ⟨T,G,p,Q,B,q,s,t,u,y,z,H,N,O,Ua,Ub,Uc,A⟩:=d
 have K:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[EdgeRate70.value,uyM,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=by clear*-hn;omega
 obtain O|O:=O
 ·obtain A|A|A|A:=A
  ·obtain B|B|B:=B
   ·(clear*-L C F G Q B M H N K P E;lia)
   ·(clear*-B A K;lia)
   ·(clear*-L C F G B M H N A K P E;lia)
  ·obtain U|U:=lt_or_ge ((r-e)/2) 0
   ·(clear*-U V f P;lia)
   ·obtain B|B|B:=B
    ·(clear*-L U C F V G Q B M H N K E;lia)
    ·(clear*-L U C F V G Q B H A P E;lia)
    ·(clear*-L C F G B M H N A K P E;lia)
  ·(clear*-L C F T G M H O A K E W S;lia)
  ·(clear*-L C F T G M H O A K E S;lia)
 ·obtain A|A|A|A:=A
  ·(clear*-L C F G Q M H N O A K E;lia)
  ·(clear*-L C F G Q M H N O A K E;lia)
  ·(clear*-L C F T G M H N A K E W S;lia)
  ·(clear*-L C F T G M H N A K E S;lia)
private theorem uDM7 (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase370 i v k r e w g a c x D h)
 (o:h=16):0<=uyM.value i v k r e g c x D:=by
 obtain ⟨E,m,n,T,p,q,s,F,M,O,B,K,f⟩:=j
 obtain ⟨U,P,Q,S,t,A,u,y,z,Ua,G,L,V,b,N⟩:=l
 have H:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x by
  simp only[EdgeRate70.value,uyM,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have C:0<=-1-(2*k+13*r-15*e-9*g+18*i-19*v+6*D+18*e+5*c+2*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-C E B K S A L V b H T F M;lia)
 ·(clear*-C E B U A L V b H T F M O;lia)
 ·obtain N|N:=N
  ·obtain W|W:=lt_or_ge r 45
   ·(clear*-C W m B K U A L H T F M O;lia)
   ·obtain G|G|G|G:=G
    ·(clear*-C E B K P S A G L N H F M;lia)
    ·(clear*-C W E B U P A G L V F M O;lia)
    ·(clear*-C E B K U P G L N H F M O;lia)
    ·obtain Q|Q:=Q
     ·(clear*-C E B K P Q S A L N H F M;lia)
     ·obtain d|d:=lt_or_ge ((r-e)/2) 23
      ·(clear*-C W d E B K f Q S G N H F;lia)
      ·(clear*-C d E B K f P Q S G H T F;lia)
  ·(clear*-C E B K U P A n L N H F O;lia)
 ·(clear*-C E B K S A L V b H T M O;lia)
theorem uB9U (height:h=16):uyM.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDM4 base cur height
 ·exact uDM5 base cur height
 ·exact uDM6 base cur height
 ·exact uDM7 base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def ur1:EdgeRate70:=⟨798,5101,-5899,-3591,6665,-7143,2394,11000,1796,399⟩
private theorem uDPF (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=16):0<=ur1.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,f,m,d,q,C,O,N,L⟩:=j
 obtain ⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have T:0<=h-16/\0<=16-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*0+1796*c+399*x by
  simp only[EdgeRate70.value,ur1,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*0+1796*c+399*x):=by clear*-hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·(clear*-P L M f;lia)
 ·obtain G|G|G:=G
  ·obtain b|b:=b
   ·(clear*-H O N E b W G T M m d C;lia)
   ·(clear*-H K O N E b W G T M d C;lia)
  ·obtain B|B|B|B:=B
   ·(clear*-H P K O L E V W B G T M C;lia)
   ·(clear*-B G T;lia)
   ·obtain Q|Q:=lt_or_ge k 49
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·(clear*-H K O N E V A F B M C;lia)
      ·(clear*-H P K O N L E V A F B C;lia)
      ·(clear*-H K O N E V A F B M C;lia)
      ·(clear*-H P K O N L E A F B C;lia)
     ·(clear*-Q A B T;lia)
    ·obtain A|A:=A
     ·(clear*-H P Q K O N L E A T M C;lia)
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·(clear*-S L A M;lia)
      ·(clear*-H S K O N L E A W B C;lia)
   ·obtain Q|Q:=lt_or_ge k 17
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·(clear*-H K N E V A F B G M C;lia)
      ·(clear*-H P K N L E V A F B G C;lia)
      ·(clear*-H K N E V A F B G M C;lia)
      ·(clear*-H P K N L E A F B G C;lia)
     ·(clear*-Q A G T;lia)
    ·obtain A|A:=A
     ·(clear*-H P Q K N L E A B T M C;lia)
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·(clear*-S L A M;lia)
      ·(clear*-H S K N L E A W B G C;lia)
  ·obtain U|U|U:=U
   ·obtain Q|Q:=lt_or_ge k 1
    ·(clear*-H P Q K O L E G U f d C;lia)
    ·obtain A|A:=A
     ·(clear*-H P Q K O L E A U M C;lia)
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·(clear*-S L A M;lia)
      ·(clear*-H S K O L E A W G U C;lia)
   ·(clear*-G U T;lia)
   ·(clear*-G U T;lia)
private theorem uDPG (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=16):0<=ur1.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[EdgeRate70.value,ur1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=by clear*-hn;omega
 (clear*-P C H K L M E N O F G;lia)
private theorem uDPH (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase270 i v k r e w g a c x D h)
 (n:h=16):0<=ur1.value i v k r e g c x D:=by
 obtain ⟨K,m,Q,b,d,T,o,B,f,U,C,p,q⟩:=j
 obtain ⟨V,L,N,O,E,s,t,u,y,z,Ua,F,S,P,M,Ub,Uc,A⟩:=l
 have G:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[EdgeRate70.value,ur1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=by clear*-hn;omega
 obtain W|W:=lt_or_ge w 18
 ·obtain P|P:=P
  ·obtain A|A|A|A:=A
   ·obtain E|E|E:=E
    ·obtain M|M:=M
     ·(clear*-H K C L O E F S M G T B;lia)
     ·(clear*-H K C L O E Q F P M G B;lia)
    ·(clear*-E A G;lia)
    ·(clear*-H K C L E F S A G d T B;lia)
   ·obtain N|N:=N
    ·obtain E|E|E:=E
     ·obtain M|M:=M
      ·(clear*-H K C L O E F S M G T B;lia)
      ·(clear*-H K C L O E Q F P M G B;lia)
     ·(clear*-N E G;lia)
     ·(clear*-H K C L N E Q F S G T B;lia)
    ·obtain M|M:=M
     ·(clear*-H K C L N O F M A T B;lia)
     ·(clear*-H K C L N O Q F M A B;lia)
   ·(clear*-H K C V L F P b A G B f U;lia)
   ·(clear*-H K C V L Q F P A G B U;lia)
  ·obtain A|A|A|A:=A
   ·(clear*-H K C L O Q F S P A G B;lia)
   ·obtain N|N:=N
    ·(clear*-H K C L N O Q F S P G B;lia)
    ·(clear*-H K C L N O F P A G d B;lia)
   ·(clear*-H W K C V L F S A G B f U;lia)
   ·(clear*-H K C V L Q F S A G B U;lia)
 ·(clear*-H W m C O Q F S b G B U;lia)
private theorem uDPI (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase370 i v k r e w g a c x D h)
 (p:h=16):0<=ur1.value i v k r e g c x D:=by
 obtain ⟨G,l,o,M,q,s,t,H,K,O,C,N,b⟩:=m
 obtain ⟨Q,P,U,S,u,B,y,z,Ua,Ub,A,E,f,j,V⟩:=n
 have L:0<=h-16/\0<=16-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x by
  simp only[EdgeRate70.value,ur1,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(798*k+5101*r-5899*e-3591*g+6665*i-7143*v+2394*D+11000*e+1796*c+399*x):=by clear*-hn;omega
 obtain B|B|B|B:=B
 ·(clear*-F G C N S B E f j L M H K;lia)
 ·(clear*-F G C Q B E f j L M H K O;lia)
 ·obtain T|T:=lt_or_ge r 45
  ·(clear*-T l Q B o E L H K;lia)
  ·obtain W|W:=lt_or_ge ((r-e)/2) 23
   ·obtain A|A|A|A:=A
    ·(clear*-F G C N P S B A E L M H K;lia)
    ·(clear*-F T G C Q P B A E M H K O;lia)
    ·(clear*-F G C N Q P A E L M H K O;lia)
    ·obtain d|d:=lt_or_ge k 42
     ·(clear*-F T W d l C N b S A E L H K;lia)
     ·obtain V|V:=V
      ·(clear*-F T W d G C N b B E V L K O;lia)
      ·(clear*-F W d G C N b Q B E V L H O;lia)
   ·obtain A|A|A|A:=A
    ·(clear*-F G C N P S B A E L M H K;lia)
    ·(clear*-F T G C Q P B A E M H K O;lia)
    ·(clear*-F G C N Q P A E L M H K O;lia)
    ·obtain U|U:=U
     ·(clear*-F G C N P U S B E L M H K;lia)
     ·(clear*-F W G C N b P U S A L M H;lia)
 ·(clear*-F G C N S B E f j L M K O;lia)
theorem VO2 (height:h=16):ur1.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPF base cur height
 ·exact uDPG base cur height
 ·exact uDPH base cur height
 ·exact uDPI base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost4x70
end
section
section
section ProofsEdge73row15_93
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyA:EdgeRate70:=⟨0,176,-175,-105,213,-213,70,0,53,12⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8O (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:256<=h) (V:0<=fund) (Q:8*k-4*w-34-31*i<=fund):0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨H,o,K,p,E,O,n,j,q,F,L,S,T⟩:=l
 obtain ⟨C,W,P,M,s,t,u,B,y,A⟩:=m
 have N:0<=h-256:=by clear*-f;omega
 have hg:¬0<g:=by clear*-C f;omega
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear*-hn;omega
 obtain U|U:=lt_or_ge D 0
 ·obtain A|A|A:=A
  ·linarith only[U,A]
  ·obtain P|P:=P
   ·(clear*-G V L S C P K A N E n j F;lia)
   ·(clear*-G Q H L S C P K A N E j F;lia)
  ·obtain B|B|B|B:=B
   ·(clear*-G Q H L C W K B A N E O F;lia)
   ·(clear*-B A N;lia)
   ·(clear*-G Q H L S C W K B N E O F;lia)
   ·(clear*-G Q H S C W K B A N E O F;lia)
 ·obtain b|b:=lt_or_ge ((r-e)/2) 0
  ·(clear*-b T E O;lia)
  ·obtain M|M:=M
   ·(clear*-G U b V H L T C M O F;lia)
   ·obtain d|d:=lt_or_ge ((r-e)/2) 1
    ·(clear*-d T M E;lia)
    ·(clear*-G U d V H L T C M K F;lia)
private theorem uB8P (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:256<=h) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund):0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨G,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-256:=by clear*-A;omega
 have hg:0<g:=by clear*-B A;omega
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear*-hn;omega
 (clear*-S F G N O B H P Q K L M;lia)
private theorem uB8Q (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase270 i v k r e w g a c x D h)
 (b:256<=h) (d:0<=fund) (K:8*k-4*w-34-31*i<=fund):0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨C,o,U,p,E,S,q,L,m,f,F,s,M⟩:=j
 obtain ⟨V,O,t,T,A,u,y,z,Ua,Ub,Uc,n,N,Ud,P,Ue,Uf,B⟩:=l
 have H:0<=h-256:=by clear*-b;omega
 have hg:0<g:=by clear*-V b;omega
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear*-hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·(clear*-Q M E S;lia)
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·(clear*-G K Q C F M O T A N H E L;lia)
   ·(clear*-A B H;lia)
   ·(clear*-G K C F O A N B H E S L;lia)
  ·obtain A|A|A:=A
   ·(clear*-G K Q C F M O T A N H E L;lia)
   ·obtain P|P:=P
    ·(clear*-G Q d C F M T A P B S;lia)
    ·obtain W|W:=lt_or_ge ((r-e)/2) 1
     ·(clear*-W M P E;lia)
     ·(clear*-G W d C F M O T A U B;lia)
   ·(clear*-G K C F O A N B H E S L;lia)
  ·(clear*-G K C F V U n N B H E L m f;lia)
  ·(clear*-G K C F V U N B H E L f;lia)
private theorem uB8R (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase370 i v k r e w g a c x D h)
 (T:256<=h) (d:0<=fund) (B:8*k-4*w-34-31*i<=fund):0<=uyA.value i v k r e g c x D+3*fund:=by
 obtain ⟨C,f,b,j,E,l,m,M,F,N,G,O,n⟩:=V
 obtain ⟨P,o,p,U,q,A,s,t,u,y,z,H,Q,S,Ua⟩:=W
 have K:0<=h-256:=by clear*-T;omega
 have hg:0<g:=by clear*-P T;omega
 suffices answer:0<=176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund by
  simp only[EdgeRate70.value,uyA,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(176*r-175*e-105*g+213*i-213*v+70*D+53*c+12*x+3*fund):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-L B C G O U A H Q S K E M F;lia)
 ·(clear*-L B C G P A H Q S K E M F N;lia)
 ·(clear*-L B C G O P A b H K E M F N;lia)
 ·(clear*-L B C G O U A H Q S K E F N;lia)
theorem uB8N (height:256<=h):uyA.Good72 3 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8O base cur height pos floor
 ·exact uB8P base cur height pos floor
 ·exact uB8Q base cur height pos floor
 ·exact uB8R base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row15_93
section ProofsEdge73row12_94
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux9:EdgeRate70:=⟨0,45,-45,-27,55,-55,18,55,14,3⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB8J (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=128) (W:0<=fund) (Q:8*k-4*w-34-31*i<=fund):0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨K,o,M,p,L,b,n,j,q,G,N,T,P⟩:=l
 obtain ⟨F,U,d,O,s,t,u,B,A,C⟩:=m
 have E:0<=h-128/\0<=128-h:=by clear*-f;omega
 have hg:¬0<g:=by clear*-F f;omega
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*0+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*0+14*c+3*x+1*fund):=by clear*-hn;omega
 obtain V|V:=lt_or_ge ((r-e)/2) 0
 ·(clear*-V P L b;lia)
 ·obtain d|d:=d
  ·obtain A|A|A:=A
   ·(clear*-H W N T F d M A E L n j G;lia)
   ·obtain B|B|B|B:=B
    ·(clear*-H Q K N F U M B A E L b G;lia)
    ·(clear*-B A E;lia)
    ·(clear*-H Q K N T F U M B E L b G;lia)
    ·(clear*-H Q V K T P F U M B A E L G;lia)
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·(clear*-H V W K N P F O C G;lia)
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·(clear*-S P O L;lia)
      ·(clear*-H S W K N P F M C G;lia)
    ·(clear*-A C E;lia)
    ·(clear*-A C E;lia)
  ·obtain A|A|A:=A
   ·(clear*-H Q K N T F d M A E L j G;lia)
   ·obtain B|B|B|B:=B
    ·(clear*-H Q K N F U M B A E L b G;lia)
    ·(clear*-B A E;lia)
    ·(clear*-H Q K N T F U M B E L b G;lia)
    ·(clear*-H Q V K T P F U M B A E L G;lia)
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·(clear*-H V W K N P F O C G;lia)
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·(clear*-S P O L;lia)
      ·(clear*-H S W K N P F M C G;lia)
    ·(clear*-A C E;lia)
    ·(clear*-A C E;lia)
private theorem uB8K (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=128) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund):0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨G,U,H,V,W,b,d,K,f,L,M,N,j⟩:=C
 obtain ⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-128/\0<=128-h:=by clear*-A;omega
 have hg:0<g:=by clear*-B A;omega
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=by clear*-hn;omega
 (clear*-S F G M N B O H P Q K L;lia)
private theorem uB8L (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (W:h=128) (P:0<=fund) (M:8*k-4*w-34-31*i<=fund):0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨K,n,L,o,j,N,p,O,l,T,C,q,b⟩:=d
 obtain ⟨U,E,s,Q,A,t,u,y,z,Ua,Ub,m,H,Uc,Ud,Ue,Uf,B⟩:=f
 have F:0<=h-128/\0<=128-h:=by clear*-W;omega
 have hg:0<g:=by clear*-U W;omega
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=by clear*-hn;omega
 obtain S|S:=lt_or_ge r 173
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·(clear*-G M K C E Q A L H F N O;lia)
   ·(clear*-A B F;lia)
   ·(clear*-G M K C E A L H B F N O;lia)
  ·obtain V|V:=lt_or_ge ((r-e)/2) 0
   ·(clear*-V b j N;lia)
   ·obtain A|A|A:=A
    ·(clear*-G M K C E Q A L H F N O;lia)
    ·(clear*-G V P K C b E Q A B;lia)
    ·(clear*-G M K C E A L H B F N O;lia)
  ·(clear*-G M S P C U E m H B F O l T;lia)
  ·(clear*-G S P C U E L H B F T;lia)
 ·(clear*-G S P K C E Q L H F T;lia)
private theorem uB8M (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (U:h=128) (G:0<=fund) (O:8*k-4*w-34-31*i<=fund):0<=ux9.value i v k r e g c x D+1*fund:=by
 obtain ⟨V,l,W,P,m,n,o,H,K,L,B,M,p⟩:=f
 obtain ⟨N,b,q,d,s,A,t,u,y,z,Ua,C,Q,S,E⟩:=j
 have T:0<=h-128/\0<=128-h:=by clear*-U;omega
 have hg:0<g:=by clear*-N U;omega
 suffices answer:0<=45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund by
  simp only[EdgeRate70.value,ux9,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(45*r-45*e-27*g+55*i-55*v+18*D+55*e+14*c+3*x+1*fund):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-F O G B M d A C Q S T P H K;lia)
 ·(clear*-F O G B N A C Q S T P H K L;lia)
 ·obtain E|E:=E
  ·(clear*-F G V B M N b A C E H K L;lia)
  ·(clear*-F G V B M N b A W C E H L;lia)
 ·(clear*-F O B M d A W C Q S T P K L;lia)
theorem uB8I (height:h=128):ux9.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB8J base cur height pos floor
 ·exact uB8K base cur height pos floor
 ·exact uB8L base cur height pos floor
 ·exact uB8M base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdge73row12_94
end
section
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def ux7:EdgeRate70:=⟨20,67,-87,-53,103,-103,36,51,26,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB75 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase070 i v k r e w g a c x D h)
 (l:h=4) (q:0<=fund) (s:8*k-4*w-34-31*i<=fund):0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨H,t,P,u,K,m,p,b,y,F,M,N,O⟩:=n
 obtain ⟨E,d,W,A,V,z,Q,B,C,S⟩:=o
 have L:0<=h-4/\0<=4-h:=by clear*-l;omega
 have hg:¬0<g:=by clear*-E l;omega
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*0+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*0+26*c+4*x):=by clear*-hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·(clear*-T O K m;lia)
 ·obtain C|C|C:=C
  ·obtain W|W:=W
   ·(clear*-G M N E W P C L K p b F;lia)
   ·obtain V|V|V:=V
    ·(clear*-G H M N E W V C L K b F;lia)
    ·(clear*-G H M N E W V C L K b F;lia)
    ·(clear*-G H M N E V P C L K b F;lia)
  ·obtain U|U:=lt_or_ge k 9
   ·obtain B|B|B|B:=B
    ·obtain A|A:=A
     ·(clear*-G T H M O E d A B C L K F;lia)
     ·(clear*-G H M E A P B C L K F;lia)
    ·(clear*-B C L;lia)
    ·(clear*-G T U M N O E d P B L K F;lia)
    ·obtain A|A:=A
     ·obtain Q|Q|Q|Q:=Q
      ·(clear*-G H N E d A Q B C K F;lia)
      ·(clear*-G T H N O E d A Q B C F;lia)
      ·(clear*-G H N E d A Q B C K F;lia)
      ·(clear*-G T H N O E A Q B C F;lia)
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·(clear*-f O A K;lia)
      ·(clear*-G f H N O E A P B C F;lia)
   ·obtain A|A:=A
    ·(clear*-G T U H M N O E A L K F;lia)
    ·obtain B|B|B|B:=B
     ·(clear*-G U H M E A P B K F;lia)
     ·(clear*-B C L;lia)
     ·(clear*-G H M N E A P B L K F;lia)
     ·(clear*-G U H N E A P B L K F;lia)
  ·obtain S|S|S:=S
   ·obtain U|U:=lt_or_ge k 1
    ·(clear*-G T U H M O E C S m b F;lia)
    ·obtain A|A:=A
     ·(clear*-G T U H M O E A S K F;lia)
     ·obtain j|j:=lt_or_ge ((r-e)/2) 1
      ·(clear*-j O A K;lia)
      ·(clear*-G j H M O E A P C S F;lia)
   ·(clear*-C S L;lia)
   ·(clear*-C S L;lia)
private theorem uB76 (N:EdgeCore70 i v k r e w g a c x D h) (O:EdgeCase170 i v k r e w g a c x D h)
 (C:h=4) (V:0<=fund) (W:8*k-4*w-34-31*i<=fund):0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨E,b,P,d,F,f,Q,S,j,G,H,K,l⟩:=N
 obtain ⟨B,T,m,n,o,p,q,s,t,u,y,U,A,z,Ua,Ub⟩:=O
 have L:0<=h-4/\0<=4-h:=by clear*-C;omega
 have hg:0<g:=by clear*-B C;omega
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have M:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear*-hn;omega
 obtain A|A:=A
 ·(clear*-M E H K B T U A L F S G;lia)
 ·(clear*-M E H K B P A L F Q G;lia)
private theorem uB77 (u:EdgeCore70 i v k r e w g a c x D h) (y:EdgeCase270 i v k r e w g a c x D h)
 (s:h=4) (z:0<=fund) (Ua:8*k-4*w-34-31*i<=fund):0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨G,t,N,Ub,M,o,Uc,K,n,b,E,Ud,L⟩:=u
 obtain ⟨U,V,d,P,A,Ue,Uf,Ug,Uh,Ui,Uj,H,O,S,W,Uk,f,B⟩:=y
 have C:0<=h-4/\0<=4-h:=by clear*-s;omega
 have hg:0<g:=by clear*-U s;omega
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear*-hn;omega
 obtain m|m:=lt_or_ge ((r-e)/2) 0
 ·(clear*-m L M o;lia)
 ·obtain S|S:=S
  ·obtain B|B|B|B:=B
   ·obtain A|A|A:=A
    ·obtain W|W:=W
     ·(clear*-F m G E L P A H O W C o K;lia)
     ·(clear*-F G E P A N H S W C M K;lia)
    ·(clear*-A B C;lia)
    ·(clear*-F m G E L V A H O B C M K;lia)
   ·obtain W|W:=W
    ·obtain A|A|A:=A
     ·(clear*-F m G E L P A H O W C o K;lia)
     ·(clear*-F m G E L P A H W B C o K;lia)
     ·(clear*-F m G E L A H O W B C o K;lia)
    ·obtain A|A|A:=A
     ·(clear*-F G E P A N H S W C M K;lia)
     ·(clear*-F G E P A N H W B C M K;lia)
     ·(clear*-F G E A N H S W B C M K;lia)
   ·(clear*-F G E U N H S B C M K n b;lia)
   ·(clear*-F G E U N H S B C M K b;lia)
  ·obtain Q|Q:=lt_or_ge ((r-e)/2) 2
   ·obtain B|B|B|B:=B
    ·obtain A|A|A:=A
     ·(clear*-F Q E L P A N H O S C M K;lia)
     ·(clear*-A B C;lia)
     ·(clear*-F G E A N H O S B C M K;lia)
    ·obtain A|A|A:=A
     ·(clear*-F Q E L P A N H O S C M K;lia)
     ·(clear*-F G E V P A H S B C M K;lia)
     ·(clear*-F G E A N H O S B C M K;lia)
    ·(clear*-F Q E L U N H O B C M K n b;lia)
    ·(clear*-Q t L U N B C M;lia)
   ·obtain p|p:=lt_or_ge w 6
    ·obtain f|f:=f
     ·obtain A|A|A:=A
      ·(clear*-F Q G E L V P A N H O C K;lia)
      ·(clear*-A f C;lia)
      ·(clear*-F Q G E L V A N H O f C K;lia)
     ·obtain j|j:=lt_or_ge k 5
      ·obtain T|T:=lt_or_ge v 1
       ·obtain B|B|B|B:=B
        ·(clear*-F Q T G E L P H O S B C K;lia)
        ·obtain d|d:=d
         ·(clear*-F Q T G E L d P H O S C K;lia)
         ·(clear*-F Q T G E L d P H S B C K;lia)
        ·(clear*-F T G E U H f B C M K n b;lia)
        ·(clear*-F p T G E U H O B C M b;lia)
       ·obtain l|l:=lt_or_ge c 8
        ·obtain q|q:=lt_or_ge ((r-e)/2) 4
         ·obtain B|B|B|B:=B
          ·(clear*-l P B C;lia)
          ·(clear*-F Q l G E L V P N H B C K;lia)
          ·(clear*-F j G E U H f B C M K n b;lia)
          ·(clear*-q T L U N B C M;lia)
         ·(clear*-q j T L V N H K;lia)
        ·obtain A|A|A:=A
         ·(clear*-F Q G E L V P A H O C M K;lia)
         ·(clear*-F Q l G E L V A N H O C K;lia)
         ·(clear*-F Q G E L U V A N H O C K;lia)
      ·obtain T|T:=lt_or_ge v 1
       ·obtain B|B|B|B:=B
        ·(clear*-F Q j T G E L P O B C M;lia)
        ·(clear*-F Q j T G E L P O S B C;lia)
        ·(clear*-F T G E U H f B C M K n b;lia)
        ·(clear*-F j T G E U O B C M b;lia)
       ·obtain l|l:=lt_or_ge ((r-e)/2) 4
        ·obtain B|B|B|B:=B
         ·obtain A|A|A:=A
          ·(clear*-F Q j G E L P A N O C M;lia)
          ·(clear*-A B C;lia)
          ·(clear*-F Q G E L V A N H O B C K;lia)
         ·obtain A|A|A:=A
          ·(clear*-F Q j G E L P A N O C M;lia)
          ·(clear*-F Q j G E L V P A N B C;lia)
          ·(clear*-F Q G E L V A N H O B C K;lia)
         ·(clear*-F l G E L U H f B C M K n b;lia)
         ·(clear*-T l L U N B C M;lia)
        ·obtain d|d:=d
         ·(clear*-F l G E L V d P H O C M K;lia)
         ·(clear*-F j l G E L V d P N f C;lia)
    ·(clear*-F p t E P N H O C M K b;lia)
private theorem uB78 (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase370 i v k r e w g a c x D h)
 (l:h=4) (q:0<=fund) (s:8*k-4*w-34-31*i<=fund):0<=ux7.value i v k r e g c x D+0*fund:=by
 obtain ⟨N,m,U,t,H,u,y,K,L,S,E,M,j⟩:=n
 obtain ⟨O,p,V,T,z,B,Ua,Ub,Uc,Ud,A,F,b,f,d⟩:=o
 have C:0<=h-4/\0<=4-h:=by clear*-l;omega
 have hg:0<g:=by clear*-O l;omega
 suffices answer:0<=20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x by
  simp only[EdgeRate70.value,ux7,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(20*k+67*r-87*e-53*g+103*i-103*v+36*D+51*e+26*c+4*x):=by clear*-hn;omega
 obtain B|B|B|B:=B
 ·(clear*-G N E M T B F b f C H K L;lia)
 ·(clear*-G N E O B F b f C H K L S;lia)
 ·obtain P|P:=lt_or_ge r 12
  ·obtain W|W:=lt_or_ge i 1
   ·(clear*-P W m O B F C K L;lia)
   ·obtain A|A|A|A:=A
    ·(clear*-G P W E M T B A F C H K L;lia)
    ·(clear*-G W E O A F b f C H K L S;lia)
    ·(clear*-G P W E M O A F C H K L S;lia)
    ·obtain Q|Q:=lt_or_ge w 22
     ·(clear*-G W Q E M O U A F C H L S;lia)
     ·(clear*-P Q m B U C K;lia)
  ·obtain A|A|A|A:=A
   ·(clear*-G N E M T B U A F C H K L;lia)
   ·(clear*-G P N E O B A F b H K L S;lia)
   ·(clear*-G N E M O U A F C H K L S;lia)
   ·obtain V|V:=V
    ·(clear*-G N E M V T B U F C H K L;lia)
    ·obtain Q|Q:=lt_or_ge ((r-e)/2) 6
     ·(clear*-P Q j H;lia)
     ·obtain d|d:=d
      ·(clear*-G P Q N E M j V T A d C K;lia)
      ·(clear*-G Q N E M j p V T U A F d C;lia)
 ·(clear*-G N E M T B F b f C H L S;lia)
theorem uB74 (height:h=4):ux7.Good72 0 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB75 base cur height pos floor
 ·exact uB76 base cur height pos floor
 ·exact uB77 base cur height pos floor
 ·exact uB78 base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end
end
section
section ProofsTEdgeCost9x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDNO (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase070 i v k r e w g a c x D h)
 (m:h=32):0<=uyQ.value i v k r e g c x D:=by
 obtain ⟨M,n,Q,o,E,d,l,U,p,F,N,S,O⟩:=f
 obtain ⟨G,V,T,B,q,s,t,C,A,H⟩:=j
 have K:0<=h-32/\0<=32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,uyQ,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear*-hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·(clear*-P O E d;lia)
 ·obtain A|A|A:=A
  ·obtain T|T:=T
   ·(clear*-L N S G T Q A K E l U F;lia)
   ·(clear*-L M N S G T Q A K E U F;lia)
  ·obtain C|C|C|C:=C
   ·(clear*-L P M N O G V Q C A K E F;lia)
   ·(clear*-C A K;lia)
   ·obtain B|B:=B
    ·(clear*-L P M N S O G V B C K E F;lia)
    ·(clear*-L M N S G B Q C K E F;lia)
   ·(clear*-L P M S O G V Q C A K E F;lia)
  ·obtain H|H|H:=H
   ·obtain W|W:=lt_or_ge k 1
    ·(clear*-L P W M N O G A H d U F;lia)
    ·obtain B|B:=B
     ·(clear*-L P W M N O G B H E F;lia)
     ·obtain b|b:=lt_or_ge ((r-e)/2) 1
      ·(clear*-b O B E;lia)
      ·(clear*-L b M N O G B Q A H F;lia)
   ·(clear*-A H K;lia)
   ·(clear*-A H K;lia)
private theorem uDNP (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=32):0<=uyQ.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,uyQ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear*-hn;omega
 (clear*-P C K L M E N O F G H;lia)
private theorem uDNQ (y:EdgeCore70 i v k r e w g a c x D h) (z:EdgeCase270 i v k r e w g a c x D h)
 (Ub:h=32):0<=uyQ.value i v k r e g c x D:=by
 obtain ⟨G,n,S,Uc,C,W,Ud,H,Ua,d,A,Ue,K⟩:=y
 obtain ⟨f,b,U,L,E,Uf,Ug,Uh,Ui,Uj,Uk,F,T,N,M,Ul,Um,O⟩:=z
 have P:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,uyQ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have B:0<=-1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear*-hn;omega
 obtain V|V:=lt_or_ge ((r-e)/2) 0
 ·(clear*-V K C W;lia)
 ·obtain o|o:=lt_or_ge D 76
  ·(clear*-B o G A f b F T P C H d;lia)
  ·obtain j|j:=lt_or_ge w 34
   ·obtain l|l:=lt_or_ge ((r-e)/2) 26
    ·obtain m|m:=lt_or_ge D 77
     ·(clear*-B j l m A K f S F T P C d;lia)
     ·obtain O|O|O|O:=O
      ·obtain N|N:=N
       ·obtain E|E|E:=E
        ·obtain p|p:=lt_or_ge e 1
         ·(clear*-B p G A b L E F T W H;lia)
         ·obtain Q|Q:=lt_or_ge k 1
          ·(clear*-B V p Q n A K L E F N H;lia)
          ·obtain M|M:=M
           ·(clear*-B V Q G A K L E N M C;lia)
           ·obtain q|q:=lt_or_ge ((r-e)/2) 1
            ·(clear*-q K M C;lia)
            ·(clear*-B q G A K L E S F N C H;lia)
        ·(clear*-E O P;lia)
        ·(clear*-B G A E S F T O P C W H;lia)
       ·(clear*-B G A L S F T N O P C H;lia)
      ·obtain U|U:=U
       ·obtain N|N:=N
        ·obtain E|E|E:=E
         ·obtain Q|Q:=lt_or_ge e 1
          ·(clear*-B Q G A b L E F T W H;lia)
          ·obtain s|s:=lt_or_ge k 1
           ·(clear*-B V s Q n A K L E F N H;lia)
           ·obtain M|M:=M
            ·(clear*-B V s G A K L E N M C;lia)
            ·obtain t|t:=lt_or_ge ((r-e)/2) 1
             ·(clear*-t K M C;lia)
             ·(clear*-B t G A K L E S F N C H;lia)
         ·(clear*-U E P;lia)
         ·(clear*-B G A b U E F T P C W H;lia)
        ·(clear*-B G A U L S F T N P C H;lia)
       ·obtain u|u:=lt_or_ge k 1
        ·(clear*-B V u G A K U L F O W H;lia)
        ·obtain M|M:=M
         ·(clear*-B V u G A K U L M O C;lia)
         ·obtain Q|Q:=lt_or_ge ((r-e)/2) 1
          ·(clear*-Q K M C;lia)
          ·(clear*-B Q G A K U L S F O C H;lia)
      ·(clear*-B m G A f b F O P C H Ua d;lia)
      ·(clear*-B l m A K f b S F O C H d;lia)
    ·(clear*-B o j l G A K L S F T P C;lia)
   ·(clear*-B j n A L S F T P C H d;lia)
private theorem uDNR (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase370 i v k r e w g a c x D h)
 (f:h=32):0<=uyQ.value i v k r e g c x D:=by
 obtain ⟨H,b,d,j,B,l,m,K,L,O,C,M,n⟩:=V
 obtain ⟨P,o,p,Q,q,A,s,t,u,y,z,E,S,T,N⟩:=W
 have F:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x by
  simp only[EdgeRate70.value,uyQ,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(7*k+44*r-51*e-30*g+58*i-64*v+20*D+15*c+4*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-G H C M Q A E S T F B K L;lia)
 ·(clear*-G H C P A E S T F B K L O;lia)
 ·obtain N|N:=N
  ·obtain U|U:=lt_or_ge r 90
   ·(clear*-G U b C M P A E F B K L O;lia)
   ·(clear*-G U H C M Q A E N F B K L;lia)
  ·(clear*-G H C M P A d E N F B K O;lia)
 ·(clear*-G H C M Q A E S T F B L O;lia)
theorem uB9Y (height:h=32):uyQ.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDNO base cur height
 ·exact uDNP base cur height
 ·exact uDNQ base cur height
 ·exact uDNR base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxr:EdgeRate70:=⟨82,541,-623,-367,800,-754,245,0,183,41⟩
private theorem uDPh (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=32):0<=uxr.value i v k r e g c x D:=by
 obtain ⟨L,o,W,p,N,f,m,d,q,E,P,O,M⟩:=j
 obtain ⟨F,V,b,A,s,t,G,C,H,U⟩:=l
 have B:0<=h-32/\0<=32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,uxr,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear*-hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·(clear*-Q M N f;lia)
 ·obtain H|H|H:=H
  ·obtain b|b:=b
   ·(clear*-K P O F b W H B N m d E;lia)
   ·(clear*-K L P O F b W H B N d E;lia)
  ·obtain C|C|C|C:=C
   ·(clear*-K Q L P M F V W C H B N E;lia)
   ·(clear*-C H B;lia)
   ·obtain S|S:=lt_or_ge k 97
    ·obtain A|A:=A
     ·obtain G|G|G|G:=G
      ·(clear*-K L P O F V A G C B N E;lia)
      ·(clear*-K Q L P O M F V A G C B E;lia)
      ·(clear*-K L P O F V A G C B N E;lia)
      ·(clear*-K Q L P O M F A G C B E;lia)
     ·(clear*-S A C B;lia)
    ·obtain A|A:=A
     ·(clear*-K Q S L P O M F A B N E;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T M A N;lia)
      ·(clear*-K T L P O M F A W C B E;lia)
   ·obtain S|S:=lt_or_ge k 33
    ·obtain A|A:=A
     ·obtain G|G|G|G:=G
      ·(clear*-K L O F V A G C H B N E;lia)
      ·(clear*-K Q L O M F V A G C H B E;lia)
      ·(clear*-K L O F V A G C H B N E;lia)
      ·(clear*-K Q L O M F A G C H B E;lia)
     ·(clear*-S A H B;lia)
    ·obtain A|A:=A
     ·(clear*-K Q S L O M F A C B N E;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T M A N;lia)
      ·(clear*-K T L O M F A W C H B E;lia)
  ·obtain U|U|U:=U
   ·obtain S|S:=lt_or_ge k 1
    ·(clear*-K Q S L P M F H U f d E;lia)
    ·obtain A|A:=A
     ·(clear*-K Q S L P M F A U N E;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T M A N;lia)
      ·(clear*-K T L P M F A W H U E;lia)
   ·(clear*-H U B;lia)
   ·(clear*-H U B;lia)
private theorem uDPi (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=32):0<=uxr.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,uxr,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear*-hn;omega
 (clear*-P C K L M E N O F G H;lia)
private theorem uDPj (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase270 i v k r e w g a c x D h)
 (s:h=32):0<=uxr.value i v k r e g c x D:=by
 obtain ⟨H,f,S,t,C,j,u,N,p,l,E,y,Q⟩:=n
 obtain ⟨m,q,K,O,A,z,Ua,Ub,Uc,Ud,Ue,G,T,B,L,Uf,Ug,P⟩:=o
 have M:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,uxr,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear*-hn;omega
 obtain U|U:=lt_or_ge ((r-e)/2) 0
 ·(clear*-U Q C j;lia)
 ·obtain W|W:=lt_or_ge w 34
  ·obtain P|P|P|P:=P
   ·obtain B|B:=B
    ·obtain A|A|A:=A
     ·obtain b|b:=lt_or_ge w 1
      ·obtain L|L:=L
       ·(clear*-F U b H E Q O A G B L;lia)
       ·obtain V|V:=lt_or_ge ((r-e)/2) 1
        ·(clear*-V Q L C;lia)
        ·(clear*-F b V H E Q O A S G B;lia)
      ·(clear*-F U b f E Q O A G B C N;lia)
     ·(clear*-A P M;lia)
     ·(clear*-F H E A S G T P M C j N;lia)
    ·(clear*-F H E O S G T B P M C N;lia)
   ·obtain L|L:=L
    ·obtain K|K:=K
     ·obtain B|B:=B
      ·obtain A|A|A:=A
       ·obtain V|V:=lt_or_ge w 1
        ·(clear*-F U V H E Q O A G B L;lia)
        ·(clear*-F U V f E Q O A G B C N;lia)
       ·(clear*-K A M;lia)
       ·(clear*-F H E K A G T L M C j N;lia)
      ·(clear*-F H E K O G T B L M C N;lia)
     ·(clear*-F U H E Q K O G L P M C N;lia)
    ·obtain d|d:=lt_or_ge ((r-e)/2) 1
     ·(clear*-d Q L C;lia)
     ·obtain K|K:=K
      ·obtain B|B:=B
       ·obtain A|A|A:=A
        ·(clear*-F d H E Q O A S G B C N;lia)
        ·(clear*-K A M;lia)
        ·(clear*-F H E K A S G T L M C N;lia)
       ·(clear*-F H E q K O G T B M C N;lia)
      ·(clear*-F d H E Q K O S G P M C N;lia)
   ·(clear*-F W H E m S T P M C N p l;lia)
   ·(clear*-F W H E m S G T P M C l;lia)
  ·(clear*-F W f E O S G T M C N l;lia)
private theorem uDPk (V:EdgeCore70 i v k r e w g a c x D h) (W:EdgeCase370 i v k r e w g a c x D h)
 (f:h=32):0<=uxr.value i v k r e g c x D:=by
 obtain ⟨H,b,d,j,B,l,m,K,L,O,C,M,n⟩:=V
 obtain ⟨P,o,p,Q,q,A,s,t,u,y,z,E,S,T,N⟩:=W
 have F:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x by
  simp only[EdgeRate70.value,uxr,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(82*k+541*r-623*e-367*g+800*i-754*v+245*D+183*c+41*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-G H C M Q A E S T F B K L;lia)
 ·(clear*-G H C P A E S T F B K L O;lia)
 ·obtain N|N:=N
  ·obtain U|U:=lt_or_ge r 90
   ·(clear*-G U b C M P A E F B K L O;lia)
   ·(clear*-G U H C M Q A E N F B K L;lia)
  ·(clear*-G H C M P A d E N F B K O;lia)
 ·(clear*-G H C M Q A E S T F B L O;lia)
theorem uBUV (height:h=32):uxr.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPh base cur height
 ·exact uDPi base cur height
 ·exact uDPj base cur height
 ·exact uDPk base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost9x70
section ProofsTEdgeCost11x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMY (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=64):0<=uyF.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,f,m,d,q,C,O,N,L⟩:=j
 obtain ⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have T:0<=h-64/\0<=64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,uyF,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear*-hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·(clear*-P L M f;lia)
 ·obtain G|G|G:=G
  ·obtain b|b:=b
   ·(clear*-H O N E b W G T M m d C;lia)
   ·(clear*-H K O N E b W G T M d C;lia)
  ·obtain B|B|B|B:=B
   ·(clear*-H P K O L E V W B G T M C;lia)
   ·(clear*-B G T;lia)
   ·obtain Q|Q:=lt_or_ge k 193
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·(clear*-H K O N E V A F B M C;lia)
      ·(clear*-H P K O N L E V A F B C;lia)
      ·(clear*-H K O N E V A F B M C;lia)
      ·(clear*-H P K O N L E A F B C;lia)
     ·(clear*-Q A B T;lia)
    ·obtain A|A:=A
     ·(clear*-H P Q K O N L E A T M C;lia)
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·(clear*-S L A M;lia)
      ·(clear*-H S K O N L E A W B C;lia)
   ·obtain Q|Q:=lt_or_ge k 65
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·(clear*-H K N E V A F B G M C;lia)
      ·(clear*-H P K N L E V A F B G C;lia)
      ·(clear*-H K N E V A F B G M C;lia)
      ·(clear*-H P K N L E A F B G C;lia)
     ·(clear*-Q A G T;lia)
    ·obtain A|A:=A
     ·(clear*-H P Q K N L E A B T M C;lia)
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·(clear*-S L A M;lia)
      ·(clear*-H S K N L E A W B G C;lia)
  ·obtain U|U|U:=U
   ·obtain Q|Q:=lt_or_ge k 1
    ·(clear*-H P Q K O L E G U f d C;lia)
    ·obtain A|A:=A
     ·(clear*-H P Q K O L E A U M C;lia)
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·(clear*-S L A M;lia)
      ·(clear*-H S K O L E A W G U C;lia)
   ·(clear*-G U T;lia)
   ·(clear*-G U T;lia)
private theorem uDMZ (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=64):0<=uyF.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,uyF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear*-hn;omega
 (clear*-P C K L M E N O F G H;lia)
private theorem uDMa (m:EdgeCore70 i v k r e w g a c x D h) (n:EdgeCase270 i v k r e w g a c x D h)
 (p:h=64):0<=uyF.value i v k r e g c x D:=by
 obtain ⟨K,l,Q,q,B,U,s,L,o,V,C,t,N⟩:=m
 obtain ⟨j,W,u,O,A,y,z,Ua,Ub,Uc,Ud,E,M,Ue,P,Uf,Ug,F⟩:=n
 have H:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,uyF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear*-hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·(clear*-S N B U;lia)
 ·obtain b|b:=lt_or_ge w 67
  ·obtain d|d:=lt_or_ge D 155
   ·(clear*-G b d K C j W E M H B V;lia)
   ·obtain F|F|F|F:=F
    ·obtain A|A|A:=A
     ·(clear*-G S K C N O A Q E M H B L;lia)
     ·(clear*-A F H;lia)
     ·(clear*-G K C W A E M F H B U L;lia)
    ·obtain T|T:=lt_or_ge w 1
     ·obtain P|P:=P
      ·obtain A|A|A:=A
       ·(clear*-G S K C N O A E M P H B L;lia)
       ·(clear*-G S T K C N O A E P F;lia)
       ·(clear*-G K C A E M P F H B U L;lia)
      ·obtain f|f:=lt_or_ge ((r-e)/2) 1
       ·(clear*-f N P B;lia)
       ·obtain A|A|A:=A
        ·(clear*-G f K C N O A Q E M H B L;lia)
        ·(clear*-G T f K C N O A Q E F;lia)
        ·(clear*-G K C W A E M P F H B L;lia)
     ·obtain A|A|A:=A
      ·(clear*-G S T C N O A Q E M H B L;lia)
      ·(clear*-G S T l C N O A E F B L;lia)
      ·(clear*-G T C A Q E M F H B U L;lia)
    ·(clear*-G d K C j Q E F H B L o V;lia)
    ·(clear*-G b d K C j W E F H B V;lia)
  ·(clear*-G b l C O Q E M H B L V;lia)
private theorem uDMb (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase370 i v k r e w g a c x D h)
 (o:h=64):0<=uyF.value i v k r e g c x D:=by
 obtain ⟨L,b,P,p,E,q,s,F,G,d,H,M,f⟩:=j
 obtain ⟨S,m,t,N,u,A,y,z,Ua,Ub,Uc,B,T,n,O⟩:=l
 have C:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x by
  simp only[EdgeRate70.value,uyF,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(10*k+66*r-76*e-45*g+79*i-104*v+30*D+23*c+5*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-K L H M N A P B T C E F G;lia)
 ·(clear*-K L H S m A B T C E F G d;lia)
 ·obtain U|U:=lt_or_ge r 179
  ·(clear*-U b S A P B C F G;lia)
  ·obtain V|V:=lt_or_ge i 1
   ·obtain Q|Q:=lt_or_ge r 180
    ·(clear*-V Q b S A B C F G;lia)
    ·obtain O|O:=O
     ·(clear*-K Q L H M N A B O C E F G;lia)
     ·obtain W|W:=lt_or_ge ((r-e)/2) 90
      ·(clear*-Q W f E;lia)
      ·(clear*-K W L H M f N A P B O C E F;lia)
   ·(clear*-K U V H M N A P B C E F G;lia)
 ·(clear*-K L H M N A B T n C E G d;lia)
theorem uB9M (height:h=64):uyF.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMY base cur height
 ·exact uDMZ base cur height
 ·exact uDMa base cur height
 ·exact uDMb base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxi:EdgeRate70:=⟨102623,675697,-778316,-461795,1000000,-942298,307865,0,230898,51311⟩
private theorem uDOT (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=64):0<=uxi.value i v k r e g c x D:=by
 obtain ⟨L,o,W,p,N,f,m,d,q,E,P,O,M⟩:=j
 obtain ⟨F,U,b,A,s,t,G,C,H,V⟩:=l
 have B:0<=h-64/\0<=64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,uxi,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear*-hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·(clear*-Q M N f;lia)
 ·obtain H|H|H:=H
  ·obtain b|b:=b
   ·(clear*-K P O F b W H B N m d E;lia)
   ·(clear*-K L P O F b W H B N d E;lia)
  ·obtain C|C|C|C:=C
   ·(clear*-K Q L P M F U W C H B N E;lia)
   ·(clear*-C H B;lia)
   ·obtain S|S:=lt_or_ge k 193
    ·obtain A|A:=A
     ·obtain G|G|G|G:=G
      ·(clear*-K L P O F U A G C B N E;lia)
      ·(clear*-K Q L P O M F U A G C B E;lia)
      ·(clear*-K L P O F U A G C B N E;lia)
      ·(clear*-K Q L P O M F U A G C B E;lia)
     ·(clear*-S A C B;lia)
    ·obtain A|A:=A
     ·(clear*-K Q S L P O M F A B N E;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T M A N;lia)
      ·(clear*-K T L P O M F A W C B E;lia)
   ·obtain S|S:=lt_or_ge k 65
    ·obtain A|A:=A
     ·obtain G|G|G|G:=G
      ·(clear*-K L O F U A G C H B N E;lia)
      ·(clear*-K Q L O M F U A G C H B E;lia)
      ·(clear*-K L O F U A G C H B N E;lia)
      ·(clear*-K Q L O M F U A G C H B E;lia)
     ·(clear*-S A H B;lia)
    ·obtain A|A:=A
     ·(clear*-K Q S L O M F A C B N E;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T M A N;lia)
      ·(clear*-K T L O M F A W C H B E;lia)
  ·obtain V|V|V:=V
   ·obtain S|S:=lt_or_ge k 1
    ·(clear*-K Q S L P M F H V f d E;lia)
    ·obtain A|A:=A
     ·(clear*-K Q S L P M F A V N E;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T M A N;lia)
      ·(clear*-K T L P M F A W H V d E;lia)
   ·(clear*-H V B;lia)
   ·(clear*-H V B;lia)
private theorem uDOU (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=64):0<=uxi.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,uxi,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear*-hn;omega
 (clear*-P C K L M E N O F G H;lia)
private theorem uDOV (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase270 i v k r e w g a c x D h)
 (s:h=64):0<=uxi.value i v k r e g c x D:=by
 obtain ⟨K,f,N,t,H,b,u,L,n,V,E,y,S⟩:=p
 obtain ⟨W,j,d,P,A,z,Ua,Ub,Uc,Ud,Ue,G,T,M,Q,Uf,Ug,B⟩:=q
 have C:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,uxi,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear*-hn;omega
 obtain U|U:=lt_or_ge ((r-e)/2) 0
 ·(clear*-U S H b;lia)
 ·obtain l|l:=lt_or_ge w 67
  ·obtain M|M:=M
   ·obtain O|O:=lt_or_ge w 1
    ·obtain B|B|B|B:=B
     ·obtain A|A|A:=A
      ·obtain Q|Q:=Q
       ·(clear*-F U O K E S P A G M Q C L;lia)
       ·obtain o|o:=lt_or_ge ((r-e)/2) 1
        ·(clear*-o S Q H;lia)
        ·(clear*-F O o K E S j P A N G M C;lia)
      ·(clear*-A B C;lia)
      ·(clear*-F K E A N G T B C H b L;lia)
     ·obtain Q|Q:=Q
      ·obtain A|A|A:=A
       ·(clear*-F U O K E S P A G M Q C L;lia)
       ·(clear*-F U O K E S P A G Q B C L;lia)
       ·(clear*-F K E A G T Q B C H b L;lia)
      ·obtain m|m:=lt_or_ge ((r-e)/2) 1
       ·(clear*-m S Q H;lia)
       ·obtain A|A|A:=A
        ·(clear*-F O m K E S j P A N G M C;lia)
        ·(clear*-F O m K E S j P A N G B C;lia)
        ·(clear*-F K E A N G T Q B C H L;lia)
     ·clear*-O K E W N G M B C H n V F;omega
     ·(clear*-F O K E W N G M B C H V;lia)
    ·obtain B|B|B|B:=B
     ·obtain A|A|A:=A
      ·(clear*-F U O f E S P A G M C H L;lia)
      ·(clear*-A B C;lia)
      ·(clear*-F O E A N G T B C H b L;lia)
     ·obtain A|A|A:=A
      ·(clear*-F U O f E S P A G M C H L;lia)
      ·(clear*-F U O f E S P A G B C H L;lia)
      ·(clear*-F O K E A G T B C H b L;lia)
     ·(clear*-F K E W N G M B C H L n V;lia)
     ·(clear*-F K E W N G M B C H L V;lia)
   ·obtain B|B|B|B:=B
    ·(clear*-F K E P N G T M B C H L;lia)
    ·obtain d|d:=d
     ·(clear*-F K E d P N G T M C H L;lia)
     ·(clear*-F K E d P N G M B C H L;lia)
    ·(clear*-F l K E W N T B C H L n V;lia)
    ·(clear*-F l K E W j G T B C H V;lia)
  ·(clear*-F l f E P N G T C H L V;lia)
private theorem uDOW (n:EdgeCore70 i v k r e w g a c x D h) (o:EdgeCase370 i v k r e w g a c x D h)
 (q:h=64):0<=uxi.value i v k r e g c x D:=by
 obtain ⟨M,l,O,s,E,t,u,F,G,U,H,N,m⟩:=n
 obtain ⟨V,p,Q,P,y,A,z,Ua,Ub,Uc,K,B,W,b,S⟩:=o
 have C:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x by
  simp only[EdgeRate70.value,uxi,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(102623*k+675697*r-778316*e-461795*g+1000000*i-942298*v+307865*D+230898*c+51311*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-L M H N P A B W b C E F G;lia)
 ·(clear*-L M H V A B W b C E F G U;lia)
 ·obtain d|d:=lt_or_ge r 179
  ·(clear*-d l V A O B C F G;lia)
  ·obtain f|f:=lt_or_ge i 1
   ·obtain T|T:=lt_or_ge r 180
    ·(clear*-f T l V A B C F G;lia)
    ·obtain K|K|K|K:=K
     ·clear*-M H N P A O K B C E F G L;omega
     ·(clear*-L T M H O K B W E F G U;lia)
     ·(clear*-L M H N V O K B C E F G U;lia)
     ·obtain Q|Q:=Q
      ·clear*-M H N Q P A O B C E F G L;omega
      ·obtain S|S:=S
       ·(clear*-L T M H N Q P K S C E F;lia)
       ·obtain j|j:=lt_or_ge ((r-e)/2) 90
        ·(clear*-T j m E;lia)
        ·(clear*-L j M H N m p Q P O K B S C;lia)
   ·(clear*-L d f H N P A O B C E F G;lia)
 ·(clear*-L M H N P A B W b C E G U;lia)
theorem uBUM (height:h=64):uxi.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOT base cur height
 ·exact uDOU base cur height
 ·exact uDOV base cur height
 ·exact uDOW base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost11x70
section ProofsTEdgeCost10x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMU (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=64):0<=uyE.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,f,m,d,q,C,O,N,L⟩:=j
 obtain ⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have T:0<=h-64/\0<=64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*0+68*c+9*x by
  simp only[EdgeRate70.value,uyE,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*0+68*c+9*x):=by clear*-hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·(clear*-P L M f;lia)
 ·obtain G|G|G:=G
  ·obtain b|b:=b
   ·(clear*-H O N E b W G T M m d C;lia)
   ·(clear*-H K O N E b W G T M d C;lia)
  ·obtain B|B|B|B:=B
   ·(clear*-H P K O L E V W B G T M C;lia)
   ·(clear*-B G T;lia)
   ·obtain Q|Q:=lt_or_ge k 193
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·(clear*-H K O N E V A F B M C;lia)
      ·(clear*-H P K O N L E V A F B C;lia)
      ·(clear*-H K O N E V A F B M C;lia)
      ·(clear*-H P K O N L E A F B C;lia)
     ·(clear*-Q A B T;lia)
    ·obtain A|A:=A
     ·(clear*-H P Q K O N L E A T M C;lia)
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·(clear*-S L A M;lia)
      ·(clear*-H S K O N L E A W B C;lia)
   ·obtain Q|Q:=lt_or_ge k 65
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·(clear*-H K N E V A F B G M C;lia)
      ·(clear*-H P K N L E V A F B G C;lia)
      ·(clear*-H K N E V A F B G M C;lia)
      ·(clear*-H P K N L E A F B G C;lia)
     ·(clear*-Q A G T;lia)
    ·obtain A|A:=A
     ·(clear*-H P Q K N L E A B T M C;lia)
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·(clear*-S L A M;lia)
      ·(clear*-H S K N L E A W B G C;lia)
  ·obtain U|U|U:=U
   ·obtain Q|Q:=lt_or_ge k 1
    ·(clear*-H P Q K O L E G U f d C;lia)
    ·obtain A|A:=A
     ·(clear*-H P Q K O L E A U M C;lia)
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·(clear*-S L A M;lia)
      ·(clear*-H S K O L E A W G U C;lia)
   ·(clear*-G U T;lia)
   ·(clear*-G U T;lia)
private theorem uDMV (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=64):0<=uyE.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x by
  simp only[EdgeRate70.value,uyE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x):=by clear*-hn;omega
 (clear*-P C K L M E N O F G H;lia)
private theorem uDMW (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase270 i v k r e w g a c x D h)
 (j:h=64):0<=uyE.value i v k r e g c x D:=by
 obtain ⟨C,l,T,m,E,P,n,F,f,U,G,o,V⟩:=b
 obtain ⟨W,Q,A,M,p,q,s,t,u,y,z,H,N,Ua,K,Ub,Uc,B⟩:=d
 have O:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x by
  simp only[EdgeRate70.value,uyE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x):=by clear*-hn;omega
 obtain B|B|B|B:=B
 ·(clear*-L C G Q M H N B O E P F;lia)
 ·obtain S|S:=lt_or_ge ((r-e)/2) 0
  ·(clear*-S V E P;lia)
  ·obtain K|K:=K
   ·obtain A|A:=A
    ·(clear*-L C G A M H N K O E P F;lia)
    ·(clear*-L S C G V A M H K B P F;lia)
   ·obtain A|A:=A
    ·(clear*-L C G A M T H N K O E F;lia)
    ·(clear*-L C G A M T H K B E F;lia)
 ·(clear*-L C G W Q H N B O E F f U;lia)
 ·(clear*-L C G W Q H N B O E F U;lia)
private theorem uDMX (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (n:h=64):0<=uyE.value i v k r e g c x D:=by
 obtain ⟨K,b,P,l,L,o,p,F,B,M,G,N,d⟩:=f
 obtain ⟨Q,m,q,O,s,A,t,u,y,z,Ua,C,S,T,Ub⟩:=j
 have E:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x by
  simp only[EdgeRate70.value,uyE,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(18*k+118*r-136*e-81*g+155*i-175*v+54*D+133*e+68*c+9*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-H K G N O A C S T E L F B;lia)
 ·(clear*-H K G Q A C S T E L F B M;lia)
 ·obtain U|U:=lt_or_ge r 179
  ·(clear*-U b Q A P C E F B;lia)
  ·obtain V|V:=lt_or_ge i 1
   ·obtain W|W:=lt_or_ge ((r-e)/2) 90
    ·(clear*-V W b d Q A C E L F B;lia)
    ·(clear*-H W K G N d m O P C E F B M;lia)
   ·(clear*-H U V G N O P C E L F B M;lia)
 ·(clear*-H K G N O A C S T E l B M;lia)
theorem uB9L (height:h=64):uyE.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMU base cur height
 ·exact uDMV base cur height
 ·exact uDMW base cur height
 ·exact uDMX base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxg:EdgeRate70:=⟨10,65,-75,-44,96,-150,30,140,22,5⟩
private theorem uDOL (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase070 i v k r e w g a c x D h)
 (n:h=64):0<=uxg.value i v k r e g c x D:=by
 obtain ⟨K,o,V,p,M,l,m,d,q,E,O,N,L⟩:=f
 obtain ⟨F,W,b,A,s,t,G,B,C,U⟩:=j
 have T:0<=h-64/\0<=64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*0+22*c+5*x by
  simp only[EdgeRate70.value,uxg,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*0+22*c+5*x):=by clear*-hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·(clear*-Q L M l;lia)
 ·obtain C|C|C:=C
  ·obtain b|b:=b
   ·(clear*-H O N F b V C T M m d E;lia)
   ·(clear*-H K O N F b V C T M d E;lia)
  ·obtain B|B|B|B:=B
   ·(clear*-H Q K O L F W V B C T M E;lia)
   ·(clear*-B C T;lia)
   ·obtain P|P:=lt_or_ge k 193
    ·obtain A|A:=A
     ·obtain G|G|G|G:=G
      ·(clear*-H K O N F W A G B M E;lia)
      ·(clear*-H Q K O N L F W A G B E;lia)
      ·(clear*-H K O N F W A G B M E;lia)
      ·(clear*-H Q K O N L F A G B E;lia)
     ·(clear*-P A B T;lia)
    ·obtain A|A:=A
     ·(clear*-H Q P K O N L F A T M E;lia)
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·(clear*-S L A M;lia)
      ·(clear*-H S K O N L F A V B E;lia)
   ·obtain P|P:=lt_or_ge k 65
    ·obtain A|A:=A
     ·obtain G|G|G|G:=G
      ·(clear*-H K N F W A G B C M E;lia)
      ·(clear*-H Q K N L F W A G B C E;lia)
      ·(clear*-H K N F W A G B C M E;lia)
      ·(clear*-H Q K N L F A G B C E;lia)
     ·(clear*-P A C T;lia)
    ·obtain A|A:=A
     ·(clear*-H Q P K N L F A B T M E;lia)
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·(clear*-S L A M;lia)
      ·(clear*-H S K N L F A V B C E;lia)
  ·obtain U|U|U:=U
   ·obtain P|P:=lt_or_ge w 1
    ·obtain A|A:=A
     ·(clear*-H Q P K O L F A C U E;lia)
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·(clear*-S L A M;lia)
      ·(clear*-H P S K O L F V C U E;lia)
    ·(clear*-H Q P O L F V C U M d E;lia)
   ·(clear*-C U T;lia)
   ·(clear*-C U T;lia)
private theorem uDOM (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=64):0<=uxg.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x by
  simp only[EdgeRate70.value,uxg,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x):=by clear*-hn;omega
 (clear*-P C H K L M E N O F G;lia)
private theorem uDON (U:EdgeCore70 i v k r e w g a c x D h) (V:EdgeCase270 i v k r e w g a c x D h)
 (b:h=64):0<=uxg.value i v k r e g c x D:=by
 obtain ⟨E,d,N,f,Q,O,j,F,W,S,G,l,m⟩:=U
 obtain ⟨T,H,n,P,A,o,p,q,s,t,u,K,M,y,z,Ua,Ub,B⟩:=V
 have C:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x by
  simp only[EdgeRate70.value,uxg,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x):=by clear*-hn;omega
 obtain B|B|B|B:=B
 ·obtain A|A|A:=A
  ·(clear*-L E G H P A N K M C O F;lia)
  ·(clear*-A B C;lia)
  ·(clear*-L E G H A N K M B C O F;lia)
 ·obtain A|A|A:=A
  ·(clear*-L E G H P A K M C Q O F;lia)
  ·(clear*-L E G H P A N K B C O F;lia)
  ·(clear*-L E G H A N K M B C O F;lia)
 ·(clear*-L E G T H N K M B C F W S;lia)
 ·(clear*-L E G T H K M B C Q F S;lia)
private theorem uDOO (T:EdgeCore70 i v k r e w g a c x D h) (U:EdgeCase370 i v k r e w g a c x D h)
 (W:h=64):0<=uxg.value i v k r e g c x D:=by
 obtain ⟨B,b,V,L,d,f,j,M,C,N,E,O,l⟩:=T
 obtain ⟨Q,F,m,S,n,A,o,p,q,s,t,G,P,u,y⟩:=U
 have H:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x by
  simp only[EdgeRate70.value,uxg,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(10*k+65*r-75*e-44*g+96*i-150*v+30*D+140*e+22*c+5*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-K B E O F S A G P H L M C;lia)
 ·(clear*-K B E Q F A G P H L M C N;lia)
 ·(clear*-K B E O Q F A V G H M C N;lia)
 ·(clear*-K B E O F S A G P H L C N;lia)
theorem uBUK (height:h=64):uxg.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOL base cur height
 ·exact uDOM base cur height
 ·exact uDON base cur height
 ·exact uDOO base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxh:EdgeRate70:=⟨5162,33754,-38916,-23229,50000,-47115,15486,41953,11615,2581⟩
private theorem uDOP (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=64):0<=uxh.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,f,m,d,q,C,O,N,L⟩:=j
 obtain ⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have T:0<=h-64/\0<=64-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*0+11615*c+2581*x by
  simp only[EdgeRate70.value,uxh,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*0+11615*c+2581*x):=by clear*-hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·(clear*-P L M f;lia)
 ·obtain G|G|G:=G
  ·obtain b|b:=b
   ·(clear*-H O N E b W G T M m d C;lia)
   ·(clear*-H K O N E b W G T M d C;lia)
  ·obtain B|B|B|B:=B
   ·(clear*-H P K O L E V W B G T M C;lia)
   ·(clear*-B G T;lia)
   ·obtain Q|Q:=lt_or_ge k 193
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·(clear*-H K O N E V A F B M C;lia)
      ·(clear*-H P K O N L E V A F B C;lia)
      ·(clear*-H K O N E V A F B M C;lia)
      ·(clear*-H P K O N L E A F B C;lia)
     ·(clear*-Q A B T;lia)
    ·obtain A|A:=A
     ·(clear*-H P Q K O N L E A T M C;lia)
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·(clear*-S L A M;lia)
      ·(clear*-H S K O N L E A W B C;lia)
   ·obtain Q|Q:=lt_or_ge k 65
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·(clear*-H K N E V A F B G M C;lia)
      ·(clear*-H P K N L E V A F B G C;lia)
      ·(clear*-H K N E V A F B G M C;lia)
      ·(clear*-H P K N L E A F B G C;lia)
     ·(clear*-Q A G T;lia)
    ·obtain A|A:=A
     ·(clear*-H P Q K N L E A B T M C;lia)
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·(clear*-S L A M;lia)
      ·(clear*-H S K N L E A W B G C;lia)
  ·obtain U|U|U:=U
   ·obtain Q|Q:=lt_or_ge k 1
    ·(clear*-H P Q K O L E G U f d C;lia)
    ·obtain A|A:=A
     ·(clear*-H P Q K O L E A U M C;lia)
     ·obtain S|S:=lt_or_ge ((r-e)/2) 1
      ·(clear*-S L A M;lia)
      ·(clear*-H S K O L E A W G U C;lia)
   ·(clear*-G U T;lia)
   ·(clear*-G U T;lia)
private theorem uDOQ (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=64):0<=uxh.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x by
  simp only[EdgeRate70.value,uxh,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x):=by clear*-hn;omega
 (clear*-P C H K L M E N O F G;lia)
private theorem uDOR (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (m:h=64):0<=uxh.value i v k r e g c x D:=by
 obtain ⟨M,n,N,j,l,T,o,C,b,U,E,p,q⟩:=d
 obtain ⟨V,F,S,O,B,s,t,u,y,z,Ua,G,P,Q,H,Ub,Uc,A⟩:=f
 have K:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x by
  simp only[EdgeRate70.value,uxh,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x):=by clear*-hn;omega
 obtain W|W:=lt_or_ge r 102
 ·obtain Q|Q:=Q
  ·obtain A|A|A|A:=A
   ·obtain B|B|B:=B
    ·obtain H|H:=H
     ·(clear*-L M E F O B G P H K T C;lia)
     ·(clear*-L M E F O B N G Q H K C;lia)
    ·(clear*-B A K;lia)
    ·(clear*-L M E F B N G P A K T C;lia)
   ·obtain S|S:=S
    ·obtain B|B|B:=B
     ·obtain H|H:=H
      ·(clear*-L M E F O B G P H K T C;lia)
      ·(clear*-L M E F O B N G Q H K C;lia)
     ·(clear*-S B K;lia)
     ·(clear*-L M E F S B N G P K T C;lia)
    ·obtain H|H:=H
     ·(clear*-L M E F S O G H A T C;lia)
     ·(clear*-L M E F S O N G H A C;lia)
   ·(clear*-L M E V F N G Q A K C b U;lia)
   ·(clear*-L M E V F G Q A K l C U;lia)
  ·obtain A|A|A|A:=A
   ·(clear*-L M E F O N G P Q A K C;lia)
   ·(clear*-L M E F O N G P Q A K C;lia)
   ·(clear*-L W E V F G P j A K C b U;lia)
   ·(clear*-L W E V F N G P A K C U;lia)
 ·(clear*-L W M E F O N G P K C U;lia)
private theorem uDOS (q:EdgeCore70 i v k r e w g a c x D h) (s:EdgeCase370 i v k r e w g a c x D h)
 (t:h=64):0<=uxh.value i v k r e g c x D:=by
 obtain ⟨L,b,d,f,j,u,y,E,F,U,G,M,p⟩:=q
 obtain ⟨S,N,P,O,z,A,Ua,Ub,Uc,Ud,H,C,V,l,T⟩:=s
 have B:0<=h-64/\0<=64-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x by
  simp only[EdgeRate70.value,uxh,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(5162*k+33754*r-38916*e-23229*g+50000*i-47115*v+15486*D+41953*e+11615*c+2581*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-K L G M O A C V l B f E F;lia)
 ·(clear*-K L G S A C V l B f E F U;lia)
 ·obtain m|m:=lt_or_ge r 179
  ·(clear*-m b S A d C B E F;lia)
  ·obtain W|W:=lt_or_ge i 1
   ·obtain Q|Q:=lt_or_ge r 180
    ·(clear*-W Q b S A C B E F;lia)
    ·obtain H|H|H|H:=H
     ·(clear*-K L G M N O A H C B j E F;lia)
     ·(clear*-K Q L G S N A H C V E F U;lia)
     ·(clear*-K L G M S N H C B j E F U;lia)
     ·obtain n|n:=lt_or_ge k 167
      ·(clear*-W Q n b H B E;lia)
      ·obtain o|o:=lt_or_ge ((r-e)/2) 90
       ·(clear*-Q o p j;lia)
       ·obtain P|P:=P
        ·(clear*-K L G M N P O A d C B E F;lia)
        ·obtain T|T:=T
         ·(clear*-K Q n L G M N P O T B;lia)
         ·(clear*-K o L G M p N P O H C T B;lia)
   ·(clear*-K m W G M N O A d C B E F;lia)
 ·(clear*-K L G M O A C V l B f F U;lia)
theorem uBUL (height:h=64):uxh.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOP base cur height
 ·exact uDOQ base cur height
 ·exact uDOR base cur height
 ·exact uDOS base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost10x70
section ProofsTEdgeCost8x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDNK (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase070 i v k r e w g a c x D h)
 (m:h=32):0<=uyP.value i v k r e g c x D:=by
 obtain ⟨M,n,P,o,E,V,l,U,p,F,N,S,O⟩:=f
 obtain ⟨G,W,T,B,q,s,t,C,A,H⟩:=j
 have K:0<=h-32/\0<=32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*0+44*c+24*x by
  simp only[EdgeRate70.value,uyP,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*0+44*c+24*x):=by clear*-hn;omega
 obtain Q|Q:=lt_or_ge ((r-e)/2) 0
 ·(clear*-Q O E V;lia)
 ·obtain A|A|A:=A
  ·obtain T|T:=T
   ·(clear*-L N S G T P A K E l U F;lia)
   ·(clear*-L M N S G T P A K E U F;lia)
  ·obtain C|C|C|C:=C
   ·(clear*-L Q M N O G W P C A K E F;lia)
   ·(clear*-C A K;lia)
   ·obtain B|B:=B
    ·(clear*-L Q M N S O G W B C K E F;lia)
    ·(clear*-L M N S G B P C K E F;lia)
   ·(clear*-L M S G W P C A K E V F;lia)
  ·obtain H|H|H:=H
   ·obtain b|b:=lt_or_ge k 1
    ·(clear*-L Q b M N O G A H V U F;lia)
    ·obtain B|B:=B
     ·(clear*-L Q b M N O G B H E F;lia)
     ·obtain d|d:=lt_or_ge ((r-e)/2) 1
      ·(clear*-d O B E;lia)
      ·(clear*-L d M N O G B P A H U F;lia)
   ·(clear*-A H K;lia)
   ·(clear*-A H K;lia)
private theorem uDNL (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=32):0<=uyP.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x by
  simp only[EdgeRate70.value,uyP,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x):=by clear*-hn;omega
 (clear*-P C H K L M E N O F G;lia)
private theorem uDNM (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase270 i v k r e w g a c x D h)
 (n:h=32):0<=uyP.value i v k r e g c x D:=by
 obtain ⟨C,o,M,p,b,S,q,E,f,T,F,s,j⟩:=l
 obtain ⟨U,G,V,P,B,t,u,y,z,Ua,Ub,H,Q,N,O,Uc,Ud,A⟩:=m
 have L:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x by
  simp only[EdgeRate70.value,uyP,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x):=by clear*-hn;omega
 obtain W|W:=lt_or_ge D 77
 ·(clear*-K W C F U G M H Q L E T;lia)
 ·obtain N|N:=N
  ·obtain A|A|A|A:=A
   ·obtain B|B|B:=B
    ·obtain O|O:=O
     ·(clear*-K C F G P B H Q O L S E;lia)
     ·(clear*-K C F G P B M H N O L E;lia)
    ·(clear*-B A L;lia)
    ·(clear*-K C F G B M H Q A L S E;lia)
   ·obtain d|d:=lt_or_ge ((r-e)/2) 0
    ·(clear*-d j b S;lia)
    ·obtain B|B|B:=B
     ·(clear*-K d C F j G P B M H N L E;lia)
     ·obtain O|O:=O
      ·(clear*-K C F G P B H O A S E;lia)
      ·(clear*-K C F G P B M H O A E;lia)
     ·(clear*-K C F G B M H Q A L S E;lia)
   ·(clear*-K C F U G M H N A L E f T;lia)
   ·(clear*-K C F U G H N A L b E T;lia)
  ·obtain A|A|A|A:=A
   ·(clear*-K C F G P M H Q N A L E;lia)
   ·obtain V|V:=V
    ·(clear*-K C F G V P M H Q N L E;lia)
    ·(clear*-K C F G V P M H N A L E;lia)
   ·(clear*-K W C F U G M H A L E f T;lia)
   ·(clear*-K W C F U G H A L b E T;lia)
private theorem uDNN (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase370 i v k r e w g a c x D h)
 (m:h=32):0<=uyP.value i v k r e g c x D:=by
 obtain ⟨G,f,j,O,l,n,o,H,K,N,B,L,V⟩:=b
 obtain ⟨P,W,p,Q,q,A,s,t,u,y,z,C,S,T,M⟩:=d
 have E:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x by
  simp only[EdgeRate70.value,uyP,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(20*k+126*r-137*e-87*g+175*i-184*v+58*D+147*e+44*c+24*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-F G B L Q A C S T E O H K;lia)
 ·(clear*-F G B P A C S T E O H K N;lia)
 ·obtain M|M:=M
  ·obtain U|U:=lt_or_ge ((r-e)/2) 45
   ·(clear*-F U f B L V P A C E l H K N;lia)
   ·(clear*-F U G B L V W Q A C M E H K;lia)
  ·(clear*-F G B L P W A j C M E H N;lia)
 ·(clear*-F G B L Q A C S T E O K N;lia)
theorem uB9X (height:h=32):uyP.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDNK base cur height
 ·exact uDNL base cur height
 ·exact uDNM base cur height
 ·exact uDNN base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxq:EdgeRate70:=⟨878,5734,-6612,-3949,6101,-8000,2633,8000,1975,439⟩
private theorem uDPR (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=32):0<=uxq.value i v k r e g c x D:=by
 obtain ⟨M,o,W,p,N,f,m,d,q,E,Q,O,F⟩:=j
 obtain ⟨G,V,b,A,s,t,H,C,K,U⟩:=l
 have B:0<=h-32/\0<=32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*0+1975*c+439*x by
  simp only[EdgeRate70.value,uxq,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*0+1975*c+439*x):=by clear*-hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·(clear*-P F N f;lia)
 ·obtain K|K|K:=K
  ·obtain b|b:=b
   ·(clear*-L Q O G b W K B N m d E;lia)
   ·(clear*-L M Q O G b W K B N d E;lia)
  ·obtain C|C|C|C:=C
   ·(clear*-L P M Q F G V W C K B N E;lia)
   ·(clear*-C K B;lia)
   ·obtain S|S:=lt_or_ge k 97
    ·obtain A|A:=A
     ·obtain H|H|H|H:=H
      ·(clear*-L M Q O G V A H C B N E;lia)
      ·(clear*-L P M Q O F G V A H C B E;lia)
      ·(clear*-L P Q O F G V A H C B N E;lia)
      ·(clear*-L P M Q O F G A H C B E;lia)
     ·(clear*-S A C B;lia)
    ·obtain A|A:=A
     ·(clear*-L P S M Q O F G A B N E;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T F A N;lia)
      ·(clear*-L T M Q O F G A W C B E;lia)
   ·obtain S|S:=lt_or_ge k 33
    ·obtain A|A:=A
     ·obtain H|H|H|H:=H
      ·(clear*-L M O G V A H C K B N E;lia)
      ·(clear*-L P M O F G V A H C K B E;lia)
      ·(clear*-L P O F G V A H C K B N E;lia)
      ·(clear*-L P M O F G A H C K B E;lia)
     ·(clear*-S A K B;lia)
    ·obtain A|A:=A
     ·(clear*-L P S M O F G A C B N E;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T F A N;lia)
      ·(clear*-L T M O F G A W C K B E;lia)
  ·obtain U|U|U:=U
   ·obtain S|S:=lt_or_ge k 1
    ·(clear*-L P S M Q F G K U f d E;lia)
    ·obtain A|A:=A
     ·(clear*-L P S M Q F G A U N E;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T F A N;lia)
      ·(clear*-L T M Q F G A W K U E;lia)
   ·(clear*-K U B;lia)
   ·(clear*-K U B;lia)
private theorem uDPS (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=32):0<=uxq.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x by
  simp only[EdgeRate70.value,uxq,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x):=by clear*-hn;omega
 (clear*-P C H K L M E N O F G;lia)
private theorem uDPT (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase270 i v k r e w g a c x D h)
 (o:h=32):0<=uxq.value i v k r e g c x D:=by
 obtain ⟨K,p,N,q,m,S,s,C,n,U,E,t,d⟩:=j
 obtain ⟨f,F,P,Q,A,u,y,z,Ua,Ub,Uc,G,O,M,T,Ud,Ue,L⟩:=l
 have B:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x by
  simp only[EdgeRate70.value,uxq,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x):=by clear*-hn;omega
 obtain V|V:=lt_or_ge r 52
 ·obtain W|W:=lt_or_ge D 77
  ·(clear*-H V W E f F N G O B C U;lia)
  ·obtain L|L|L|L:=L
   ·obtain M|M:=M
    ·obtain A|A|A:=A
     ·obtain T|T:=T
      ·(clear*-H K E F Q A G O T B S C;lia)
      ·(clear*-H K E F Q A N G M T B C;lia)
     ·(clear*-A L B;lia)
     ·(clear*-H K E F A N G O L B S C;lia)
    ·(clear*-H K E F Q N G O M L B C;lia)
   ·obtain b|b:=lt_or_ge ((r-e)/2) 0
    ·(clear*-b d m S;lia)
    ·obtain P|P:=P
     ·obtain M|M:=M
      ·obtain A|A|A:=A
       ·(clear*-H b K E d F Q A G O M B C;lia)
       ·(clear*-P A B;lia)
       ·(clear*-H K E F P A N G O B S C;lia)
      ·(clear*-H K E F P Q N G O M B C;lia)
     ·(clear*-H b K E d F P Q G L B S C;lia)
   ·(clear*-H W K E f F N G L B C n U;lia)
   ·(clear*-H V W K E f F N G L C U;lia)
 ·(clear*-H V K E F Q N G O B C U;lia)
private theorem uDPU (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase370 i v k r e w g a c x D h)
 (o:h=32):0<=uxq.value i v k r e g c x D:=by
 obtain ⟨F,m,T,U,n,p,q,K,L,N,B,M,b⟩:=j
 obtain ⟨P,O,Q,S,s,A,t,u,y,z,G,C,V,d,Ua⟩:=l
 have H:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x by
  simp only[EdgeRate70.value,uxq,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have E:0<=-1-(878*k+5734*r-6612*e-3949*g+6101*i-8000*v+2633*D+8000*e+1975*c+439*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-E F B M S A C V d H U K L;lia)
 ·(clear*-E F B P A C V d H U K L N;lia)
 ·obtain W|W:=lt_or_ge ((r-e)/2) 45
  ·(clear*-E W m B M b P A C H n K L N;lia)
  ·obtain G|G|G|G:=G
   ·(clear*-E F B M O S A T G C H K L;lia)
   ·(clear*-E W F B b P O A G C V K L N;lia)
   ·(clear*-E F B M P O T G C H K L N;lia)
   ·obtain f|f:=lt_or_ge a 1
    ·obtain Q|Q:=Q
     ·(clear*-E F B M O Q S A T C H K L;lia)
     ·(clear*-E W f F B M b O Q S G C H U;lia)
    ·(clear*-E f F B M P O A T C H K N;lia)
 ·(clear*-E F B M S A C V d H U L N;lia)
theorem uBUU (height:h=32):uxq.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPR base cur height
 ·exact uDPS base cur height
 ·exact uDPT base cur height
 ·exact uDPU base cur height
end ProximityPrize.SubmissionBinaryLower.T60
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uvI:EdgeRate70:=⟨19912,130089,-150000,-89602,73500,-300000,59735,300000,44801,9956⟩
private theorem uDPV (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=32):0<=uvI.value i v k r e g c x D:=by
 obtain ⟨M,o,W,p,N,f,m,d,q,F,Q,O,G⟩:=j
 obtain ⟨H,U,b,A,s,t,K,C,E,V⟩:=l
 have B:0<=h-32/\0<=32-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*0+44801*c+9956*x by
  simp only[EdgeRate70.value,uvI,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*0+44801*c+9956*x):=by clear*-hn;omega
 obtain P|P:=lt_or_ge ((r-e)/2) 0
 ·(clear*-P G N f;lia)
 ·obtain E|E|E:=E
  ·obtain b|b:=b
   ·(clear*-L Q O H b W E B N m d F;lia)
   ·(clear*-L M Q O H b W E B N d F;lia)
  ·obtain C|C|C|C:=C
   ·(clear*-L P M Q G H U W C E B N F;lia)
   ·(clear*-C E B;lia)
   ·obtain S|S:=lt_or_ge k 97
    ·obtain A|A:=A
     ·obtain K|K|K|K:=K
      ·(clear*-L M Q O H U A K C B N F;lia)
      ·(clear*-L P M Q O G H U A K C B F;lia)
      ·(clear*-L P Q O G H U A K C B N F;lia)
      ·(clear*-L P M Q O G H U A K C B F;lia)
     ·(clear*-S A C B;lia)
    ·obtain A|A:=A
     ·(clear*-L P S M Q O G H A B N F;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T G A N;lia)
      ·(clear*-L T M Q O G H A W C B F;lia)
   ·obtain S|S:=lt_or_ge k 33
    ·obtain A|A:=A
     ·obtain K|K|K|K:=K
      ·(clear*-L M O H U A K C E B N F;lia)
      ·(clear*-L P M O G H U A K C E B F;lia)
      ·(clear*-L P O G H U A K C E B N F;lia)
      ·(clear*-L P M O G H U A K C E B F;lia)
     ·(clear*-S A E B;lia)
    ·obtain A|A:=A
     ·(clear*-L P S M O G H A C B N F;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T G A N;lia)
      ·(clear*-L T M O G H A W C E B F;lia)
  ·obtain V|V|V:=V
   ·obtain S|S:=lt_or_ge k 1
    ·obtain A|A:=A
     ·(clear*-L P S Q G H A E V f d F;lia)
     ·(clear*-S A E;lia)
    ·obtain A|A:=A
     ·(clear*-L P S M Q G H A V N F;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T G A N;lia)
      ·(clear*-L T M Q G H A W E V d F;lia)
   ·(clear*-E V B;lia)
   ·(clear*-E V B;lia)
private theorem uDPW (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=32):0<=uvI.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,U,V,F,W,b,G,H,K,d⟩:=A
 obtain ⟨L,M,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x by
  simp only[EdgeRate70.value,uvI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x):=by clear*-hn;omega
 (clear*-P C H K L M E N O F G;lia)
private theorem uDPX (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (m:h=32):0<=uvI.value i v k r e g c x D:=by
 obtain ⟨P,n,N,o,V,T,p,C,l,b,E,q,W⟩:=f
 obtain ⟨d,F,O,Q,A,s,t,u,y,z,Ua,G,M,H,S,Ub,Uc,K⟩:=j
 have B:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x by
  simp only[EdgeRate70.value,uvI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x):=by clear*-hn;omega
 obtain K|K|K|K:=K
 ·obtain A|A|A:=A
  ·obtain S|S:=S
   ·obtain H|H:=H
    ·(clear*-L E F Q A G M H S B T C;lia)
    ·(clear*-L E F Q A N G M H S B C;lia)
   ·(clear*-L E F Q A N G M S B V C;lia)
  ·(clear*-A K B;lia)
  ·(clear*-L P E F A N G M K B T C;lia)
 ·obtain U|U:=lt_or_ge ((r-e)/2) 0
  ·(clear*-U W V T;lia)
  ·obtain O|O:=O
   ·obtain H|H:=H
    ·obtain A|A|A:=A
     ·(clear*-L U P E W F Q A G M H B C;lia)
     ·(clear*-O A B;lia)
     ·(clear*-L P E F O A N G M B T C;lia)
    ·(clear*-L P E F O Q N G M H B C;lia)
   ·(clear*-L U P E W F O Q G K B T C;lia)
 ·(clear*-L P E d F N G M K B C l b;lia)
 ·(clear*-L E d F N G M K B V C b;lia)
private theorem uDPY (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (m:h=32):0<=uvI.value i v k r e g c x D:=by
 obtain ⟨V,l,P,K,n,o,p,L,M,O,B,N,W⟩:=f
 obtain ⟨Q,F,S,T,q,A,s,t,u,y,G,C,b,z,Ua⟩:=j
 have H:0<=h-32/\0<=32-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x by
  simp only[EdgeRate70.value,uvI,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have E:0<=-1-(19912*k+130089*r-150000*e-89602*g+73500*i-300000*v+59735*D+300000*e+44801*c+9956*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-E V B N F T A C b H K L M;lia)
 ·(clear*-E V B Q F A C b H K L M O;lia)
 ·obtain U|U:=lt_or_ge ((r-e)/2) 45
  ·(clear*-E U l B N W Q A P C H L M O;lia)
  ·obtain G|G|G|G:=G
   ·(clear*-E B N F T A P G C H K L M;lia)
   ·(clear*-E U B W Q F A G C b K L M O;lia)
   ·(clear*-E B N Q F P G C H K L M O;lia)
   ·obtain d|d:=lt_or_ge a 1
    ·obtain S|S:=S
     ·(clear*-E B N F S T A P C H K L M;lia)
     ·(clear*-E U d V B N W F S T G C H K;lia)
    ·(clear*-E U d B N W Q F A P C H L O;lia)
 ·(clear*-E V B N F T A C b H K M O;lia)
theorem uApc (height:h=32):uvI.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDPV base cur height
 ·exact uDPW base cur height
 ·exact uDPX base cur height
 ·exact uDPY base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost8x70
end
section
section ProofsMoreEdge72row15_72275
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxm:EdgeRate70:=⟨758,4986,-5744,-3410,5183,-7000,2274,0,1705,379⟩
private theorem uDOr (Q:EdgeCore70 i v k r e w g a c x D h) (S:EdgeCase070 i v k r e w g a c x D h)
 (W:256<=h):0<=uxm.value i v k r e g c x D:=by
 obtain ⟨N,b,F,d,G,T,U,O,f,H,K,P,j⟩:=Q
 obtain ⟨L,V,C,l,m,n,o,B,p,A⟩:=S
 have E:0<=h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have M:0<=-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear*-hn;omega
 obtain A|A|A:=A
 ·omega
 ·obtain C|C:=C
  ·(clear*-M K P L C F A E G U O H;lia)
  ·(clear*-M N K P L C F A E G O H;lia)
 ·obtain B|B|B|B:=B
  ·(clear*-M N K L V F B A E G T H;lia)
  ·(clear*-B A E;lia)
  ·omega
  ·omega
private theorem uDOs (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:256<=h):0<=uxm.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear*-hn;omega
 (clear*-P C K L M E N O F G H;lia)
private theorem uDOt (T:EdgeCore70 i v k r e w g a c x D h) (U:EdgeCase270 i v k r e w g a c x D h)
 (b:256<=h):0<=uxm.value i v k r e g c x D:=by
 obtain ⟨N,d,O,f,E,V,j,F,W,P,G,l,m⟩:=T
 obtain ⟨Q,S,H,n,B,o,p,q,s,t,u,K,L,y,z,Ua,Ub,A⟩:=U
 have C:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have M:0<=-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·obtain B|B|B:=B
  ·omega
  ·(clear*-B A C;lia)
  ·(clear*-M N G S B K L A C E V F;lia)
 ·obtain H|H:=H
  ·omega
  ·omega
 ·(clear*-M N G Q O K L A C E F W P;lia)
 ·(clear*-M G Q S O K L A C E F P;lia)
private theorem uDOu (W:EdgeCore70 i v k r e w g a c x D h) (b:EdgeCase370 i v k r e w g a c x D h)
 (f:256<=h):0<=uxm.value i v k r e g c x D:=by
 obtain ⟨H,T,d,j,B,l,m,N,O,K,C,L,U⟩:=W
 obtain ⟨P,n,o,V,p,A,q,s,t,u,y,M,Q,S,E⟩:=b
 have F:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x by
  simp only[EdgeRate70.value,uxm,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(758*k+4986*r-5744*e-3410*g+5183*i-7000*v+2274*D+1705*c+379*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-G H C L V A M Q S F B N O;lia)
 ·(clear*-G H C P A M Q S F B N O K;lia)
 ·obtain E|E:=E
  ·have hr:6*g-10*h<=5*r+3*i:=by clear*-N A M O T;omega
   have hk:2*g-r<=2*k+3*i:=by clear*-N M O T;omega
   rcases le_or_gt (1:ℤ) i with lo|lo
   ·(clear*-lo hr hk G C L P E F B K;lia)
   rcases le_or_gt e (0:ℤ) with low|low
   ·(clear*-low hr hk G H C L P E F K;lia)
   have rplus:6*g-10*h+1<=5*r:=by clear*-hr lo low B U;omega
   have kplus:2*g-r+1<=2*k:=by clear*-hk lo low B U;omega
   (clear*-rplus kplus G H C L P E F B K;lia)
  ·(clear*-G H C L P A d M E F B N K;lia)
 ·(clear*-G H C L V A M Q S F B O K;lia)
theorem uBUQ (height:256<=h):uxm.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOr base cur height
 ·exact uDOs base cur height
 ·exact uDOt base cur height
 ·exact uDOu base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row15_72275
section ProofsEdgeRefund13x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyU:EdgeRate70:=⟨0,62,-62,-37,57,-76,25,0,19,4⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9p (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=128) (W:0<=fund) (P:8*k-4*w-34-31*i<=fund):0<=uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨K,o,M,p,L,Q,n,j,q,G,N,U,S⟩:=l
 obtain ⟨F,V,b,O,s,t,u,B,A,C⟩:=m
 have E:0<=h-128/\0<=128-h:=by clear*-f;omega
 have hg:¬0<g:=by clear*-F f;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear*-hn;omega
 obtain d|d:=lt_or_ge ((r-e)/2) 0
 ·(clear*-d S L Q;lia)
 ·obtain b|b:=b
  ·obtain A|A|A:=A
   ·(clear*-H W N U F b M A E L n j G;lia)
   ·obtain B|B|B|B:=B
    ·(clear*-H P K N F V M B A E L Q G;lia)
    ·(clear*-B A E;lia)
    ·(clear*-H P K N U F V M B E L Q G;lia)
    ·(clear*-H P K U F V M B A E L Q G;lia)
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·(clear*-H d W K N S F O C G;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T S O L;lia)
      ·(clear*-H T W K N S F M C G;lia)
    ·(clear*-A C E;lia)
    ·(clear*-A C E;lia)
  ·obtain A|A|A:=A
   ·(clear*-H P K N U F b M A E L j G;lia)
   ·obtain B|B|B|B:=B
    ·(clear*-H P K N F V M B A E L Q G;lia)
    ·(clear*-B A E;lia)
    ·(clear*-H P K N U F V M B E L Q G;lia)
    ·(clear*-H P K U F V M B A E L Q G;lia)
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·(clear*-H d W K N S F O C G;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T S O L;lia)
      ·(clear*-H T W K N S F M C G;lia)
    ·(clear*-A C E;lia)
    ·(clear*-A C E;lia)
private theorem uB9q (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=128) (T:0<=fund) (F:8*k-4*w-34-31*i<=fund):0<=uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨U,V,G,W,H,b,d,K,f,L,M,N,j⟩:=C
 obtain ⟨B,O,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-128/\0<=128-h:=by clear*-A;omega
 have hg:0<g:=by clear*-B A;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear*-hn;omega
 (clear*-S F M N B O G P Q H K L;lia)
private theorem uB9r (W:EdgeCore70 i v k r e w g a c x D h) (b:EdgeCase270 i v k r e w g a c x D h)
 (T:h=128) (M:0<=fund) (F:8*k-4*w-34-31*i<=fund):0<=uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨l,m,G,n,C,O,o,H,d,U,K,p,V⟩:=W
 obtain ⟨P,f,q,Q,A,s,t,u,y,z,Ua,j,N,Ub,Uc,Ud,Ue,B⟩:=b
 have E:0<=h-128/\0<=128-h:=by clear*-T;omega
 have hg:0<g:=by clear*-P T;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear*-hn;omega
 obtain S|S:=lt_or_ge ((r-e)/2) 0
 ·(clear*-S V C O;lia)
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·(clear*-L F M K Q A G N E C O H;lia)
   ·(clear*-A B E;lia)
   ·(clear*-L F M K A G N B E C O H;lia)
  ·obtain A|A|A:=A
   ·(clear*-L F M K Q A G N E C O H;lia)
   ·(clear*-L F S K V f Q A G B E C H;lia)
   ·(clear*-L F M K A G N B E C O H;lia)
  ·(clear*-L F M K P G j N B E C H d U;lia)
  ·(clear*-L F M K P G N B E C H U;lia)
private theorem uB9s (b:EdgeCore70 i v k r e w g a c x D h) (d:EdgeCase370 i v k r e w g a c x D h)
 (U:h=128) (K:0<=fund) (Q:8*k-4*w-34-31*i<=fund):0<=uyU.value i v k r e g c x D+2*fund:=by
 obtain ⟨V,l,f,m,B,n,o,L,M,N,C,O,p⟩:=b
 obtain ⟨P,j,q,W,s,A,t,u,y,z,Ua,E,S,T,F⟩:=d
 have G:0<=h-128/\0<=128-h:=by clear*-U;omega
 have hg:0<g:=by clear*-P U;omega
 suffices answer:0<=62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund by
  simp only[EdgeRate70.value,uyU,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(62*r-62*e-37*g+57*i-76*v+25*D+19*c+4*x+2*fund):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-H Q K C O W A E S T G B L M;lia)
 ·(clear*-H Q K C P A E S T G B L M N;lia)
 ·obtain F|F:=F
  ·(clear*-H K V C O P A E F G B L M N;lia)
  ·(clear*-H K V C O P j A E F G B L N;lia)
 ·(clear*-H Q C O W A f E S T G B M N;lia)
theorem uB9o (height:h=128):uyU.Good72 2 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB9p base cur height pos floor
 ·exact uB9q base cur height pos floor
 ·exact uB9r base cur height pos floor
 ·exact uB9s base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund13x72
section ProofsTEdgeCost13x70
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
private theorem uDMg (j:EdgeCore70 i v k r e w g a c x D h) (l:EdgeCase070 i v k r e w g a c x D h)
 (n:h=128):0<=uyH.value i v k r e g c x D:=by
 obtain ⟨K,o,W,p,M,d,m,f,q,C,O,N,L⟩:=j
 obtain ⟨E,V,b,A,s,t,F,B,G,U⟩:=l
 have S:0<=h-128/\0<=128-h:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear*-hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·(clear*-T L M d;lia)
 ·obtain G|G|G:=G
  ·obtain b|b:=b
   ·(clear*-H O N E b W G S M m f C;lia)
   ·(clear*-H K O N E b W G S M f C;lia)
  ·obtain B|B|B|B:=B
   ·(clear*-H K O E V W B G S M d C;lia)
   ·(clear*-B G S;lia)
   ·obtain P|P:=lt_or_ge k 385
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·(clear*-H K O N E V A F B M C;lia)
      ·(clear*-H T K O N L E V A F B C;lia)
      ·(clear*-H K O N E V A F B M C;lia)
      ·(clear*-H T K O N L E A F B C;lia)
     ·(clear*-P A B S;lia)
    ·obtain A|A:=A
     ·(clear*-H T P K O N L E A S M C;lia)
     ·obtain Q|Q:=lt_or_ge ((r-e)/2) 1
      ·(clear*-Q L A M;lia)
      ·(clear*-H Q K O N L E A W B C;lia)
   ·obtain P|P:=lt_or_ge k 129
    ·obtain A|A:=A
     ·obtain F|F|F|F:=F
      ·(clear*-H K N E V A F B G M C;lia)
      ·(clear*-H T K N L E V A F B G C;lia)
      ·(clear*-H K N E V A F B G M C;lia)
      ·(clear*-H T K N L E A F B G C;lia)
     ·(clear*-P A G S;lia)
    ·obtain A|A:=A
     ·(clear*-H T P K N L E A B S M C;lia)
     ·obtain Q|Q:=lt_or_ge ((r-e)/2) 1
      ·(clear*-Q L A M;lia)
      ·(clear*-H Q K N L E A W B G C;lia)
  ·obtain U|U|U:=U
   ·obtain P|P:=lt_or_ge k 1
    ·(clear*-H T P K O L E G U d f C;lia)
    ·obtain A|A:=A
     ·(clear*-H T P K O L E A U M C;lia)
     ·obtain Q|Q:=lt_or_ge ((r-e)/2) 1
      ·(clear*-Q L A M;lia)
      ·(clear*-H Q K O L E A W G U C;lia)
   ·(clear*-G U S;lia)
   ·(clear*-G U S;lia)
private theorem uDMh (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:h=128):0<=uyH.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear*-hn;omega
 (clear*-P C K L M E N O F G H;lia)
private theorem uDMi (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase270 i v k r e w g a c x D h)
 (m:h=128):0<=uyH.value i v k r e g c x D:=by
 obtain ⟨G,n,V,o,C,Q,p,H,l,b,E,q,M⟩:=f
 obtain ⟨d,W,A,L,s,t,u,y,z,Ua,Ub,K,N,Uc,O,Ud,Ue,B⟩:=j
 have P:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear*-hn;omega
 obtain B|B|B|B:=B
 ·(clear*-F G E W L K N B P C Q H;lia)
 ·obtain S|S:=lt_or_ge ((r-e)/2) 0
  ·(clear*-S M C Q;lia)
  ·obtain T|T:=lt_or_ge k 1
   ·obtain A|A:=A
    ·(clear*-F T E A L V K N P C Q H;lia)
    ·(clear*-F S T G E M A L K B Q H;lia)
   ·obtain O|O:=O
    ·obtain A|A:=A
     ·(clear*-F G E A L K N O P C Q H;lia)
     ·(clear*-F S T G E M A L O B C;lia)
    ·obtain U|U:=lt_or_ge ((r-e)/2) 1
     ·(clear*-U M O C;lia)
     ·obtain A|A:=A
      ·(clear*-F U G E M A L V K N P C H;lia)
      ·(clear*-F U G E M A L V K B C H;lia)
 ·(clear*-F G E d W K N B P C H l b;lia)
 ·(clear*-F G E d W K N B P C H b;lia)
private theorem uDMj (U:EdgeCore70 i v k r e w g a c x D h) (V:EdgeCase370 i v k r e w g a c x D h)
 (b:h=128):0<=uyH.value i v k r e g c x D:=by
 obtain ⟨B,d,W,f,C,j,l,L,M,N,E,O,m⟩:=U
 obtain ⟨P,n,o,T,p,A,q,s,t,u,y,F,Q,S,G⟩:=V
 have H:0<=h-128/\0<=128-h:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x by
  simp only[EdgeRate70.value,uyH,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have K:0<=-1-(10*k+66*r-76*e-45*g+91*i-100*v+30*D+31*c+5*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-K B E O T A F Q S H C L M;lia)
 ·(clear*-K B E P A F Q S H C L M N;lia)
 ·obtain G|G:=G
  ·(clear*-K B E O P A F G H C L M N;lia)
  ·(clear*-K B E O P A W F G H C L N;lia)
 ·(clear*-K B E O T A F Q S H C M N;lia)
theorem uB9O (height:h=128):uyH.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDMg base cur height
 ·exact uDMh base cur height
 ·exact uDMi base cur height
 ·exact uDMj base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeCost13x70
section ProofsEdgeRefund12x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyT:EdgeRate70:=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9k (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=128) (U:0<=fund) (P:8*k-4*w-34-31*i<=fund):0<=uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨L,o,M,p,K,Q,n,j,q,G,N,V,S⟩:=l
 obtain ⟨F,W,b,O,s,t,u,B,A,C⟩:=m
 have E:0<=h-128/\0<=128-h:=by clear*-f;omega
 have hg:¬0<g:=by clear*-F f;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear*-hn;omega
 obtain d|d:=lt_or_ge ((r-e)/2) 0
 ·(clear*-d S K Q;lia)
 ·obtain b|b:=b
  ·obtain A|A|A:=A
   ·(clear*-H U N V F b M A E K n j G;lia)
   ·obtain B|B|B|B:=B
    ·(clear*-H P L N F W M B A E K Q G;lia)
    ·(clear*-B A E;lia)
    ·(clear*-H P L N V F W M B E K Q G;lia)
    ·(clear*-H P L V F W M B A E K Q G;lia)
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·(clear*-H d U L N S F O C G;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T S O K;lia)
      ·(clear*-H T U L N S F M C G;lia)
    ·(clear*-A C E;lia)
    ·(clear*-A C E;lia)
  ·obtain A|A|A:=A
   ·(clear*-H P U N V F b M A E K j G;lia)
   ·obtain B|B|B|B:=B
    ·(clear*-H P L N F W M B A E K Q G;lia)
    ·(clear*-B A E;lia)
    ·(clear*-H P L N V F W M B E K Q G;lia)
    ·(clear*-H P L V F W M B A E K Q G;lia)
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·(clear*-H d U L N S F O C G;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T S O K;lia)
      ·(clear*-H T U L N S F M C G;lia)
    ·(clear*-A C E;lia)
    ·(clear*-A C E;lia)
private theorem uB9l (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=128) (F:0<=fund) (G:8*k-4*w-34-31*i<=fund):0<=uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨T,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-128/\0<=128-h:=by clear*-A;omega
 have hg:0<g:=by clear*-B A;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear*-hn;omega
 (clear*-S G F N O B H P Q K L M;lia)
private theorem uB9m (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (U:h=128) (C:0<=fund) (L:8*k-4*w-34-31*i<=fund):0<=uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨V,m,H,n,E,M,o,N,j,W,F,p,b⟩:=d
 obtain ⟨S,q,s,Q,A,t,u,y,z,Ua,Ub,l,O,Uc,P,Ud,Ue,B⟩:=f
 have K:0<=h-128/\0<=128-h:=by clear*-U;omega
 have hg:0<g:=by clear*-S U;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear*-hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·(clear*-T b E M;lia)
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·(clear*-G L C F Q A H O K E M N;lia)
   ·(clear*-A B K;lia)
   ·(clear*-G L C F A H O B K E M N;lia)
  ·obtain A|A|A:=A
   ·(clear*-G L C F Q A H O K E M N;lia)
   ·obtain P|P:=P
    ·(clear*-G T C V F b Q A P B M;lia)
    ·(clear*-G C V F Q A H P B E;lia)
   ·(clear*-G L C F A H O B K E M N;lia)
  ·(clear*-G L C F S H l O B K E N j W;lia)
  ·(clear*-G L C F S H O B K E N W;lia)
private theorem uB9n (f:EdgeCore70 i v k r e w g a c x D h) (j:EdgeCase370 i v k r e w g a c x D h)
 (W:h=128) (B:0<=fund) (P:8*k-4*w-34-31*i<=fund):0<=uyT.value i v k r e g c x D+1*fund:=by
 obtain ⟨b,l,d,m,G,n,o,H,K,Q,C,L,p⟩:=f
 obtain ⟨O,q,s,S,t,A,u,y,z,Ua,Ub,E,T,U,M⟩:=j
 have N:0<=h-128/\0<=128-h:=by clear*-W;omega
 have hg:0<g:=by clear*-O W;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyT,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have F:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-F P B C L S A E T U N G H K;lia)
 ·(clear*-F P B C O A E T U N G H K Q;lia)
 ·obtain V|V:=lt_or_ge r 359
  ·(clear*-F V B l C L O A E N G H K Q;lia)
  ·obtain M|M:=M
   ·(clear*-F V B b C L S A E M N G H K;lia)
   ·(clear*-F B b C L O A d E M G H Q;lia)
 ·(clear*-F P B C L S A d E T U N m K;lia)
theorem uB9j (height:h=128):uyT.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB9k base cur height pos floor
 ·exact uB9l base cur height pos floor
 ·exact uB9m base cur height pos floor
 ·exact uB9n base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund12x72
section ProofsEdgeRefund14x72
set_option maxRecDepth 8200
set_option maxHeartbeats 2200000
namespace ProximityPrize.SubmissionBinaryLower.T60
def uyV:EdgeRate70:=⟨0,25,-25,-15,23,-30,10,21,8,2⟩
variable {i v k r e w g a c x D h fund:ℤ}
private theorem uB9u (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (f:h=256) (U:0<=fund) (P:8*k-4*w-34-31*i<=fund):0<=uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨L,o,M,p,K,Q,n,j,q,G,N,V,S⟩:=l
 obtain ⟨F,W,b,O,s,t,u,B,A,C⟩:=m
 have E:0<=h-256/\0<=256-h:=by clear*-f;omega
 have hg:¬0<g:=by clear*-F f;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*0+8*c+2*x+1*fund):=by clear*-hn;omega
 obtain d|d:=lt_or_ge ((r-e)/2) 0
 ·(clear*-d S K Q;lia)
 ·obtain b|b:=b
  ·obtain A|A|A:=A
   ·(clear*-H U N V F b M A E K n j G;lia)
   ·obtain B|B|B|B:=B
    ·(clear*-H P L N F W M B A E K Q G;lia)
    ·(clear*-B A E;lia)
    ·(clear*-H P L N V F W M B E K Q G;lia)
    ·(clear*-H P L V F W M B A E K Q G;lia)
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·(clear*-H d U L N S F O C G;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T S O K;lia)
      ·(clear*-H T U L N S F M C G;lia)
    ·(clear*-A C E;lia)
    ·(clear*-A C E;lia)
  ·obtain A|A|A:=A
   ·(clear*-H P U N V F b M A E K j G;lia)
   ·obtain B|B|B|B:=B
    ·(clear*-H P L N F W M B A E K Q G;lia)
    ·(clear*-B A E;lia)
    ·(clear*-H P L N V F W M B E K Q G;lia)
    ·(clear*-H P L V F W M B A E K Q G;lia)
   ·obtain C|C|C:=C
    ·obtain O|O:=O
     ·(clear*-H d U L N S F O C G;lia)
     ·obtain T|T:=lt_or_ge ((r-e)/2) 1
      ·(clear*-T S O K;lia)
      ·(clear*-H T U L N S F M C G;lia)
    ·(clear*-A C E;lia)
    ·(clear*-A C E;lia)
private theorem uB9v (C:EdgeCore70 i v k r e w g a c x D h) (E:EdgeCase170 i v k r e w g a c x D h)
 (A:h=256) (F:0<=fund) (G:8*k-4*w-34-31*i<=fund):0<=uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨T,U,H,V,K,W,b,L,d,M,N,O,f⟩:=C
 obtain ⟨B,j,l,m,n,o,p,q,s,t,u,P,y,z,Ua,Ub⟩:=E
 have Q:0<=h-256/\0<=256-h:=by clear*-A;omega
 have hg:0<g:=by clear*-B A;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have S:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear*-hn;omega
 (clear*-S G F N O B H P Q K L M;lia)
private theorem uB9w (d:EdgeCore70 i v k r e w g a c x D h) (f:EdgeCase270 i v k r e w g a c x D h)
 (U:h=256) (C:0<=fund) (L:8*k-4*w-34-31*i<=fund):0<=uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨V,m,H,n,E,M,o,N,j,W,F,p,b⟩:=d
 obtain ⟨S,q,s,Q,A,t,u,y,z,Ua,Ub,l,O,Uc,P,Ud,Ue,B⟩:=f
 have K:0<=h-256/\0<=256-h:=by clear*-U;omega
 have hg:0<g:=by clear*-S U;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have G:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear*-hn;omega
 obtain T|T:=lt_or_ge ((r-e)/2) 0
 ·(clear*-T b E M;lia)
 ·obtain B|B|B|B:=B
  ·obtain A|A|A:=A
   ·(clear*-G L C F Q A H O K E M N;lia)
   ·(clear*-A B K;lia)
   ·(clear*-G L C F A H O B K E M N;lia)
  ·obtain A|A|A:=A
   ·(clear*-G L C F Q A H O K E M N;lia)
   ·obtain P|P:=P
    ·(clear*-G T C V F b Q A P B M;lia)
    ·(clear*-G C V F Q A H P B E;lia)
   ·(clear*-G L C F A H O B K E M N;lia)
  ·(clear*-G L C F S H l O B K E N j W;lia)
  ·(clear*-G L C F S H O B K E N W;lia)
private theorem uB9x (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase370 i v k r e w g a c x D h)
 (f:h=256) (C:0<=fund) (P:8*k-4*w-34-31*i<=fund):0<=uyV.value i v k r e g c x D+1*fund:=by
 obtain ⟨Q,n,S,o,O,q,s,E,F,T,G,K,j⟩:=l
 obtain ⟨L,p,t,U,u,A,y,z,Ua,Ub,Uc,B,V,W,M⟩:=m
 have N:0<=h-256/\0<=256-h:=by clear*-f;omega
 have hg:0<g:=by clear*-L f;omega
 suffices answer:0<=25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund by
  simp only[EdgeRate70.value,uyV,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have H:0<=-1-(25*r-25*e-15*g+23*i-30*v+10*D+21*e+8*c+2*x+1*fund):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-H P C G K U A B V W N O E F;lia)
 ·(clear*-H P C G L A B V W N O E F T;lia)
 ·obtain b|b:=lt_or_ge e 1
  ·(clear*-H b C Q G K L p A B E F T;lia)
  ·obtain d|d:=lt_or_ge ((r-e)/2) 358
   ·(clear*-d n j L A S B N O E F;lia)
   ·obtain M|M:=M
    ·(clear*-H b d C Q G K j U A B M N E F;lia)
    ·(clear*-H C Q G K L A S B M O E T;lia)
 ·(clear*-H P C G K U A S B V W N o F;lia)
theorem uB9t (height:h=256):uyV.Good72 1 h:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts fund pos floor
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uB9u base cur height pos floor
 ·exact uB9v base cur height pos floor
 ·exact uB9w base cur height pos floor
 ·exact uB9x base cur height pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsEdgeRefund14x72
section ProofsMoreEdge72row15_75231
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
variable {i v k r e w g a c x D h:ℤ}
def uxn:EdgeRate70:=⟨6,35,-40,-24,52,-80,16,0,12,3⟩
private theorem uDOv (l:EdgeCore70 i v k r e w g a c x D h) (m:EdgeCase070 i v k r e w g a c x D h)
 (n:256<=h):0<=uxn.value i v k r e g c x D:=by
 obtain ⟨O,o,F,p,A,S,j,Q,q,B,G,V,T⟩:=l
 obtain ⟨C,W,H,U,s,t,u,M,K,L⟩:=m
 have N:0<=h-256:=by omega
 have hg:¬0<g:=by omega
 suffices answer:0<=6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_neg hg]
  linarith only[answer]
 by_contra! hn
 have E:0<=-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear*-hn;omega
 obtain P|P:=lt_or_ge D 0
 ·obtain L|L|L:=L
  ·linarith only[P,L]
  ·obtain H|H:=H
   ·(clear*-E G V C H F L N A j Q B;lia)
   ·(clear*-E O G V C H F L N A Q B;lia)
  ·obtain M|M|M|M:=M
   ·(clear*-E O G C W F M L N A S B;lia)
   ·(clear*-M L N;lia)
   ·(clear*-E O G V C W F M N A S B;lia)
   ·(clear*-E O V C W F M L N A S B;lia)
 ·obtain b|b:=lt_or_ge ((r-e)/2) 0
  ·(clear*-b T A S;lia)
  ·obtain K|K|K:=K
   ·obtain H|H:=H
    ·(clear*-E P G C H F K N A j Q B;lia)
    ·(clear*-E P O G C H F K N A Q B;lia)
   ·(clear*-E P O G C W F K N A S B;lia)
   ·obtain d|d:=lt_or_ge w 1
    ·obtain U|U:=U
     ·(clear*-E P b d O G T C U K Q B;lia)
     ·obtain f|f:=lt_or_ge ((r-e)/2) 1
      ·(clear*-f T U A;lia)
      ·(clear*-E P d f O G T C F K Q B;lia)
    ·(clear*-E P b d G T C F K A Q B;lia)
private theorem uDOw (A:EdgeCore70 i v k r e w g a c x D h) (B:EdgeCase170 i v k r e w g a c x D h)
 (Q:256<=h):0<=uxn.value i v k r e g c x D:=by
 obtain ⟨C,S,E,T,F,U,G,V,W,H,K,L,b⟩:=A
 obtain ⟨M,d,f,j,l,m,n,o,p,q,s,N,t,u,y,z⟩:=B
 have O:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have P:0<=-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear*-hn;omega
 (clear*-P C K L M E N O F G H;lia)
private theorem uDOx (p:EdgeCore70 i v k r e w g a c x D h) (q:EdgeCase270 i v k r e w g a c x D h)
 (s:256<=h):0<=uxn.value i v k r e g c x D:=by
 obtain ⟨F,t,d,u,G,f,y,M,o,j,B,z,K⟩:=p
 obtain ⟨l,Q,T,N,C,Ua,Ub,Uc,Ud,Ue,Uf,H,V,O,L,Ug,Uh,A⟩:=q
 have S:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have E:0<=-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear*-hn;omega
 obtain U|U:=lt_or_ge ((r-e)/2) 0
 ·(clear*-U K G f;lia)
 ·obtain O|O:=O
  ·obtain A|A|A|A:=A
   ·obtain C|C|C:=C
    ·obtain W|W:=lt_or_ge k 1
     ·(clear*-E U W B K Q N C H O f M;lia)
     ·obtain L|L:=L
      ·(clear*-E U W F B K N C O L G;lia)
      ·obtain P|P:=lt_or_ge ((r-e)/2) 1
       ·(clear*-P K L G;lia)
       ·obtain b|b:=lt_or_ge k 3
        ·(clear*-E P b F B K Q N C H O M;lia)
        ·(clear*-E P b F B K N C d O G;lia)
    ·(clear*-C A S;lia)
    ·(clear*-E F B C d H V A S G f M;lia)
   ·obtain T|T:=T
    ·obtain C|C|C:=C
     ·obtain m|m:=lt_or_ge e 1
      ·(clear*-E m F B Q N C H V f M;lia)
      ·obtain P|P:=lt_or_ge w 1
       ·obtain L|L:=L
        ·(clear*-E U m P F B K N C H O L;lia)
        ·obtain n|n:=lt_or_ge ((r-e)/2) 1
         ·(clear*-n K L G;lia)
         ·(clear*-E P n F B K Q N C d H O;lia)
       ·(clear*-E U P B K N C d H O G M;lia)
     ·(clear*-T C S;lia)
     ·(clear*-E F B Q T C H V S G f M;lia)
    ·obtain W|W:=lt_or_ge k 1
     ·(clear*-E U W B K Q T N H A f M;lia)
     ·obtain L|L:=L
      ·(clear*-E U W F B K T N L A G;lia)
      ·obtain P|P:=lt_or_ge ((r-e)/2) 1
       ·(clear*-P K L G;lia)
       ·obtain b|b:=lt_or_ge k 3
        ·(clear*-E P b F B K Q T N H A M;lia)
        ·(clear*-E P b F B K T N d A G;lia)
   ·(clear*-E F B l Q H O A S G M o j;lia)
   ·(clear*-E F B l Q H O A S G M j;lia)
  ·obtain A|A|A|A:=A
   ·(clear*-E F B Q N H V O A S G M;lia)
   ·(clear*-E F B Q N H V O A S G M;lia)
   ·(clear*-E F B l Q H V A S G M o j;lia)
   ·(clear*-E F B l d H V A S G M j;lia)
private theorem uDOy (T:EdgeCore70 i v k r e w g a c x D h) (U:EdgeCase370 i v k r e w g a c x D h)
 (V:256<=h):0<=uxn.value i v k r e g c x D:=by
 obtain ⟨B,W,C,b,E,d,f,M,F,N,G,O,j⟩:=T
 obtain ⟨Q,l,m,S,n,A,o,p,q,s,t,H,P,u,y⟩:=U
 have K:0<=h-256:=by omega
 have hg:0<g:=by omega
 suffices answer:0<=6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x by
  simp only[EdgeRate70.value,uxn,if_pos hg]
  linarith only[answer]
 by_contra! hn
 have L:0<=-1-(6*k+35*r-40*e-24*g+52*i-80*v+16*D+12*c+3*x):=by clear*-hn;omega
 obtain A|A|A|A:=A
 ·(clear*-L B G O S A C H P K E M F;lia)
 ·(clear*-L B G Q A C H P K E M F N;lia)
 ·(clear*-L B G O Q A C H K E M F N;lia)
 ·(clear*-L B G O S A C H P K E F N;lia)
theorem uBUR (height:256<=h):uxn.Good h:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i v k r e w g a c x D facts
 rcases facts with ⟨base,cur|cur|cur|cur⟩
 ·exact uDOv base cur height
 ·exact uDOw base cur height
 ·exact uDOx base cur height
 ·exact uDOy base cur height
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMoreEdge72row15_75231
end
