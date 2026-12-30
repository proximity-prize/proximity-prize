import ProximityPrize.SubmissionBinaryLower.JPaint65
set_option Elab.async false
set_option linter.all false
section UnitJRank65
set_option maxHeartbeats 9000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
theorem Per (η:BF64→+*F):
 ((linear η ARO)*(linear η APu)^2*(linear η ZN)^4).coeff 112=η (HE 12920366921436690840)/\
 ((linear η ARO)*(linear η APu)^2*(linear η ZN)^4).coeff 104=η (HE 15065229610042406734)/\
 ((linear η ARO)*(linear η APu)^2*(linear η ZN)^4).coeff 88=η (HE 18390192833814450996)/\
 ((linear η ARO)*(linear η APu)^2*(linear η ZN)^4).coeff 100=η (HE 6158588192623893190)/\
 ((linear η ARO)*(linear η APu)^2*(linear η ZN)^4).coeff 84=η (HE 11145544052601001971):=by
 have K6:((linear η ARO)).coeff 4=η ((pI ARO 2)):=by
  exact uek η ARO 2
 have K7:((linear η ARO)).coeff 8=η ((pI ARO 3)):=by
  exact uek η ARO 3
 have K3:((linear η ARO)).coeff 16=η ((pI ARO 4)):=by
  exact uek η ARO 4
 have K4:((linear η ARO)).coeff 32=η ((pI ARO 5)):=by
  exact uek η ARO 5
 have K2:((linear η ARO)).coeff 64=η ((pI ARO 6)):=by
  exact uek η ARO 6
 have Lq:((linear η APu)^2).coeff 4=η ((pI APu 1)^2):=by
  have eq:=AEK (linear η APu) (2^1) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have Lw:((linear η APu)^2).coeff 8=η ((pI APu 2)^2):=by
  have eq:=AEK (linear η APu) (2^2) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have LL:((linear η APu)^2).coeff 16=η ((pI APu 3)^2):=by
  have eq:=AEK (linear η APu) (2^3) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have LR:((linear η APu)^2).coeff 32=η ((pI APu 4)^2):=by
  have eq:=AEK (linear η APu) (2^4) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have Kj:((linear η APu)^2).coeff 64=η ((pI APu 5)^2):=by
  have eq:=AEK (linear η APu) (2^5) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have Lx:((linear η ZN)^4).coeff 4=η ((pI ZN 0)^4):=by
  have eq:=AEK (linear η ZN) (2^0) 2
  rw[uek,<-map_pow] at eq
  exact eq
 have M5:((linear η ZN)^4).coeff 8=η ((pI ZN 1)^4):=by
  have eq:=AEK (linear η ZN) (2^1) 2
  rw[uek,<-map_pow] at eq
  exact eq
 have Lg:((linear η ZN)^4).coeff 16=η ((pI ZN 2)^4):=by
  have eq:=AEK (linear η ZN) (2^2) 2
  rw[uek,<-map_pow] at eq
  exact eq
 have Ln:((linear η ZN)^4).coeff 32=η ((pI ZN 3)^4):=by
  have eq:=AEK (linear η ZN) (2^3) 2
  rw[uek,<-map_pow] at eq
  exact eq
 have L7:((linear η ZN)^4).coeff 64=η ((pI ZN 4)^4):=by
  have eq:=AEK (linear η ZN) (2^4) 2
  rw[uek,<-map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 .rw[G2w (ueW η ARO) (show ATk ((linear η APu)^2) from (ueW η APu).ASe 1) (show ATk ((linear η ZN)^4) from (ueW η ZN).ASe 2)]
  simp only[K3,K4,K2,LL,LR,Kj,Lg,Ln,L7,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
 .rw[G2v (ueW η ARO) (show ATk ((linear η APu)^2) from (ueW η APu).ASe 1) (show ATk ((linear η ZN)^4) from (ueW η ZN).ASe 2)]
  simp only[K7,K4,K2,Lw,LR,Kj,M5,Ln,L7,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
 .rw[GY4 (ueW η ARO) (show ATk ((linear η APu)^2) from (ueW η APu).ASe 1) (show ATk ((linear η ZN)^4) from (ueW η ZN).ASe 2)]
  simp only[K7,K3,K2,Lw,LL,Kj,M5,Lg,L7,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
 .rw[G2u (ueW η ARO) (show ATk ((linear η APu)^2) from (ueW η APu).ASe 1) (show ATk ((linear η ZN)^4) from (ueW η ZN).ASe 2)]
  simp only[K6,K4,K2,Lq,LR,Kj,Lx,Ln,L7,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
 .rw[GY3 (ueW η ARO) (show ATk ((linear η APu)^2) from (ueW η APu).ASe 1) (show ATk ((linear η ZN)^4) from (ueW η ZN).ASe 2)]
  simp only[K6,K3,K2,Lq,LL,Kj,Lx,Lg,L7,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
theorem Pes (η:BF64→+*F):
 ((linear η ARO)*(linear η APu)^2*(linear η ZN)^2).coeff 112=η (HE 1420109269641760990)/\
 ((linear η ARO)*(linear η APu)^2*(linear η ZN)^2).coeff 104=η (HE 12005945367384949897)/\
 ((linear η ARO)*(linear η APu)^2*(linear η ZN)^2).coeff 88=η (HE 1981125913006896719)/\
 ((linear η ARO)*(linear η APu)^2*(linear η ZN)^2).coeff 100=η (HE 7881385029005910825)/\
 ((linear η ARO)*(linear η APu)^2*(linear η ZN)^2).coeff 84=η (HE 17454737284002287384):=by
 have K6:((linear η ARO)).coeff 4=η ((pI ARO 2)):=by
  exact uek η ARO 2
 have K7:((linear η ARO)).coeff 8=η ((pI ARO 3)):=by
  exact uek η ARO 3
 have K3:((linear η ARO)).coeff 16=η ((pI ARO 4)):=by
  exact uek η ARO 4
 have K4:((linear η ARO)).coeff 32=η ((pI ARO 5)):=by
  exact uek η ARO 5
 have K2:((linear η ARO)).coeff 64=η ((pI ARO 6)):=by
  exact uek η ARO 6
 have Lq:((linear η APu)^2).coeff 4=η ((pI APu 1)^2):=by
  have eq:=AEK (linear η APu) (2^1) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have Lw:((linear η APu)^2).coeff 8=η ((pI APu 2)^2):=by
  have eq:=AEK (linear η APu) (2^2) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have LL:((linear η APu)^2).coeff 16=η ((pI APu 3)^2):=by
  have eq:=AEK (linear η APu) (2^3) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have LR:((linear η APu)^2).coeff 32=η ((pI APu 4)^2):=by
  have eq:=AEK (linear η APu) (2^4) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have Kj:((linear η APu)^2).coeff 64=η ((pI APu 5)^2):=by
  have eq:=AEK (linear η APu) (2^5) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have L9:((linear η ZN)^2).coeff 4=η ((pI ZN 1)^2):=by
  have eq:=AEK (linear η ZN) (2^1) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have LC:((linear η ZN)^2).coeff 8=η ((pI ZN 2)^2):=by
  have eq:=AEK (linear η ZN) (2^2) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have L5:((linear η ZN)^2).coeff 16=η ((pI ZN 3)^2):=by
  have eq:=AEK (linear η ZN) (2^3) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have L6:((linear η ZN)^2).coeff 32=η ((pI ZN 4)^2):=by
  have eq:=AEK (linear η ZN) (2^4) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have K5:((linear η ZN)^2).coeff 64=η ((pI ZN 5)^2):=by
  have eq:=AEK (linear η ZN) (2^5) 1
  rw[uek,<-map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 .rw[G2w (ueW η ARO) (show ATk ((linear η APu)^2) from (ueW η APu).ASe 1) (show ATk ((linear η ZN)^2) from (ueW η ZN).ASe 1)]
  simp only[K3,K4,K2,LL,LR,Kj,L5,L6,K5,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
 .rw[G2v (ueW η ARO) (show ATk ((linear η APu)^2) from (ueW η APu).ASe 1) (show ATk ((linear η ZN)^2) from (ueW η ZN).ASe 1)]
  simp only[K7,K4,K2,Lw,LR,Kj,LC,L6,K5,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
 .rw[GY4 (ueW η ARO) (show ATk ((linear η APu)^2) from (ueW η APu).ASe 1) (show ATk ((linear η ZN)^2) from (ueW η ZN).ASe 1)]
  simp only[K7,K3,K2,Lw,LL,Kj,LC,L5,K5,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
 .rw[G2u (ueW η ARO) (show ATk ((linear η APu)^2) from (ueW η APu).ASe 1) (show ATk ((linear η ZN)^2) from (ueW η ZN).ASe 1)]
  simp only[K6,K4,K2,Lq,LR,Kj,L9,L6,K5,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
 .rw[GY3 (ueW η ARO) (show ATk ((linear η APu)^2) from (ueW η APu).ASe 1) (show ATk ((linear η ZN)^2) from (ueW η ZN).ASe 1)]
  simp only[K6,K3,K2,Lq,LL,Kj,L9,L5,K5,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
theorem Pet (η:BF64→+*F):
 ((linear η ARO)*(linear η APu)*(linear η ZN)^4).coeff 112=η (HE 515413194736627773)/\
 ((linear η ARO)*(linear η APu)*(linear η ZN)^4).coeff 104=η (HE 14831537734566429823)/\
 ((linear η ARO)*(linear η APu)*(linear η ZN)^4).coeff 88=η (HE 8723272026410266924)/\
 ((linear η ARO)*(linear η APu)*(linear η ZN)^4).coeff 100=η (HE 13624262735580370923)/\
 ((linear η ARO)*(linear η APu)*(linear η ZN)^4).coeff 84=η (HE 2818869037069284184):=by
 have K6:((linear η ARO)).coeff 4=η ((pI ARO 2)):=by
  exact uek η ARO 2
 have K7:((linear η ARO)).coeff 8=η ((pI ARO 3)):=by
  exact uek η ARO 3
 have K3:((linear η ARO)).coeff 16=η ((pI ARO 4)):=by
  exact uek η ARO 4
 have K4:((linear η ARO)).coeff 32=η ((pI ARO 5)):=by
  exact uek η ARO 5
 have K2:((linear η ARO)).coeff 64=η ((pI ARO 6)):=by
  exact uek η ARO 6
 have Lo:((linear η APu)).coeff 4=η ((pI APu 2)):=by
  exact uek η APu 2
 have Ls:((linear η APu)).coeff 8=η ((pI APu 3)):=by
  exact uek η APu 3
 have LI:((linear η APu)).coeff 16=η ((pI APu 4)):=by
  exact uek η APu 4
 have LP:((linear η APu)).coeff 32=η ((pI APu 5)):=by
  exact uek η APu 5
 have K9:((linear η APu)).coeff 64=η ((pI APu 6)):=by
  exact uek η APu 6
 have Lx:((linear η ZN)^4).coeff 4=η ((pI ZN 0)^4):=by
  have eq:=AEK (linear η ZN) (2^0) 2
  rw[uek,<-map_pow] at eq
  exact eq
 have M5:((linear η ZN)^4).coeff 8=η ((pI ZN 1)^4):=by
  have eq:=AEK (linear η ZN) (2^1) 2
  rw[uek,<-map_pow] at eq
  exact eq
 have Lg:((linear η ZN)^4).coeff 16=η ((pI ZN 2)^4):=by
  have eq:=AEK (linear η ZN) (2^2) 2
  rw[uek,<-map_pow] at eq
  exact eq
 have Ln:((linear η ZN)^4).coeff 32=η ((pI ZN 3)^4):=by
  have eq:=AEK (linear η ZN) (2^3) 2
  rw[uek,<-map_pow] at eq
  exact eq
 have L7:((linear η ZN)^4).coeff 64=η ((pI ZN 4)^4):=by
  have eq:=AEK (linear η ZN) (2^4) 2
  rw[uek,<-map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 .rw[G2w (ueW η ARO) (ueW η APu) (show ATk ((linear η ZN)^4) from (ueW η ZN).ASe 2)]
  simp only[K3,K4,K2,LI,LP,K9,Lg,Ln,L7,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
 .rw[G2v (ueW η ARO) (ueW η APu) (show ATk ((linear η ZN)^4) from (ueW η ZN).ASe 2)]
  simp only[K7,K4,K2,Ls,LP,K9,M5,Ln,L7,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
 .rw[GY4 (ueW η ARO) (ueW η APu) (show ATk ((linear η ZN)^4) from (ueW η ZN).ASe 2)]
  simp only[K7,K3,K2,Ls,LI,K9,M5,Lg,L7,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
 .rw[G2u (ueW η ARO) (ueW η APu) (show ATk ((linear η ZN)^4) from (ueW η ZN).ASe 2)]
  simp only[K6,K4,K2,Lo,LP,K9,Lx,Ln,L7,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
 .rw[GY3 (ueW η ARO) (ueW η APu) (show ATk ((linear η ZN)^4) from (ueW η ZN).ASe 2)]
  simp only[K6,K3,K2,Lo,LI,K9,Lx,Lg,L7,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
theorem Peu (η:BF64→+*F):
 ((linear η ARO)*(linear η APu)*(linear η ZN)^2).coeff 112=η (HE 4763782818202653922)/\
 ((linear η ARO)*(linear η APu)*(linear η ZN)^2).coeff 104=η (HE 17995450015709424488)/\
 ((linear η ARO)*(linear η APu)*(linear η ZN)^2).coeff 88=η (HE 9019956970791471461)/\
 ((linear η ARO)*(linear η APu)*(linear η ZN)^2).coeff 100=η (HE 16964235535127383849)/\
 ((linear η ARO)*(linear η APu)*(linear η ZN)^2).coeff 84=η (HE 16416434377726970570):=by
 have K6:((linear η ARO)).coeff 4=η ((pI ARO 2)):=by
  exact uek η ARO 2
 have K7:((linear η ARO)).coeff 8=η ((pI ARO 3)):=by
  exact uek η ARO 3
 have K3:((linear η ARO)).coeff 16=η ((pI ARO 4)):=by
  exact uek η ARO 4
 have K4:((linear η ARO)).coeff 32=η ((pI ARO 5)):=by
  exact uek η ARO 5
 have K2:((linear η ARO)).coeff 64=η ((pI ARO 6)):=by
  exact uek η ARO 6
 have Lo:((linear η APu)).coeff 4=η ((pI APu 2)):=by
  exact uek η APu 2
 have Ls:((linear η APu)).coeff 8=η ((pI APu 3)):=by
  exact uek η APu 3
 have LI:((linear η APu)).coeff 16=η ((pI APu 4)):=by
  exact uek η APu 4
 have LP:((linear η APu)).coeff 32=η ((pI APu 5)):=by
  exact uek η APu 5
 have K9:((linear η APu)).coeff 64=η ((pI APu 6)):=by
  exact uek η APu 6
 have L9:((linear η ZN)^2).coeff 4=η ((pI ZN 1)^2):=by
  have eq:=AEK (linear η ZN) (2^1) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have LC:((linear η ZN)^2).coeff 8=η ((pI ZN 2)^2):=by
  have eq:=AEK (linear η ZN) (2^2) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have L5:((linear η ZN)^2).coeff 16=η ((pI ZN 3)^2):=by
  have eq:=AEK (linear η ZN) (2^3) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have L6:((linear η ZN)^2).coeff 32=η ((pI ZN 4)^2):=by
  have eq:=AEK (linear η ZN) (2^4) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have K5:((linear η ZN)^2).coeff 64=η ((pI ZN 5)^2):=by
  have eq:=AEK (linear η ZN) (2^5) 1
  rw[uek,<-map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 .rw[G2w (ueW η ARO) (ueW η APu) (show ATk ((linear η ZN)^2) from (ueW η ZN).ASe 1)]
  simp only[K3,K4,K2,LI,LP,K9,L5,L6,K5,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
 .rw[G2v (ueW η ARO) (ueW η APu) (show ATk ((linear η ZN)^2) from (ueW η ZN).ASe 1)]
  simp only[K7,K4,K2,Ls,LP,K9,LC,L6,K5,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
 .rw[GY4 (ueW η ARO) (ueW η APu) (show ATk ((linear η ZN)^2) from (ueW η ZN).ASe 1)]
  simp only[K7,K3,K2,Ls,LI,K9,LC,L5,K5,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
 .rw[G2u (ueW η ARO) (ueW η APu) (show ATk ((linear η ZN)^2) from (ueW η ZN).ASe 1)]
  simp only[K6,K4,K2,Lo,LP,K9,L9,L6,K5,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
 .rw[GY3 (ueW η ARO) (ueW η APu) (show ATk ((linear η ZN)^2) from (ueW η ZN).ASe 1)]
  simp only[K6,K3,K2,Lo,LI,K9,L9,L5,K5,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
theorem Pev (η:BF64→+*F):
 ((linear η ARO)*(linear η ZN)*(linear η ZN)^2).coeff 112=η (HE 659853487343556307)/\
 ((linear η ARO)*(linear η ZN)*(linear η ZN)^2).coeff 104=η (HE 12268719832636386239)/\
 ((linear η ARO)*(linear η ZN)*(linear η ZN)^2).coeff 88=η (HE 7540430999259856312)/\
 ((linear η ARO)*(linear η ZN)*(linear η ZN)^2).coeff 100=η (HE 16091260822429777432)/\
 ((linear η ARO)*(linear η ZN)*(linear η ZN)^2).coeff 84=η (HE 17028981701210342382):=by
 have K6:((linear η ARO)).coeff 4=η ((pI ARO 2)):=by
  exact uek η ARO 2
 have K7:((linear η ARO)).coeff 8=η ((pI ARO 3)):=by
  exact uek η ARO 3
 have K3:((linear η ARO)).coeff 16=η ((pI ARO 4)):=by
  exact uek η ARO 4
 have K4:((linear η ARO)).coeff 32=η ((pI ARO 5)):=by
  exact uek η ARO 5
 have K2:((linear η ARO)).coeff 64=η ((pI ARO 6)):=by
  exact uek η ARO 6
 have MT:((linear η ZN)).coeff 4=η ((pI ZN 2)):=by
  exact uek η ZN 2
 have MZ:((linear η ZN)).coeff 8=η ((pI ZN 3)):=by
  exact uek η ZN 3
 have MN:((linear η ZN)).coeff 16=η ((pI ZN 4)):=by
  exact uek η ZN 4
 have MP:((linear η ZN)).coeff 32=η ((pI ZN 5)):=by
  exact uek η ZN 5
 have M8:((linear η ZN)).coeff 64=η ((pI ZN 6)):=by
  exact uek η ZN 6
 have L9:((linear η ZN)^2).coeff 4=η ((pI ZN 1)^2):=by
  have eq:=AEK (linear η ZN) (2^1) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have LC:((linear η ZN)^2).coeff 8=η ((pI ZN 2)^2):=by
  have eq:=AEK (linear η ZN) (2^2) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have L5:((linear η ZN)^2).coeff 16=η ((pI ZN 3)^2):=by
  have eq:=AEK (linear η ZN) (2^3) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have L6:((linear η ZN)^2).coeff 32=η ((pI ZN 4)^2):=by
  have eq:=AEK (linear η ZN) (2^4) 1
  rw[uek,<-map_pow] at eq
  exact eq
 have K5:((linear η ZN)^2).coeff 64=η ((pI ZN 5)^2):=by
  have eq:=AEK (linear η ZN) (2^5) 1
  rw[uek,<-map_pow] at eq
  exact eq
 refine ⟨?_,?_,?_,?_,?_⟩
 .rw[G2w (ueW η ARO) (ueW η ZN) (show ATk ((linear η ZN)^2) from (ueW η ZN).ASe 1)]
  simp only[K3,K4,K2,MN,MP,M8,L5,L6,K5,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
 .rw[G2v (ueW η ARO) (ueW η ZN) (show ATk ((linear η ZN)^2) from (ueW η ZN).ASe 1)]
  simp only[K7,K4,K2,MZ,MP,M8,LC,L6,K5,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
 .rw[GY4 (ueW η ARO) (ueW η ZN) (show ATk ((linear η ZN)^2) from (ueW η ZN).ASe 1)]
  simp only[K7,K3,K2,MZ,MN,M8,LC,L5,K5,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
 .rw[G2u (ueW η ARO) (ueW η ZN) (show ATk ((linear η ZN)^2) from (ueW η ZN).ASe 1)]
  simp only[K6,K4,K2,MT,MP,M8,L9,L6,K5,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
 .rw[GY3 (ueW η ARO) (ueW η ZN) (show ATk ((linear η ZN)^2) from (ueW η ZN).ASe 1)]
  simp only[K6,K3,K2,MT,MN,M8,L9,L5,K5,<-map_mul,<-map_add]
  exact congrArg η (by simp only [<-FastBF64.BR7,FastBF64.CCl,FastBF64.CCn,FastBF64.CCm];decide+kernel)
theorem Sk1 (η:BF64→+*F) (x y z u v:F)
 (h0:x*η (HE 12920366921436690840)+y*η (HE 1420109269641760990)+z*η (HE 515413194736627773)+u*η (HE 4763782818202653922)+v*η (HE 659853487343556307)=0)
 (h1:x*η (HE 15065229610042406734)+y*η (HE 12005945367384949897)+z*η (HE 14831537734566429823)+u*η (HE 17995450015709424488)+v*η (HE 12268719832636386239)=0)
 (h2:x*η (HE 18390192833814450996)+y*η (HE 1981125913006896719)+z*η (HE 8723272026410266924)+u*η (HE 9019956970791471461)+v*η (HE 7540430999259856312)=0)
 (h3:x*η (HE 6158588192623893190)+y*η (HE 7881385029005910825)+z*η (HE 13624262735580370923)+u*η (HE 16964235535127383849)+v*η (HE 16091260822429777432)=0)
 (h4:x*η (HE 11145544052601001971)+y*η (HE 17454737284002287384)+z*η (HE 2818869037069284184)+u*η (HE 16416434377726970570)+v*η (HE 17028981701210342382)=0)
 :x=0/\y=0/\z=0/\u=0/\v=0:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 .have e0:HE 1554965133710735943*HE 12920366921436690840+HE 8458861944540081488*HE 15065229610042406734+HE 5881402136204488136*HE 18390192833814450996+HE 17571410316902375841*HE 6158588192623893190+HE 6945848019918712185*HE 11145544052601001971=1:=by decide+kernel
  have e1:HE 1554965133710735943*HE 1420109269641760990+HE 8458861944540081488*HE 12005945367384949897+HE 5881402136204488136*HE 1981125913006896719+HE 17571410316902375841*HE 7881385029005910825+HE 6945848019918712185*HE 17454737284002287384=0:=by decide+kernel
  have e2:HE 1554965133710735943*HE 515413194736627773+HE 8458861944540081488*HE 14831537734566429823+HE 5881402136204488136*HE 8723272026410266924+HE 17571410316902375841*HE 13624262735580370923+HE 6945848019918712185*HE 2818869037069284184=0:=by decide+kernel
  have e3:HE 1554965133710735943*HE 4763782818202653922+HE 8458861944540081488*HE 17995450015709424488+HE 5881402136204488136*HE 9019956970791471461+HE 17571410316902375841*HE 16964235535127383849+HE 6945848019918712185*HE 16416434377726970570=0:=by decide+kernel
  have e4:HE 1554965133710735943*HE 659853487343556307+HE 8458861944540081488*HE 12268719832636386239+HE 5881402136204488136*HE 7540430999259856312+HE 17571410316902375841*HE 16091260822429777432+HE 6945848019918712185*HE 17028981701210342382=0:=by decide+kernel
  have g:x*(η (HE 1554965133710735943)*η (HE 12920366921436690840)+η (HE 8458861944540081488)*η (HE 15065229610042406734)+η (HE 5881402136204488136)*η (HE 18390192833814450996)+η (HE 17571410316902375841)*η (HE 6158588192623893190)+η (HE 6945848019918712185)*η (HE 11145544052601001971))+y*(η (HE 1554965133710735943)*η (HE 1420109269641760990)+η (HE 8458861944540081488)*η (HE 12005945367384949897)+η (HE 5881402136204488136)*η (HE 1981125913006896719)+η (HE 17571410316902375841)*η (HE 7881385029005910825)+η (HE 6945848019918712185)*η (HE 17454737284002287384))+z*(η (HE 1554965133710735943)*η (HE 515413194736627773)+η (HE 8458861944540081488)*η (HE 14831537734566429823)+η (HE 5881402136204488136)*η (HE 8723272026410266924)+η (HE 17571410316902375841)*η (HE 13624262735580370923)+η (HE 6945848019918712185)*η (HE 2818869037069284184))+u*(η (HE 1554965133710735943)*η (HE 4763782818202653922)+η (HE 8458861944540081488)*η (HE 17995450015709424488)+η (HE 5881402136204488136)*η (HE 9019956970791471461)+η (HE 17571410316902375841)*η (HE 16964235535127383849)+η (HE 6945848019918712185)*η (HE 16416434377726970570))+v*(η (HE 1554965133710735943)*η (HE 659853487343556307)+η (HE 8458861944540081488)*η (HE 12268719832636386239)+η (HE 5881402136204488136)*η (HE 7540430999259856312)+η (HE 17571410316902375841)*η (HE 16091260822429777432)+η (HE 6945848019918712185)*η (HE 17028981701210342382))=0:=by
   linear_combination η (HE 1554965133710735943)*h0+η (HE 8458861944540081488)*h1+η (HE 5881402136204488136)*h2+η (HE 17571410316902375841)*h3+η (HE 6945848019918712185)*h4
  simpa only[<-map_mul,<-map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 .have e0:HE 3388295610465137521*HE 12920366921436690840+HE 17059476024075683935*HE 15065229610042406734+HE 17379955914906134644*HE 18390192833814450996+HE 949509829992146780*HE 6158588192623893190+HE 16986973306688215796*HE 11145544052601001971=0:=by decide+kernel
  have e1:HE 3388295610465137521*HE 1420109269641760990+HE 17059476024075683935*HE 12005945367384949897+HE 17379955914906134644*HE 1981125913006896719+HE 949509829992146780*HE 7881385029005910825+HE 16986973306688215796*HE 17454737284002287384=1:=by decide+kernel
  have e2:HE 3388295610465137521*HE 515413194736627773+HE 17059476024075683935*HE 14831537734566429823+HE 17379955914906134644*HE 8723272026410266924+HE 949509829992146780*HE 13624262735580370923+HE 16986973306688215796*HE 2818869037069284184=0:=by decide+kernel
  have e3:HE 3388295610465137521*HE 4763782818202653922+HE 17059476024075683935*HE 17995450015709424488+HE 17379955914906134644*HE 9019956970791471461+HE 949509829992146780*HE 16964235535127383849+HE 16986973306688215796*HE 16416434377726970570=0:=by decide+kernel
  have e4:HE 3388295610465137521*HE 659853487343556307+HE 17059476024075683935*HE 12268719832636386239+HE 17379955914906134644*HE 7540430999259856312+HE 949509829992146780*HE 16091260822429777432+HE 16986973306688215796*HE 17028981701210342382=0:=by decide+kernel
  have g:x*(η (HE 3388295610465137521)*η (HE 12920366921436690840)+η (HE 17059476024075683935)*η (HE 15065229610042406734)+η (HE 17379955914906134644)*η (HE 18390192833814450996)+η (HE 949509829992146780)*η (HE 6158588192623893190)+η (HE 16986973306688215796)*η (HE 11145544052601001971))+y*(η (HE 3388295610465137521)*η (HE 1420109269641760990)+η (HE 17059476024075683935)*η (HE 12005945367384949897)+η (HE 17379955914906134644)*η (HE 1981125913006896719)+η (HE 949509829992146780)*η (HE 7881385029005910825)+η (HE 16986973306688215796)*η (HE 17454737284002287384))+z*(η (HE 3388295610465137521)*η (HE 515413194736627773)+η (HE 17059476024075683935)*η (HE 14831537734566429823)+η (HE 17379955914906134644)*η (HE 8723272026410266924)+η (HE 949509829992146780)*η (HE 13624262735580370923)+η (HE 16986973306688215796)*η (HE 2818869037069284184))+u*(η (HE 3388295610465137521)*η (HE 4763782818202653922)+η (HE 17059476024075683935)*η (HE 17995450015709424488)+η (HE 17379955914906134644)*η (HE 9019956970791471461)+η (HE 949509829992146780)*η (HE 16964235535127383849)+η (HE 16986973306688215796)*η (HE 16416434377726970570))+v*(η (HE 3388295610465137521)*η (HE 659853487343556307)+η (HE 17059476024075683935)*η (HE 12268719832636386239)+η (HE 17379955914906134644)*η (HE 7540430999259856312)+η (HE 949509829992146780)*η (HE 16091260822429777432)+η (HE 16986973306688215796)*η (HE 17028981701210342382))=0:=by
   linear_combination η (HE 3388295610465137521)*h0+η (HE 17059476024075683935)*h1+η (HE 17379955914906134644)*h2+η (HE 949509829992146780)*h3+η (HE 16986973306688215796)*h4
  simpa only[<-map_mul,<-map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 .have e0:HE 1849573894586277786*HE 12920366921436690840+HE 5761288494007852954*HE 15065229610042406734+HE 9221783232800191215*HE 18390192833814450996+HE 17921086284476473373*HE 6158588192623893190+HE 3309787793070417890*HE 11145544052601001971=0:=by decide+kernel
  have e1:HE 1849573894586277786*HE 1420109269641760990+HE 5761288494007852954*HE 12005945367384949897+HE 9221783232800191215*HE 1981125913006896719+HE 17921086284476473373*HE 7881385029005910825+HE 3309787793070417890*HE 17454737284002287384=0:=by decide+kernel
  have e2:HE 1849573894586277786*HE 515413194736627773+HE 5761288494007852954*HE 14831537734566429823+HE 9221783232800191215*HE 8723272026410266924+HE 17921086284476473373*HE 13624262735580370923+HE 3309787793070417890*HE 2818869037069284184=1:=by decide+kernel
  have e3:HE 1849573894586277786*HE 4763782818202653922+HE 5761288494007852954*HE 17995450015709424488+HE 9221783232800191215*HE 9019956970791471461+HE 17921086284476473373*HE 16964235535127383849+HE 3309787793070417890*HE 16416434377726970570=0:=by decide+kernel
  have e4:HE 1849573894586277786*HE 659853487343556307+HE 5761288494007852954*HE 12268719832636386239+HE 9221783232800191215*HE 7540430999259856312+HE 17921086284476473373*HE 16091260822429777432+HE 3309787793070417890*HE 17028981701210342382=0:=by decide+kernel
  have g:x*(η (HE 1849573894586277786)*η (HE 12920366921436690840)+η (HE 5761288494007852954)*η (HE 15065229610042406734)+η (HE 9221783232800191215)*η (HE 18390192833814450996)+η (HE 17921086284476473373)*η (HE 6158588192623893190)+η (HE 3309787793070417890)*η (HE 11145544052601001971))+y*(η (HE 1849573894586277786)*η (HE 1420109269641760990)+η (HE 5761288494007852954)*η (HE 12005945367384949897)+η (HE 9221783232800191215)*η (HE 1981125913006896719)+η (HE 17921086284476473373)*η (HE 7881385029005910825)+η (HE 3309787793070417890)*η (HE 17454737284002287384))+z*(η (HE 1849573894586277786)*η (HE 515413194736627773)+η (HE 5761288494007852954)*η (HE 14831537734566429823)+η (HE 9221783232800191215)*η (HE 8723272026410266924)+η (HE 17921086284476473373)*η (HE 13624262735580370923)+η (HE 3309787793070417890)*η (HE 2818869037069284184))+u*(η (HE 1849573894586277786)*η (HE 4763782818202653922)+η (HE 5761288494007852954)*η (HE 17995450015709424488)+η (HE 9221783232800191215)*η (HE 9019956970791471461)+η (HE 17921086284476473373)*η (HE 16964235535127383849)+η (HE 3309787793070417890)*η (HE 16416434377726970570))+v*(η (HE 1849573894586277786)*η (HE 659853487343556307)+η (HE 5761288494007852954)*η (HE 12268719832636386239)+η (HE 9221783232800191215)*η (HE 7540430999259856312)+η (HE 17921086284476473373)*η (HE 16091260822429777432)+η (HE 3309787793070417890)*η (HE 17028981701210342382))=0:=by
   linear_combination η (HE 1849573894586277786)*h0+η (HE 5761288494007852954)*h1+η (HE 9221783232800191215)*h2+η (HE 17921086284476473373)*h3+η (HE 3309787793070417890)*h4
  simpa only[<-map_mul,<-map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 .have e0:HE 4625109544540561307*HE 12920366921436690840+HE 6164222054377514808*HE 15065229610042406734+HE 11036355617437878157*HE 18390192833814450996+HE 7950593869985730685*HE 6158588192623893190+HE 17085007435096102255*HE 11145544052601001971=0:=by decide+kernel
  have e1:HE 4625109544540561307*HE 1420109269641760990+HE 6164222054377514808*HE 12005945367384949897+HE 11036355617437878157*HE 1981125913006896719+HE 7950593869985730685*HE 7881385029005910825+HE 17085007435096102255*HE 17454737284002287384=0:=by decide+kernel
  have e2:HE 4625109544540561307*HE 515413194736627773+HE 6164222054377514808*HE 14831537734566429823+HE 11036355617437878157*HE 8723272026410266924+HE 7950593869985730685*HE 13624262735580370923+HE 17085007435096102255*HE 2818869037069284184=0:=by decide+kernel
  have e3:HE 4625109544540561307*HE 4763782818202653922+HE 6164222054377514808*HE 17995450015709424488+HE 11036355617437878157*HE 9019956970791471461+HE 7950593869985730685*HE 16964235535127383849+HE 17085007435096102255*HE 16416434377726970570=1:=by decide+kernel
  have e4:HE 4625109544540561307*HE 659853487343556307+HE 6164222054377514808*HE 12268719832636386239+HE 11036355617437878157*HE 7540430999259856312+HE 7950593869985730685*HE 16091260822429777432+HE 17085007435096102255*HE 17028981701210342382=0:=by decide+kernel
  have g:x*(η (HE 4625109544540561307)*η (HE 12920366921436690840)+η (HE 6164222054377514808)*η (HE 15065229610042406734)+η (HE 11036355617437878157)*η (HE 18390192833814450996)+η (HE 7950593869985730685)*η (HE 6158588192623893190)+η (HE 17085007435096102255)*η (HE 11145544052601001971))+y*(η (HE 4625109544540561307)*η (HE 1420109269641760990)+η (HE 6164222054377514808)*η (HE 12005945367384949897)+η (HE 11036355617437878157)*η (HE 1981125913006896719)+η (HE 7950593869985730685)*η (HE 7881385029005910825)+η (HE 17085007435096102255)*η (HE 17454737284002287384))+z*(η (HE 4625109544540561307)*η (HE 515413194736627773)+η (HE 6164222054377514808)*η (HE 14831537734566429823)+η (HE 11036355617437878157)*η (HE 8723272026410266924)+η (HE 7950593869985730685)*η (HE 13624262735580370923)+η (HE 17085007435096102255)*η (HE 2818869037069284184))+u*(η (HE 4625109544540561307)*η (HE 4763782818202653922)+η (HE 6164222054377514808)*η (HE 17995450015709424488)+η (HE 11036355617437878157)*η (HE 9019956970791471461)+η (HE 7950593869985730685)*η (HE 16964235535127383849)+η (HE 17085007435096102255)*η (HE 16416434377726970570))+v*(η (HE 4625109544540561307)*η (HE 659853487343556307)+η (HE 6164222054377514808)*η (HE 12268719832636386239)+η (HE 11036355617437878157)*η (HE 7540430999259856312)+η (HE 7950593869985730685)*η (HE 16091260822429777432)+η (HE 17085007435096102255)*η (HE 17028981701210342382))=0:=by
   linear_combination η (HE 4625109544540561307)*h0+η (HE 6164222054377514808)*h1+η (HE 11036355617437878157)*h2+η (HE 7950593869985730685)*h3+η (HE 17085007435096102255)*h4
  simpa only[<-map_mul,<-map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
 .have e0:HE 16304860095463546133*HE 12920366921436690840+HE 8347829123372175612*HE 15065229610042406734+HE 5257671627417223303*HE 18390192833814450996+HE 16259354835231556107*HE 6158588192623893190+HE 4352429020051104724*HE 11145544052601001971=0:=by decide+kernel
  have e1:HE 16304860095463546133*HE 1420109269641760990+HE 8347829123372175612*HE 12005945367384949897+HE 5257671627417223303*HE 1981125913006896719+HE 16259354835231556107*HE 7881385029005910825+HE 4352429020051104724*HE 17454737284002287384=0:=by decide+kernel
  have e2:HE 16304860095463546133*HE 515413194736627773+HE 8347829123372175612*HE 14831537734566429823+HE 5257671627417223303*HE 8723272026410266924+HE 16259354835231556107*HE 13624262735580370923+HE 4352429020051104724*HE 2818869037069284184=0:=by decide+kernel
  have e3:HE 16304860095463546133*HE 4763782818202653922+HE 8347829123372175612*HE 17995450015709424488+HE 5257671627417223303*HE 9019956970791471461+HE 16259354835231556107*HE 16964235535127383849+HE 4352429020051104724*HE 16416434377726970570=0:=by decide+kernel
  have e4:HE 16304860095463546133*HE 659853487343556307+HE 8347829123372175612*HE 12268719832636386239+HE 5257671627417223303*HE 7540430999259856312+HE 16259354835231556107*HE 16091260822429777432+HE 4352429020051104724*HE 17028981701210342382=1:=by decide+kernel
  have g:x*(η (HE 16304860095463546133)*η (HE 12920366921436690840)+η (HE 8347829123372175612)*η (HE 15065229610042406734)+η (HE 5257671627417223303)*η (HE 18390192833814450996)+η (HE 16259354835231556107)*η (HE 6158588192623893190)+η (HE 4352429020051104724)*η (HE 11145544052601001971))+y*(η (HE 16304860095463546133)*η (HE 1420109269641760990)+η (HE 8347829123372175612)*η (HE 12005945367384949897)+η (HE 5257671627417223303)*η (HE 1981125913006896719)+η (HE 16259354835231556107)*η (HE 7881385029005910825)+η (HE 4352429020051104724)*η (HE 17454737284002287384))+z*(η (HE 16304860095463546133)*η (HE 515413194736627773)+η (HE 8347829123372175612)*η (HE 14831537734566429823)+η (HE 5257671627417223303)*η (HE 8723272026410266924)+η (HE 16259354835231556107)*η (HE 13624262735580370923)+η (HE 4352429020051104724)*η (HE 2818869037069284184))+u*(η (HE 16304860095463546133)*η (HE 4763782818202653922)+η (HE 8347829123372175612)*η (HE 17995450015709424488)+η (HE 5257671627417223303)*η (HE 9019956970791471461)+η (HE 16259354835231556107)*η (HE 16964235535127383849)+η (HE 4352429020051104724)*η (HE 16416434377726970570))+v*(η (HE 16304860095463546133)*η (HE 659853487343556307)+η (HE 8347829123372175612)*η (HE 12268719832636386239)+η (HE 5257671627417223303)*η (HE 7540430999259856312)+η (HE 16259354835231556107)*η (HE 16091260822429777432)+η (HE 4352429020051104724)*η (HE 17028981701210342382))=0:=by
   linear_combination η (HE 16304860095463546133)*h0+η (HE 8347829123372175612)*h1+η (HE 5257671627417223303)*h2+η (HE 16259354835231556107)*h3+η (HE 4352429020051104724)*h4
  simpa only[<-map_mul,<-map_add,e0,e1,e2,e3,e4,map_one,map_zero,mul_one,mul_zero,zero_add,add_zero] using g
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end UnitJRank65
section UnitJExpand65
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private def K8 (x:ℕ):Prop:=x<=4\/x=8\/x=16\/x=32\/x=64
private theorem M9 {p:F[X]} (hp:ATk p) {n:ℕ} (h:p.coeff n≠0):
  ∃i j:ℕ,K8 i/\ (j=0\/i=0)/\ n=128*j+i:=by
 by_cases nx:n<128
 .exact ⟨n,0,by have:=bits hp h nx;unfold K8;omega,Or.inl rfl,by omega⟩
 obtain ⟨i,rfl⟩:=hp n (by omega) h
 have a:7<=i:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp (le_of_not_gt nx)
 obtain ⟨j,hj⟩:=pow_dvd_pow (2:ℕ) a
 exact ⟨0,j,Or.inl (by decide),Or.inr rfl,hj⟩
theorem IjD {a b:F[X]} {n:ℕ} (h:(a*b^128).coeff n≠0):
  ∃i j:ℕ,i<=a.natDegree/\ n=128*j+i:=by
 obtain ⟨i,k,e,hi,hk⟩:=factor h
 obtain ⟨j,hj,_⟩:=uiL b 7 k hk
 norm_num at hj
 exact ⟨i,j,le_natDegree_of_ne_zero hi,by omega⟩
private theorem Mo {p:F[X]} (hp:ATk p) {k:ℕ} (nz:(p).coeff k≠0):
  ∃p j:ℕ,K8 p/\(j=0\/p=0)/\k=128*j+p:=by
 exact M9 hp nz
private theorem Mc {p q:F[X]} (hp:ATk p) (hq:ATk q) {k:ℕ} (nz:(p*q).coeff k≠0):
  ∃p q j:ℕ,K8 p/\K8 q/\(j=0\/p=0\/q=0)/\k=128*j+p+q:=by
 obtain ⟨x,y,e,hx,hy⟩:=factor nz
 obtain ⟨p₀,j,AlY,AeX,ej⟩:=Mo hp hx
 obtain ⟨q₀,d,DAU,Am4,ed⟩:=M9 hq hy
 exact ⟨p₀,q₀,j+d,AlY,DAU,by omega,by omega⟩
private theorem Mp {p q r:F[X]} (hp:ATk p) (hq:ATk q) (hr:ATk r) {k:ℕ} (nz:(p*q*r).coeff k≠0):
  ∃p q r j:ℕ,K8 p/\K8 q/\K8 r/\(j=0\/p=0\/q=0\/r=0)/\k=128*j+p+q+r:=by
 obtain ⟨x,y,e,hx,hy⟩:=factor nz
 obtain ⟨p₀,q₀,j,AlY,DAU,AeX,ej⟩:=Mc hp hq hx
 obtain ⟨AE9,d,AIo,Am4,ed⟩:=M9 hr hy
 exact ⟨p₀,q₀,AE9,j+d,AlY,DAU,AIo,by omega,by omega⟩
def DP9 (i:ℕ):Prop:=i=112\/i=104\/i=88\/i=100\/i=84
theorem BpC {a p q:F[X]} (ha:a.natDegree<=3) (hp:ATk p) (hq:ATk q)
  (b:F[X]) (m n i:ℕ) (cn:n<=3) (di:DP9 i):
 (a*b^128*(p*q)).coeff (n+128*m+i)=0:=by
 by_contra nz
 obtain ⟨x,y,eq,hx,hy⟩:=factor nz
 obtain ⟨u,j,hu,ex⟩:=IjD hx
 obtain ⟨v,w,d,hv,hw,_,ey⟩:=Mc hp hq hy
 unfold K8 at hv hw
 unfold DP9 at di
 have UZ:j+d=m:=by omega
 omega
theorem Itf {a p:F[X]} (ha:a.natDegree<=4) (hp:ATk p)
  (b:F[X]) (m n i:ℕ) (cn:n<=3) (di:DP9 i):
 (a*b^128*p).coeff (n+128*m+i)=0:=by
 by_contra nz
 obtain ⟨x,y,eq,hx,hy⟩:=factor nz
 obtain ⟨u,j,hu,ex⟩:=IjD hx
 obtain ⟨v,d,hv,_,ey⟩:=M9 hp hy
 unfold K8 at hv
 unfold DP9 at di
 omega
private theorem Ibj (x y z d u j n m i:ℕ)
 (hx:K8 x) (hy:K8 y) (hz:K8 z) (ADd:d=0\/x=0\/y=0\/z=0)
 (di:DP9 i) (hu:u<=3) (cn:n<=3) (le:128*j+u<=n+128*m)
 (eq:128*j+u+(128*d+x+y+z)=n+128*m+i):
 128*j+u=n+128*m/\128*d+x+y+z=i:=by
 unfold K8 at hx hy hz
 unfold DP9 at di
 have x1:x<=64:=by clear * - hx;omega
 have y1:y<=64:=by clear * - hy;omega
 have z1:z<=64:=by clear * - hz;omega
 have UZ:j+d=m:=by omega
 have top:x+y+z=i:=by
  rcases di with rfl|rfl|rfl|rfl|rfl<;>omega
 have hd:d=0:=by
  rcases ADd with h|h|h|h
  .exact h
  all_goals rcases di with rfl|rfl|rfl|rfl|rfl<;>omega
 omega
theorem G1l {a p q r:F[X]} (ha:a.natDegree<=3) (hp:ATk p) (hq:ATk q) (hr:ATk r)
  (b:F[X]) (m n i:ℕ) (cn:n<=3) (di:DP9 i)
  (le:(a*b^128).natDegree<=n+128*m):
  (a*b^128*(p*q*r)).coeff (n+128*m+i)=(a*b^128).coeff (n+128*m)*(p*q*r).coeff i:=by
 rw[coeff_mul,Finset.sum_eq_single (n+128*m,i)]
 .rintro ⟨x,y⟩ mem AOM
  have eq:x+y=n+128*m+i:=Finset.mem_antidiagonal.mp mem
  by_contra nz
  have hx:(a*b^128).coeff x≠0:=left_ne_zero_of_mul nz
  obtain ⟨u,j,hu,ex⟩:=IjD hx
  obtain ⟨x0,y0,z0,d,vx,vy,vz,ADd,ey⟩:=Mp hp hq hr (right_ne_zero_of_mul nz:(p*q*r).coeff y≠0)
  have hle:x<=n+128*m:=(le_natDegree_of_ne_zero hx).trans le
  apply AOM
  rw[Prod.mk.injEq,ex,ey]
  exact Ibj _ _ _ _ _ _ _ _ _ vx vy vz ADd di (hu.trans ha) cn (ex ▸ hle) (by rw[<-ex,<-ey];exact eq)
 .intro h;exact False.elim (h (Finset.mem_antidiagonal.mpr rfl))
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end EarlierProof
set_option maxHeartbeats 5000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def EGX (a b c d f g h y l:F[X]):Prop:=
 (a*h+d)*(y*(a^128*l^2+b^128*l+c^128)+(d^128*l^2+f^128*l+g^128))^2+(b*h+f)*(y*(a^128*l^2+b^128*l+c^128)+(d^128*l^2+f^128*l+g^128))*(a^128*l^2+b^128*l+c^128)+(c*h+g)*(a^128*l^2+b^128*l+c^128)^2=0
variable {a b c d f g h y l:F[X]}
theorem SEV (eq:EGX a b c d f g h y l):
    (a*(a^2)^128)*(h*y^2*l^4)+
    (a*(b^2)^128)*(h*y^2*l^2)+
    (b*(a^2)^128)*(h*y*l^4)+
    (b*(b^2)^128)*(h*y*l^2)+
    (b*(a*f+b*d)^128)*(h*l*l^2)+
    (a*(c^2)^128)*(h*y^2)+
    (d*(a^2)^128)*(y^2*l^4)+
    (d*(b^2)^128)*(y^2*l^2)+
    (d*(c^2)^128)*(y^2*1)+
    (b*(c^2)^128)*(h*y)+
    (f*(a^2)^128)*(y*l^4)+
    (f*(b^2)^128)*(y*l^2)+
    (f*(c^2)^128)*(y*1)+
    (c*(a^2)^128)*(h*l^4)+
    (c*(b^2)^128)*(h*l^2)+
    (c*(c^2)^128)*(h*1)+
    (g*(a^2)^128)*(l^4)+
    (g*(b^2)^128)*(l^2)+
    (g*(c^2)^128)*(1)+
    (a*(d^2)^128)*(h*l^4)+
    (a*(f^2)^128)*(h*l^2)+
    (a*(g^2)^128)*(h*1)+
    (d*(d^2)^128)*(l^4*1)+
    (d*(f^2)^128)*(l^2*1)+
    (d*(g^2)^128)*(1*1)+
    (b*(a*d)^128)*(h*l^4)+
    (b*(a*g)^128)*(h*l^2)+
    (b*(b*f)^128)*(h*l^2)+
    (b*(b*g)^128)*(h*l)+
    (b*(c*d)^128)*(h*l^2)+
    (b*(c*f)^128)*(h*l)+
    (b*(c*g)^128)*(h*1)+
    (f*(a*d)^128)*(l^4*1)+
    (f*(a*g)^128)*(l^2*1)+
    (f*(b*f)^128)*(l^2*1)+
    (f*(b*g)^128)*(l*1)+
    (f*(c*d)^128)*(l^2*1)+
    (f*(c*f)^128)*(l*1)+
    (f*(c*g)^128)*(1*1)+
    (f*(a*f+b*d)^128)*(l*l^2)=0:=by
 unfold EGX at eq
 rw[CharTwo.add_sq,mul_pow,CharTwo.add_sq,CharTwo.add_sq,CharTwo.add_sq,CharTwo.add_sq] at eq
 have z:(a*f+b*d)^128=(a*f)^128+(b*d)^128:=add_pow_char_pow _ _ 2 7
 rw[z]
 linear_combination (norm:=(ring_nf;simp [CharTwo.two_eq_zero])) eq
theorem O3s
 (ha:a.natDegree<=3)
 (hb:b.natDegree<=3)
 (hc:c.natDegree<=3)
 (hd:d.natDegree<=3)
 (hf:f.natDegree<=3)
 (hg:g.natDegree<=4) (sh:ATk h) (sy:ATk y) (sl:ATk l)
 (eq:EGX a b c d f g h y l)
 (m n i:ℕ) (cn:n<=3) (di:DP9 i)
 (l0:(a*(a^2)^128).natDegree<=n+128*m)
 (l1:(a*(b^2)^128).natDegree<=n+128*m)
 (l2:(b*(a^2)^128).natDegree<=n+128*m)
 (l3:(b*(b^2)^128).natDegree<=n+128*m)
 (l4:(b*(a*f+b*d)^128).natDegree<=n+128*m)
 :(a*(a^2)^128).coeff (n+128*m)*(h*y^2*l^4).coeff i+
    (a*(b^2)^128).coeff (n+128*m)*(h*y^2*l^2).coeff i+
    (b*(a^2)^128).coeff (n+128*m)*(h*y*l^4).coeff i+
    (b*(b^2)^128).coeff (n+128*m)*(h*y*l^2).coeff i+
    (b*(a*f+b*d)^128).coeff (n+128*m)*(h*l*l^2).coeff i=0:=by
 have one:ATk (1:F[X]):=u1C (by simp)
 have yy:ATk (y^2):=sy.ASe 1
 have ll:ATk (l^2):=sl.ASe 1
 have L8:ATk (l^4):=sl.ASe 2
 have g0:=congrArg (fun u:F[X]=>u.coeff (n+128*m+i)) (SEV eq)
 simp only[coeff_add,
  coeff_zero,
  G1l ha sh yy L8 (a^2) m n i cn di l0,
  G1l ha sh yy ll (b^2) m n i cn di l1,
  G1l hb sh sy L8 (a^2) m n i cn di l2,
  G1l hb sh sy ll (b^2) m n i cn di l3,
  G1l hb sh sl ll (a*f+b*d) m n i cn di l4,
  BpC ha sh yy (c^2) m n i cn di,
  BpC hd yy L8 (a^2) m n i cn di,
  BpC hd yy ll (b^2) m n i cn di,
  BpC hd yy one (c^2) m n i cn di,
  BpC hb sh sy (c^2) m n i cn di,
  BpC hf sy L8 (a^2) m n i cn di,
  BpC hf sy ll (b^2) m n i cn di,
  BpC hf sy one (c^2) m n i cn di,
  BpC hc sh L8 (a^2) m n i cn di,
  BpC hc sh ll (b^2) m n i cn di,
  BpC hc sh one (c^2) m n i cn di,
  Itf hg L8 (a^2) m n i cn di,
  Itf hg ll (b^2) m n i cn di,
  Itf hg one (c^2) m n i cn di,
  BpC ha sh L8 (d^2) m n i cn di,
  BpC ha sh ll (f^2) m n i cn di,
  BpC ha sh one (g^2) m n i cn di,
  BpC hd L8 one (d^2) m n i cn di,
  BpC hd ll one (f^2) m n i cn di,
  BpC hd one one (g^2) m n i cn di,
  BpC hb sh L8 (a*d) m n i cn di,
  BpC hb sh ll (a*g) m n i cn di,
  BpC hb sh ll (b*f) m n i cn di,
  BpC hb sh sl (b*g) m n i cn di,
  BpC hb sh ll (c*d) m n i cn di,
  BpC hb sh sl (c*f) m n i cn di,
  BpC hb sh one (c*g) m n i cn di,
  BpC hf L8 one (a*d) m n i cn di,
  BpC hf ll one (a*g) m n i cn di,
  BpC hf ll one (b*f) m n i cn di,
  BpC hf sl one (b*g) m n i cn di,
  BpC hf ll one (c*d) m n i cn di,
  BpC hf sl one (c*f) m n i cn di,
  BpC hf one one (c*g) m n i cn di,
  BpC hf sl ll (a*f+b*d) m n i cn di,add_zero] at g0
 exact g0
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end UnitJExpand65
section UnitJQuart65
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private theorem shape {a:F[X]} (ha:a.natDegree<=3) (b:F[X]):
    ∃ m n:ℕ,n<=3/\ (a*b^128).natDegree=n+128*m:=by
 by_cases hz:a*b^128=0
 .exact ⟨0,0,by decide,by simp [hz]⟩
 obtain ⟨ax,bx⟩:=mul_ne_zero_iff.mp hz
 exact ⟨b.natDegree,a.natDegree,ha,by rw[natDegree_mul ax bx,natDegree_pow]⟩
theorem SjM (η:BF64→+*F) {a b c d f g:F[X]}
 (ha:a.natDegree<=3) (hb:b.natDegree<=3) (hc:c.natDegree<=3)
 (hd:d.natDegree<=3) (hf:f.natDegree<=3) (hg:g.natDegree<=4) (nz:a≠0\/b≠0)
 (eq:EGX a b c d f g (linear η ARO) (linear η APu) (linear η ZN)):False:=by
 let S:Finset F[X]:={a*(a^2)^128,a*(b^2)^128,b*(a^2)^128,b*(b^2)^128,b*(a*f+b*d)^128}
 have ne:(S.erase 0).Nonempty:=by
  rcases nz with z|z
  .exact ⟨_,Finset.mem_erase.mpr ⟨mul_ne_zero z (pow_ne_zero 128 (pow_ne_zero 2 z)),by simp [S]⟩⟩
  .exact ⟨_,Finset.mem_erase.mpr ⟨mul_ne_zero z (pow_ne_zero 128 (pow_ne_zero 2 z)),by simp [S]⟩⟩
 obtain ⟨w,mem,top⟩:=Finset.exists_max_image (S.erase 0) natDegree ne
 obtain ⟨nz',inside⟩:=Finset.mem_erase.mp mem
 have Kw:∀ p∈S,p.natDegree<=w.natDegree:=by
  intro p h
  by_cases z:p=0
  .simp[z]
  exact top p (Finset.mem_erase.mpr ⟨z,h⟩)
 simp only [S,Finset.mem_insert,Finset.mem_singleton] at inside
 obtain ⟨m,n,cn,en⟩:∃m n:ℕ,n<=3/\ w.natDegree=n+128*m:=by
  rcases inside with rfl|rfl|rfl|rfl|rfl
  .exact shape ha _
  .exact shape ha _
  .exact shape hb _
  .exact shape hb _
  .exact shape hb _
 rw[en] at Kw
 have row:=fun i (hi:DP9 i)=>O3s ha hb hc hd hf hg (ueW η ARO)
  (ueW η APu) (ueW η ZN) eq m n i cn hi
  (Kw _ (by simp [S])) (Kw _ (by simp [S])) (Kw _ (by simp [S])) (Kw _ (by simp [S])) (Kw _ (by simp [S]))
 obtain ⟨p00,p01,p02,p03,p04⟩:=Per η
 obtain ⟨Nh,Ns,Tb,PE,OY⟩:=Pes η
 obtain ⟨kJ,X5,tI,ZK,Xl⟩:=Pet η
 obtain ⟨p30,p31,p32,p33,p34⟩:=Peu η
 obtain ⟨p40,p41,p42,p43,p44⟩:=Pev η
 have q0:=row 112 (by unfold DP9;decide)
 rw[p00,Nh,kJ,p30,p40] at q0
 have q1:=row 104 (by unfold DP9;decide)
 rw[p01,Ns,X5,p31,p41] at q1
 have q2:=row 88 (by unfold DP9;decide)
 rw[p02,Tb,tI,p32,p42] at q2
 have q3:=row 100 (by unfold DP9;decide)
 rw[p03,PE,ZK,p33,p43] at q3
 have q4:=row 84 (by unfold DP9;decide)
 rw[p04,OY,Xl,p34,p44] at q4
 obtain ⟨z0,z1,z2,z3,z4⟩:=Sk1 η _ _ _ _ _ q0 q1 q2 q3 q4
 apply leadingCoeff_ne_zero.mpr nz'
 change w.coeff w.natDegree=0
 rw[en]
 rcases inside with rfl|rfl|rfl|rfl|rfl
 .exact z0
 .exact z1
 .exact z2
 .exact z3
 .exact z4
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def ALx (a b c x y:F[X]):F[X]:=a*x^2+b*x*y+c*y^2
private theorem MM {x y a r:F[X]} (cp:IsCoprime y x)
 (dy:1200<y.natDegree) (da:a.natDegree<=1200) (k:ℕ) (e:a*x^k+r*y=0):
 a=0/\r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have wa:y∣a:=(cp.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra ne
  exact (not_le.mpr dy) ((natDegree_le_of_dvd wa ne).trans da)
 have ny:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e
 exact ⟨z,(mul_eq_zero.mp e).resolve_right ny⟩
private theorem Md {a b c d f x y:F[X]} (cp:IsCoprime y x)
 (dy:1200<y.natDegree)
 (da:a.natDegree<=1200) (db:b.natDegree<=1200) (dc:c.natDegree<=1200)
 (dd:d.natDegree<=1200) (df:f.natDegree<=1200)
 (eq:a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+f*y^4=0):
 a=0/\b=0/\c=0/\d=0/\f=0:=by
 obtain ⟨za,z⟩:=MM (r:=b*x^3+c*x^2*y+d*x*y^2+f*y^3) cp dy da 4 (by linear_combination eq)
 obtain ⟨zb,z⟩:=MM (r:=c*x^2+d*x*y+f*y^2) cp dy db 3 (by linear_combination z)
 obtain ⟨zc,z⟩:=MM (r:=d*x+f*y) cp dy dc 2 (by linear_combination z)
 obtain ⟨zd,zf⟩:=MM (r:=f) cp dy dd 1 (by linear_combination z)
 exact ⟨za,zb,zc,zd,zf⟩
theorem Sxv {A B XP D E G a b c d f g x y:F[X]} (cp:IsCoprime y x)
 (top:1200<max x.natDegree y.natDegree)
 (dA:A.natDegree<=600)
 (dB:B.natDegree<=600)
 (CDF:XP.natDegree<=600)
 (dD:D.natDegree<=600)
 (dE:E.natDegree<=600)
 (dG:G.natDegree<=600)
 (da:a.natDegree<=600)
 (db:b.natDegree<=600)
 (dc:c.natDegree<=600)
 (dd:d.natDegree<=600)
 (df:f.natDegree<=600)
 (dg:g.natDegree<=600)
 (eq:ALx A B XP x y*ALx d f g x y=ALx D E G x y*ALx a b c x y) (l:F[X]):
 ALx A B XP l 1*ALx d f g l 1=ALx D E G l 1*ALx a b c l 1:=by
 unfold ALx at*
 let q0:=(A*d)-(D*a)
 have h0:q0.natDegree<=1200:=by
  unfold q0
  apply (natDegree_sub_le _ _).trans
  apply max_le
  .exact (natDegree_mul_le.trans (Nat.add_le_add dA dd))
  .exact (natDegree_mul_le.trans (Nat.add_le_add dD da))
 let q1:=(A*f+B*d)-(D*b+E*a)
 have h1:q1.natDegree<=1200:=by
  unfold q1
  apply (natDegree_sub_le _ _).trans
  apply max_le
  .exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA df)) (natDegree_mul_le.trans (Nat.add_le_add dB dd))))
  .exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dD db)) (natDegree_mul_le.trans (Nat.add_le_add dE da))))
 let q2:=(A*g+B*f+XP*d)-(D*c+E*b+G*a)
 have h2:q2.natDegree<=1200:=by
  unfold q2
  apply (natDegree_sub_le _ _).trans
  apply max_le
  .exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA dg)) (natDegree_mul_le.trans (Nat.add_le_add dB df)))) (natDegree_mul_le.trans (Nat.add_le_add CDF dd))))
  .exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dD dc)) (natDegree_mul_le.trans (Nat.add_le_add dE db)))) (natDegree_mul_le.trans (Nat.add_le_add dG da))))
 let q3:=(B*g+XP*f)-(E*c+G*b)
 have h3:q3.natDegree<=1200:=by
  unfold q3
  apply (natDegree_sub_le _ _).trans
  apply max_le
  .exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB dg)) (natDegree_mul_le.trans (Nat.add_le_add CDF df))))
  .exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dE dc)) (natDegree_mul_le.trans (Nat.add_le_add dG db))))
 let q4:=(XP*g)-(G*c)
 have h4:q4.natDegree<=1200:=by
  unfold q4
  apply (natDegree_sub_le _ _).trans
  apply max_le
  .exact (natDegree_mul_le.trans (Nat.add_le_add CDF dg))
  .exact (natDegree_mul_le.trans (Nat.add_le_add dG dc))
 have z:q0=0/\q1=0/\q2=0/\q3=0/\q4=0:=by
  rcases lt_max_iff.mp top with u|u
  .obtain ⟨z4,z3,z2,z1,z0⟩:=Md cp.symm u h4 h3 h2 h1 h0 (by
    unfold q0 q1 q2 q3 q4
    linear_combination eq)
   exact ⟨z0,z1,z2,z3,z4⟩
  apply Md cp u h0 h1 h2 h3 h4
  unfold q0 q1 q2 q3 q4
  linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4⟩:=z
 unfold q0 at z0
 unfold q1 at z1
 unfold q2 at z2
 unfold q3 at z3
 unfold q4 at z4
 linear_combination l^4*z0+l^3*z1+l^2*z2+l*z3+z4
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end UnitJQuart65
