ClearAll["Global`*"];
h = x^(-1/2) w[x/p] Exp[-I u Log[x/p]];
op = D[x^2 D[h,x],x];
rhs = x^(-1/2) Exp[-I u Log[x/p]] ((x/p)^2 w''[x/p]+(1-2 I u) (x/p) w'[x/p]-(1/4+u^2) w[x/p]);
ker = 1/n-1/x;
pr = ker x^2 f'[x]-f[x];
prLog = Log[x] x^2 f'[x] - x f[x] + anti[x];
res = {
"Op" -> FullSimplify[op-rhs, x>0 && p>0 && Element[u,Reals]],
"Green" -> Simplify[D[pr,x]-ker D[x^2 f'[x],x]],
"Jump" -> Simplify[(pr/.x->n)+f[n]],
"LogPrimitive" -> Simplify[(D[prLog,x]/.anti'[x]->f[x])-Log[x] D[x^2 f'[x],x]],
"LinearMellin" -> FullSimplify[Integrate[ker x^(-s),{x,n,Infinity},Assumptions->{n>0,s>1}]-n^(-s)/(s (s-1)),n>0&&s>1],
"RemainderResidue" -> Simplify[Residue[(-m+k)/(s-z)/(phi s (s-1)),{s,z}]-(m-k)/(phi z (1-z))],
"CenterAt1" -> Simplify[Residue[(1/phi/(s-1)+a0+a1 (s-1))/(s (s-1))-1/phi/(s-1)^2-(a0-1/phi)/(s-1),{s,1}]],
"DetectorMellin" -> FullSimplify[(n/t)^(1/2-s) n^(-1/2) Exp[-I u Log[t]] - n^(-s) t^(s-1/2-I u),n>0&&t>0&&Element[u,Reals]],
"Gap" -> Reduce[1/2<eta<alpha<beta<1 && !(0<2alpha-1<2beta-1 && eta-1-alpha < -1),{eta,alpha,beta},Reals],
"Envelope" -> Reduce[b>=0 && r<=b && Abs[r]>2b-r,{b,r},Reals]};
If[Last /@ res =!= {0,0,0,0,0,0,0,0,False,False},Print["FAIL"];Abort[]];
ToString[res,InputForm]
