ClearAll["Global`*"];
(* Transform and critical energy of the accumulated mean. *)
term=(Exp[t]/n-1-t+Log[n]);
jump=FullSimplify[D[term,t]-Exp[t] (1/n-Exp[-t]), n>0];
center=FullSimplify[D[Exp[t] (t-1)+1,t]-t Exp[t]];
kernel=Integrate[Exp[-s t],{t,v,Infinity},Assumptions->{Re[s]>0,v>0}];
model[t_]:=c (Exp[z t]-1)/z + d (Exp[y t]-1)/y;
ph[s_]:=c/(s-z)+d/(s-y);
lap=Integrate[Expand[model[t] Exp[-s t]],{t,0,Infinity},
  Assumptions->{Re[s]>Re[z]>0,Re[s]>Re[y]>0}];
res=Residue[ph[s]/s,{s,z}];
(* With z=b+I g and c/z=u+I w, the normalized real signal is
   2(u cos(g t)-w sin(g t))-2u exp(-b t). *)
wave=2(u Cos[g t]-w Sin[g t]);
signal=wave-2u Exp[-b t];
per=FullSimplify[g/(2 Pi) Integrate[wave^2,{t,0,2 Pi/g},
  Assumptions->g>0],g>0];
cross=Expand[signal^2-wave^2];
tail=FullSimplify[Integrate[cross,{t,0,Infinity},
  Assumptions->b>0&&g>0&&Element[{u,w},Reals]],b>0&&g>0];
tailExpected=2u^2/b-8u (b u-g w)/(b^2+g^2);
energyBound=Integrate[Exp[2 (a-b) t],{t,0,Infinity},Assumptions->b>a>0];
tests={jump==0,(term/.t->Log[n])==0,center==0,
  kernel==Exp[-s v]/s,lap==ph[s]/s,res==c/z,
  per==2 (u^2+w^2),tail==tailExpected,energyBound==1/(2 (b-a))};
answer=FullSimplify[tests,n>0&&Re[s]>Re[z]>0&&Re[s]>Re[y]>0&&z!=y&&v>0&&b>a>0&&g>0];
{answer,{kernel,lap,res,per,tail,energyBound}}
