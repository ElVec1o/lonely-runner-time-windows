import LRSpectrumFull.J8.Run.Sigma
set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
namespace J8.Run.K038
noncomputable def t75_1 : List Tri := [⟨2,4,2⟩,⟨2,5,3⟩,⟨2,7,5⟩,⟨2,8,6⟩,⟨4,5,1⟩,⟨4,7,3⟩,⟨4,8,4⟩,⟨5,7,2⟩,⟨5,8,3⟩,⟨7,8,1⟩,⟨2,8,5⟩,⟨2,7,4⟩,⟨4,8,3⟩,⟨2,5,2⟩,⟨2,8,4⟩,⟨4,7,2⟩,⟨5,8,2⟩,⟨2,7,3⟩,⟨2,4,1⟩,⟨2,8,3⟩,⟨4,8,2⟩,⟨5,7,1⟩,⟨2,7,2⟩,⟨2,5,1⟩,⟨2,8,2⟩,⟨4,7,1⟩,⟨5,8,1⟩,⟨4,8,1⟩,⟨2,7,1⟩,⟨2,8,1⟩]
noncomputable def c0 : Cf := ⟨75, 144, 2, 1, 60, t75_1, []⟩
theorem ok0 : CfOk c0 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk0 : checkCf SB SA c0 = true := by decide +kernel
noncomputable def t77_1 : List Tri := [⟨1,4,3⟩,⟨1,5,4⟩,⟨1,7,6⟩,⟨1,8,7⟩,⟨4,5,1⟩,⟨4,7,3⟩,⟨4,8,4⟩,⟨5,7,2⟩,⟨5,8,3⟩,⟨7,8,1⟩,⟨1,8,6⟩,⟨1,7,5⟩,⟨1,5,3⟩,⟨4,8,3⟩,⟨1,8,5⟩,⟨1,4,2⟩,⟨1,7,4⟩,⟨4,7,2⟩,⟨5,8,2⟩,⟨1,8,4⟩,⟨1,5,2⟩,⟨1,7,3⟩,⟨4,8,2⟩,⟨5,7,1⟩,⟨1,8,3⟩,⟨1,4,1⟩,⟨1,7,2⟩,⟨4,7,1⟩,⟨5,8,1⟩,⟨1,8,2⟩,⟨1,5,1⟩,⟨4,8,1⟩,⟨1,7,1⟩,⟨1,8,1⟩]
noncomputable def c1 : Cf := ⟨77, 144, 2, 1, 60, t77_1, []⟩
theorem ok1 : CfOk c1 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk1 : checkCf SB SA c1 = true := by decide +kernel
noncomputable def t78_1 : List Tri := [⟨0,4,4⟩,⟨0,5,5⟩,⟨0,7,7⟩,⟨0,8,8⟩,⟨4,5,1⟩,⟨4,7,3⟩,⟨4,8,4⟩,⟨5,7,2⟩,⟨5,8,3⟩,⟨7,8,1⟩,⟨0,8,7⟩,⟨0,7,6⟩,⟨0,5,4⟩,⟨0,4,3⟩,⟨0,8,6⟩,⟨4,8,3⟩,⟨0,7,5⟩,⟨4,7,2⟩,⟨5,8,2⟩,⟨0,8,5⟩,⟨0,5,3⟩,⟨0,7,4⟩,⟨0,4,2⟩,⟨0,8,4⟩,⟨4,8,2⟩,⟨5,7,1⟩,⟨0,7,3⟩,⟨0,5,2⟩,⟨0,8,3⟩,⟨4,7,1⟩,⟨5,8,1⟩,⟨0,7,2⟩,⟨0,4,1⟩,⟨0,8,2⟩,⟨4,8,1⟩,⟨0,5,1⟩,⟨0,7,1⟩,⟨0,8,1⟩]
noncomputable def c2 : Cf := ⟨78, 144, 2, 1, 420, t78_1, []⟩
theorem ok2 : CfOk c2 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk2 : checkCf SB SA c2 = true := by decide +kernel
noncomputable def t81_1 : List Tri := [⟨1,2,1⟩,⟨1,3,2⟩,⟨1,5,4⟩,⟨1,7,6⟩,⟨1,8,7⟩,⟨2,3,1⟩,⟨2,5,3⟩,⟨2,7,5⟩,⟨2,8,6⟩,⟨3,5,2⟩,⟨3,7,4⟩,⟨3,8,5⟩,⟨5,7,2⟩,⟨5,8,3⟩,⟨7,8,1⟩,⟨1,8,6⟩,⟨1,7,5⟩,⟨2,8,5⟩,⟨2,7,4⟩,⟨3,8,4⟩,⟨1,5,3⟩,⟨3,7,3⟩,⟨1,8,5⟩,⟨1,7,4⟩,⟨2,5,2⟩,⟨2,8,4⟩,⟨5,8,2⟩,⟨2,7,3⟩,⟨3,8,3⟩,⟨1,8,4⟩,⟨1,3,1⟩,⟨1,5,2⟩,⟨1,7,3⟩,⟨2,8,3⟩,⟨3,5,1⟩,⟨3,7,2⟩,⟨5,7,1⟩,⟨1,8,3⟩,⟨2,7,2⟩,⟨3,8,2⟩,⟨1,7,2⟩,⟨2,5,1⟩,⟨2,8,2⟩,⟨5,8,1⟩,⟨1,8,2⟩,⟨1,5,1⟩,⟨3,7,1⟩,⟨2,7,1⟩,⟨3,8,1⟩,⟨1,7,1⟩,⟨2,8,1⟩,⟨1,8,1⟩]
noncomputable def c3 : Cf := ⟨81, 134, 2, 1, 60, t81_1, []⟩
theorem ok3 : CfOk c3 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk3 : checkCf SB SA c3 = true := by decide +kernel
noncomputable def t82_1 : List Tri := [⟨0,2,2⟩,⟨0,3,3⟩,⟨0,5,5⟩,⟨0,7,7⟩,⟨0,8,8⟩,⟨2,3,1⟩,⟨2,5,3⟩,⟨2,7,5⟩,⟨2,8,6⟩,⟨3,5,2⟩,⟨3,7,4⟩,⟨3,8,5⟩,⟨5,7,2⟩,⟨5,8,3⟩,⟨7,8,1⟩,⟨0,8,7⟩,⟨0,7,6⟩,⟨2,8,5⟩,⟨0,5,4⟩,⟨2,7,4⟩,⟨3,8,4⟩,⟨0,8,6⟩,⟨3,7,3⟩,⟨0,7,5⟩,⟨0,3,2⟩,⟨2,5,2⟩,⟨2,8,4⟩,⟨5,8,2⟩,⟨0,8,5⟩,⟨0,5,3⟩,⟨2,7,3⟩,⟨3,8,3⟩,⟨0,7,4⟩,⟨0,2,1⟩,⟨0,8,4⟩,⟨2,8,3⟩,⟨3,5,1⟩,⟨3,7,2⟩,⟨5,7,1⟩,⟨0,7,3⟩,⟨0,5,2⟩,⟨2,7,2⟩,⟨3,8,2⟩,⟨0,8,3⟩,⟨0,3,1⟩,⟨2,5,1⟩,⟨2,8,2⟩,⟨5,8,1⟩,⟨0,7,2⟩,⟨0,8,2⟩,⟨3,7,1⟩,⟨0,5,1⟩,⟨2,7,1⟩,⟨3,8,1⟩,⟨2,8,1⟩,⟨0,7,1⟩,⟨0,8,1⟩]
noncomputable def c4 : Cf := ⟨82, 134, 2, 1, 420, t82_1, []⟩
theorem ok4 : CfOk c4 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk4 : checkCf SB SA c4 = true := by decide +kernel
noncomputable def c5 : Cf := ⟨82, 140, 2, 1, 420, t82_1, []⟩
theorem ok5 : CfOk c5 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk5 : checkCf SB SA c5 = true := by decide +kernel
noncomputable def c6 : Cf := ⟨82, 148, 2, 1, 420, t82_1, []⟩
theorem ok6 : CfOk c6 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk6 : checkCf SB SA c6 = true := by decide +kernel
noncomputable def c7 : Cf := ⟨82, 164, 2, 1, 420, t82_1, []⟩
theorem ok7 : CfOk c7 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk7 : checkCf SB SA c7 = true := by decide +kernel
noncomputable def c8 : Cf := ⟨82, 196, 2, 1, 420, t82_1, []⟩
theorem ok8 : CfOk c8 := ⟨by decide +kernel, Or.inl (by decide +kernel)⟩
theorem chk8 : checkCf SB SA c8 = true := by decide +kernel
noncomputable def cs : List Cf := [c0,c1,c2,c3,c4,c5,c6,c7,c8]
theorem runs : AllCf cs := ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, trivial⟩
theorem checks : AllChk SB SA cs := ⟨chk0, chk1, chk2, chk3, chk4, chk5, chk6, chk7, chk8, trivial⟩
end J8.Run.K038
