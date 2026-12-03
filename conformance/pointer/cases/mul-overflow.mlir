sea.program @main {
  %x = sea.nondet "x" [0] : i8 loc("x")
  %y = sea.nondet "y" [1] : i8 loc("y")
  %u = sea.umulo %x, %y : i8 loc("umulo")
  %s = sea.smulo %x, %y : i8 loc("smulo")
  %m = sea.mul %x, %y : i8 loc("mul")
  %t = sea.const 1 : i1 loc("true")
  %f = sea.const 0 : i1 loc("false")
  %either = sea.select %u, %t, %s : i1 loc("either")
  sea.halt
}
