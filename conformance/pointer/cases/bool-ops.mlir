sea.program @main {
  %x = sea.nondet "x" [0] : i8 loc("x")
  %y = sea.nondet "y" [1] : i8 loc("y")
  %true = sea.const 1 : i1 loc("true")
  %false = sea.const 0 : i1 loc("false")
  %lt = sea.icmp ult, %x, %y : i8 loc("lt")
  %gt = sea.icmp ult, %y, %x : i8 loc("gt")
  %and = sea.select %lt, %gt, %false : i1 loc("and")
  %or = sea.select %lt, %true, %gt : i1 loc("or")
  %not = sea.select %lt, %false, %true : i1 loc("not")
  %same = sea.icmp eq, %lt, %gt : i1 loc("same")
  %pick = sea.select %or, %x, %y : i8 loc("pick")
  sea.halt
}
