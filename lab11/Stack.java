import java.util.concurrent.locks.*;

//@ predicate Node(Node n; Node nxt, int v) = n.next |-> nxt &*& n.val |-> v;

public class Node {
    Node next;
    int val;

    public Node()
    //@ requires true;
    //@ ensures Node(this, null, 0);
    {
        next = null;
        val = 0;
    }

    public void setnext(Node n)
    //@ requires Node(this, _, ?vv);
    //@ ensures Node(this, n, vv);
    {
        next = n;
    }
    public void setval(int v)
    //@ requires Node(this, ?nn, _);
    //@ ensures Node(this, nn, v);
    {
        val = v;
    }

    public Node getnext()
    //@ requires Node(this, ?nn, ?vv);
    //@ ensures Node(this, nn, vv) &*& result == nn;
    {
        return next;
    }

    public int getval()
    //@ requires Node(this, ?nn, ?vv);
    //@ ensures Node(this, nn, vv) &*& result == vv;
    {
        return val;
    }
}

/*@
  predicate List(Node n; list<int> elems) =
    n == null ? (emp &*& elems == nil) :
                Node(n,?nn,?v) &*& List(nn,?tail) &*& elems == cons(v,tail);

  predicate StackInv(Stack s; list<int> l, int max) =
    s.head |-> ?h &*& List(h, l) &*& s.max |-> max; @*/

public class Stack {
    Node head;
    int max;

    public Stack(int max)
    //@ requires max > 0;
    //@ ensures StackInv(this, nil, max);
    {
        head = null;
        this.max = max;
    }

    public void push(int v)
    //@ requires StackInv(this, ?l, ?m);
    //@ ensures StackInv(this, cons(v, l), m);
    {
        Node n = new Node();
        n.setval(v);
        n.setnext(head);
        head = n;
    }

    public int pop()
    //@ requires StackInv(this, cons(?x, ?vs), ?m);
    //@ ensures StackInv(this, vs, m) &*& result == x;
    {
        //@ open StackInv(this, _, _);
        //@ open List(head, _);
        int v = head.getval();
        head = head.getnext();
        return v;
    }

    public boolean isEmpty()
    //@ requires StackInv(this, ?l, ?m);
    //@ ensures StackInv(this, l, m) &*& result == (l == nil);
    {
        //@ open StackInv(this, _, _);
        //@ open List(head, _);
        return head == null;
    }

    public void clear ()
    //@ requires StackInv(this, ?l, ?m);
    //@ ensures StackInv(this, nil, m);
    {
        head = null;
    }
}
