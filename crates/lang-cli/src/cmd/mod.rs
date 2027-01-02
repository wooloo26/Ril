pub(crate) mod check;
pub(crate) mod compile;
pub(crate) mod doc;
pub(crate) mod fix;
pub(crate) mod fmt;
pub(crate) mod help;
pub(crate) mod inspect;
pub(crate) mod lint;
pub(crate) mod target;
pub(crate) mod test;

const NO_ATOMS: &str = "gc,alloc,io,ctl,block,panic,abort,diverge,all";
