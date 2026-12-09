// Keep Verso's highlighted terms, hover information and cross-references intact.
const content = document.querySelector("section.code-content");
if (content) {
  const clauses = [];
  const articles = [];
  let article;
  let clause;
  for (const child of Array.from(content.children)) {
    const heading = child.querySelector("h4");
    const number = heading?.textContent.match(/^(\d+\.\d+)\s/);
    if (number) {
      clause = document.createElement("section");
      clause.id = "clause-" + number[1].replace(".", "-");
      child.before(clause);
      clause.append(child);
      const details = document.createElement("details");
      details.open = true;
      const summary = document.createElement("summary");
      summary.textContent = "Lean definitions";
      details.append(summary);
      clause.append(details);
      clauses.push({ clause, heading, details, article });
    } else if (child.querySelector("h3")) {
      article = child;
      articles.push(article);
      clause = undefined;
    } else if (clause) {
      clauses.at(-1).details.append(child);
    }
  }

  if (clauses.length) {
    const nav = document.createElement("nav");
    nav.className = "clause-nav";
    nav.setAttribute("aria-label", "Charter clauses");
    const select = document.createElement("select");
    select.setAttribute("aria-label", "Choose a clause");
    for (const {clause, heading} of clauses)
      select.add(new Option(heading.textContent, clause.id));
    select.add(new Option("Full charter", "full-charter"));
    const previous = document.createElement("a");
    const next = document.createElement("a");
    previous.textContent = "Previous";
    next.textContent = "Next";
    nav.append(previous, select, next);
    articles[0].before(nav);
    select.addEventListener("change", () => { location.hash = select.value; });

    function display() {
      let id;
      try { id = decodeURIComponent(location.hash.slice(1)); } catch { return; }
      const target = document.getElementById(id);
      const index = Math.max(0, clauses.findIndex(({clause, article}) =>
        target && (clause.contains(target) || article.contains(target))));
      const full = id === "full-charter";
      for (const [i, item] of clauses.entries()) {
        item.clause.hidden = !full && i !== index;
        if (target && item.details.contains(target)) item.details.open = true;
      }
      for (const item of articles) item.hidden = !full && item !== clauses[index].article;
      select.value = full ? id : clauses[index].clause.id;
      for (const [link, neighbor] of [[previous, index - 1], [next, index + 1]]) {
        link.hidden = full || !clauses[neighbor];
        if (!link.hidden) link.href = "#" + clauses[neighbor].clause.id;
      }
      if (target && id) target.scrollIntoView({block: "nearest"});
    }
    window.addEventListener("hashchange", display);
    display();
  }
}
